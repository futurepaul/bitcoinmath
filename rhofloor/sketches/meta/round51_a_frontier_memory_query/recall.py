"""Bounded local research lookup. Only 'sync' makes HTTP requests."""
import argparse
import csv
from contextlib import closing
import hashlib
from datetime import date
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time
import unicodedata
import sources

HERE = Path(__file__).resolve().parent


def _resolve_cache():
    local = HERE / ".cache"
    if (local / "outside.db").exists():
        return local
    try:
        common = subprocess.run(
            ["git", "-C", str(HERE.parents[3]), "rev-parse", "--git-common-dir"],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        ).stdout.decode().strip()
        shared_repo = Path(common).resolve().parent
        rel = HERE.relative_to(HERE.parents[3])
        shared = shared_repo / rel / ".cache"
        if (shared / "outside.db").exists():
            return shared
    except Exception:
        pass
    return local


CACHE = _resolve_cache()
SCHEMA = "7"
AUDITS = HERE / "referee_ledger.tsv"
PAPERS = ("PAPER", "REJECT-PAPER", "UNREVIEWED")
LANES = "FNSWX"
REPORT = "rhofloor/sketches/blueprints/seam_"
WARN = ("REJECT", "RETIRED", "WALL", "UPDATE")
# Literature search pivots only. No claim of implication.
VIA = {"39a": "VNP", "50n": "sunflowers", "50i": "F379 Fourier",
       "50f": "XOR", "50w": "witness isolation", "50s": "proofdoors"}
MATH = (
    (r"\\(?:mathrm|mathsf|mathbf|mathcal|text)\{([^{}]+)\}", r"\1"),
    (r"\btrack[ _-]*(\d+)", r"track\1"),
    (r"\blane[ _-]+([a-z])\b", r"laneid\1"),
    (r"\bround[ _-]+(\d{2,3})\b", r"roundid\1"),
    (r"\bref_seam(\d+[a-z])\b", r"\1 audit"),
    (r"\bseam[ _-]*(\d+[a-z])", r"\1"),
    (r"\bac\s*\^?\s*0\s*\[\s*(\d+)\s*\]", r"ac0mod\1"),
    (r"\bmod[ _{]*(\d+)", r"mod\1"),
    (r"\bthr\s*(?:∘|\\circ|of|[- ])\s*thr\b", "thrthr"),
    (r"\b(?:erh|rh)\b", "riemann hypothesis"),
    (r"\bvp\s*(?:≠|!=|vs\.?|\\neq?)\s*vnp\b", "vp vnp"),
    (r"\bq[_ ]?(\d+)\b", r"q\1"),
    (r"\bgoldreich4spec\b", "goldreich4"),
    (r"\bsamplers?\b", "sampling"),
    (r"\b(\d{4}\.\d{4,5})v\d+\b", r"\1"),
    (r"\\[td]?frac\s*\{?(\d)\}?\s*\{?(\d)\}?(?!\d)", r"\1/\2"),
    (r"\bthree[- ]fifths?\b", "3/5"),
    (r"\b(\d+)/(\d+)\b", r"fraction\1over\2"),
)
MATH = [(re.compile(p), s) for p, s in MATH]


def norm(text):
    text = unicodedata.normalize("NFKC", text).lower()
    for regex, sub in MATH:
        text = regex.sub(sub, text)
    return text


def protect(text):
    # Porter otherwise stems 50S to 50, matching every mention of Round 50.
    return re.sub(r"\b(\d{2,3}[a-z])\b", r"\1id", text)


def clean(s):
    return " ".join(re.sub(r"[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]", " ", s).split())


def clip(s, limit):
    raw = s.encode()
    if len(raw) <= limit:
        return s
    return raw[:max(0, limit - 3)].decode(errors="ignore") + "…"


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def git(*args):
    return subprocess.run(["git", "-C", str(HERE.parents[3]), *args], cwd=HERE, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.decode()


def refs():
    rows = git("for-each-ref", "--format=%(refname:short) %(objectname)",
               "refs/heads/main", "refs/heads/explore/seam-*")
    tips = dict(row.split() for row in rows.splitlines())
    if "main" not in tips:
        raise ValueError("local main absent")
    return tips


def blobs(entries):
    # Batch by object ID. No checkout, sibling file access or working tree changes.
    ids = list(entries)
    proc = subprocess.run(["git", "cat-file", "--batch"], cwd=HERE, check=True,
                          input="".join(x + "\n" for x in ids).encode(), stdout=subprocess.PIPE)
    pos = 0
    for oid in ids:
        end = proc.stdout.index(b"\n", pos)
        key, kind, size = proc.stdout[pos:end].split()
        if kind != b"blob" or key.decode() != oid:
            raise ValueError("unexpected Git object")
        pos = end + 1
        yield entries[oid], proc.stdout[pos:pos + int(size)].decode(errors="replace")
        pos += int(size) + 1


def tree(tip, *paths):
    for record in git("ls-tree", "-r", "-z", tip, "--", *paths).split("\0"):
        if record:
            header, path = record.split("\t", 1)
            mode, kind, oid = header.split()
            if kind == "blob" and mode.startswith("100") and path.endswith(".md"):
                yield path, oid


def ledger(history):
    result = {}
    for i, row in enumerate(history.splitlines(), 1):
        m = re.match(r"\| \*\*(\d+[A-Z])\*\* \|", row)
        branch = re.search(r"`(explore/seam-[^`]+)`", row)
        sha = re.search(r"`([a-f0-9]{7,40})`", row)
        if m and branch and sha:
            result[branch[1]] = (m[1], sha[1], "Reject" in row, i)
    return result


def read_audits():
    with AUDITS.open(encoding="utf-8", newline="") as stream:
        for line, record in enumerate(csv.DictReader(stream, delimiter="\t"), 2):
            for level in ("P2", "P3"):
                record[level] = record[level].split(" | ") if record[level] else []
            if record["tally"].split("/")[2:] != [str(len(record[k])) for k in ("P2", "P3")]:
                raise ValueError(f"referee tally mismatch at line {line}")
            yield line, record


def index_audits(db, audit):
    # A review belongs to a specific commit, never to a moved branch tip.
    commits = {sid: sha for sid, sha, _, _ in audit.values()}
    count = 0
    for line, record in read_audits():
        sid, sha = record["seam"], record["commit"]
        if sid not in commits or not sha.startswith(commits[sid]):
            continue
        count += 1
        title = f"Referee audit {record['verdict']} {record['tally']} · {record['headline']}"
        source = f"{sha}:{AUDITS.name}:{line}"
        for level in ("P2", "P3"):
            findings = record[level]
            if findings:
                metadata = "probe mutation" if any(x.startswith("P") for x in findings) else ""
                add(db, "AUDIT", sid + " " + level, source, title, " | ".join(findings), metadata)
        add(db, "AUDIT", sid + " PROBE", source, title, record["probe_notes"], "mutation blind spots")
    return count


def add(db, kind, tag, source, title, body, metadata=""):
    title, body = clean(title), clean(body)
    uid = digest("\n".join([kind, tag, source, title, body]))[:12]
    row = db.execute("INSERT INTO cards VALUES(?,?,?,?,?,?)",
                     (uid, kind, tag, source, title, body))
    db.execute("INSERT INTO words(rowid,heads,prose) VALUES(?,?,?)",
               (row.lastrowid, protect(norm(f"{tag} {title} {metadata}")), protect(norm(body))))
    return uid


def paragraphs(db, path, rev, text, label, tag):
    section, context, part = "", "", ""
    lines, first = [], 0
    paper = label in PAPERS
    headings = {}
    metadata = ""
    if paper and (m := re.fullmatch(r"(\d+)([A-Z])", tag.split()[0])):
        slug = Path(path).parent.name.split("_", 2)[-1].replace("_", " ")
        metadata = f"round {m[1]} lane {m[2]} " + re.sub(r"\bcomp\b", "composition", slug)

    def emit():
        if not lines:
            return
        body = " ".join(lines)
        kind = label
        if path == "HISTORY.md":
            if "rejected submissions" in section or "**Reject**" in body:
                kind = "REJECT"
            elif "false leads" in part or "Retired" in section:
                kind = "RETIRED"
            elif "Exact remaining wall" in body:
                kind = "WALL"
            elif "Successors to" in section or "scorecard" in part:
                kind = "UPDATE"
            elif "explore/seam-" in body and body.startswith("|"):
                kind = "LEDGER"
        heading = context or section
        body = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", body)
        span = str(first)
        if paper:
            heading = " › ".join(headings.values())
            if len(lines) > 1:
                span += f"-{first + len(lines) - 1}"
        add(db, kind, tag, f"{rev}:{path}:{span}", heading, body, metadata)
        lines.clear()

    for i, raw in enumerate(text.splitlines(), 1):
        s = raw.strip()
        heading = re.match(r"^(#+) (.+)", s)
        item = re.match(r"^(?:\||[-*] |\d+\. )", s)
        if not s or item or heading or sum(map(len, lines)) + len(s) > 850:
            emit()
        if not s or re.fullmatch(r"[|: -]+", s):
            continue
        if heading:
            section, context = heading[2], ""
            level = len(heading[1])
            headings = {k: v for k, v in headings.items() if k < level}
            headings[level] = section
            if len(heading[1]) == 2:
                part = section
        if path == "HISTORY.md" and "Wall Map" in section and re.match(r"^\d+\.", s):
            context = s
        if not lines:
            first = i
        lines.append(s)
        # Keep list continuations with their claim, including displayed equations.
        if heading or (item and (not paper or s.startswith("|"))):
            emit()
    emit()


def rebuild(db, tips, stamp):
    base = tips["main"]
    history = git("show", base + ":HISTORY.md")
    audit = ledger(history)
    docs = {}
    for path, oid in tree(base, ":/"):
        if path.startswith("rhofloor/sketches/meta/"):
            continue
        track = re.search(r"TRACK(\d+)_LEAN_STATUS\.md$", path)
        seam = re.search(r"/seam_(\d+[a-z])_", path)
        kind = {"HISTORY.md": "HISTORY", "OPEN_PROBLEMS.md": "OLD-LIST"}.get(path, "NOTE")
        if track:
            kind = "TRACK-RECORD"
        elif path.endswith("/SEAM_REPORT.md"):
            kind = "PAPER"
        tag = "Track" + track[1] if track else seam[1].upper() if seam else path.split("/")[-1]
        docs[oid] = (path, base, kind, tag)
    matched = set()
    for name in sorted(tips.keys() | audit.keys()):
        m = re.match(r"explore/seam-(\d+[a-z])-", name)
        if not m:
            continue
        sid = m[1].upper()
        review = audit.get(name)
        tip = tips.get(name, "")
        targets = [tip] if tip else []
        if review and not tip.startswith(review[1]):
            # A missing object in a shallow clone must not suppress surviving reports.
            try:
                old = git("rev-parse", "--verify", review[1] + "^{commit}").strip()
            except subprocess.CalledProcessError:
                old = ""
            if old:
                targets.append(old)
        for rev in targets:
            for path, oid in tree(rev, ":/rhofloor/sketches/blueprints/"):
                if not (path.startswith(REPORT + sid.lower() + "_") and path.endswith("/SEAM_REPORT.md")):
                    continue
                kind, tag = "UNREVIEWED", sid
                if review and rev.startswith(review[1]) and review[0] == sid:
                    matched.add(name)
                    kind = "REJECT-PAPER" if review[2] else "PAPER"
                    tag += f" H{review[3]}"
                if oid not in docs or kind != "UNREVIEWED":
                    docs[oid] = (path, rev, kind, tag)
    # Cards for one blob are inserted contiguously. Drop obsolete ranges before
    # reusing rowids, inside the same transaction as the new reference stamp.
    previous = db.execute("SELECT data FROM state WHERE name='manifest' AND stamp=?",
                          (SCHEMA,)).fetchone()
    manifest = json.loads(previous[0]) if previous else {}
    if not previous:
        db.execute("DELETE FROM cards")
        db.execute("DELETE FROM words")
    for oid, (info, low, high) in list(manifest.items()):
        if docs.get(oid) != tuple(info):
            db.execute("DELETE FROM words WHERE rowid BETWEEN ? AND ?", (low, high))
            db.execute("DELETE FROM cards WHERE rowid BETWEEN ? AND ?", (low, high))
            del manifest[oid]
    # The digest of the bundled ledger participates in the cache key. Its
    # rows are outside all Git blob ranges and can be replaced independently.
    db.execute("DELETE FROM words WHERE rowid IN (SELECT rowid FROM cards WHERE kind='AUDIT')")
    db.execute("DELETE FROM cards WHERE kind='AUDIT'")
    changed = {oid: oid for oid in docs if oid not in manifest}
    high = db.execute("SELECT coalesce(max(rowid),0) FROM cards").fetchone()[0]
    for oid, text in blobs(changed):
        path, rev, kind, tag = docs[oid]
        low = high + 1
        paragraphs(db, path, rev, text, kind, tag)
        high = db.execute("SELECT coalesce(max(rowid),0) FROM cards").fetchone()[0]
        manifest[oid] = (docs[oid], low, high)
    db.execute("INSERT OR REPLACE INTO state VALUES('manifest',?,?)", (SCHEMA, json.dumps(manifest)))
    stats = dict(base=base[:9], files=len(docs), reviews=len(audit), matched=len(matched),
                 audits=index_audits(db, audit),
                 tracks=sum(x[2] == "TRACK-RECORD" for x in docs.values()),
                 rejects=sum(x[2] == "REJECT-PAPER" for x in docs.values()),
                 rows=db.execute("SELECT count(*) FROM cards").fetchone()[0])
    db.execute("INSERT OR REPLACE INTO state VALUES('refs',?,?)", (stamp, json.dumps(stats)))
    return stats


def local(db):
    tips = refs()
    stamp = digest(SCHEMA + json.dumps(tips, sort_keys=True) + AUDITS.read_text(encoding="utf-8"))
    row = db.execute("SELECT data FROM state WHERE name='refs' AND stamp=?", (stamp,)).fetchone()
    if row:
        return json.loads(row[0])
    with db:
        db.execute("BEGIN IMMEDIATE")
        row = db.execute("SELECT data FROM state WHERE name='refs' AND stamp=?", (stamp,)).fetchone()
        return json.loads(row[0]) if row else rebuild(db, tips, stamp)


def setup(db):
    db.executescript("""
    CREATE TABLE IF NOT EXISTS state(name TEXT PRIMARY KEY, stamp TEXT, data TEXT);
    CREATE TABLE IF NOT EXISTS cards(id TEXT UNIQUE,kind TEXT,tag TEXT,source TEXT,title TEXT,body TEXT);
    CREATE INDEX IF NOT EXISTS by_tag ON cards(tag);
    CREATE VIRTUAL TABLE IF NOT EXISTS words USING fts5(heads,prose,tokenize='porter unicode61');
    """)


def outside(db):
    setup(db)
    db.executescript("""
    CREATE TABLE IF NOT EXISTS feeds(feed TEXT PRIMARY KEY, ok INTEGER, rev TEXT,
      newest TEXT, problem TEXT);
    CREATE TABLE IF NOT EXISTS items(feed TEXT, work TEXT, day TEXT, id TEXT UNIQUE,
      changed INTEGER, PRIMARY KEY(feed,work));
    """)


def publish(db, feed, rev, rows, now):
    old = dict(db.execute("SELECT work,id FROM items WHERE feed=?", (feed,)))
    new = {r[0] for r in rows}
    if not rows or len(rows) != len(new) or any(not r[3].strip() for r in rows):
        raise ValueError("empty, duplicate or invalid items")
    if rev != "rolling" and len(new) < len(old) * 0.75:
        raise ValueError("large catalog loss")
    if rev == "rolling":
        for work, day, url, _, _ in rows:
            if work in old:
                prior = db.execute("SELECT source FROM cards WHERE id=?", (old[work],)).fetchone()[0]
                if int(url.rsplit("v", 1)[1]) < int(prior.rsplit("v", 1)[1]):
                    raise ValueError("feed version rollback")
    # A rolling feed's missing entries only fell off the front page.
    expired = set() if rev == "rolling" else old.keys() - new
    changed = 0
    with db:
        for work in list(expired) + list(new):
            if work in old:
                key = old[work]
                db.execute("DELETE FROM words WHERE rowid=(SELECT rowid FROM cards WHERE id=?)", (key,))
                db.execute("DELETE FROM cards WHERE id=?", (key,))
        for work in expired:
            db.execute("DELETE FROM items WHERE feed=? AND work=?", (feed, work))
        for work, day, url, title, excerpt in rows:
            uid = add(db, "LEAD", feed + " " + day, url, title, excerpt)
            if uid != old.get(work):
                db.execute("INSERT OR REPLACE INTO items VALUES(?,?,?,?,?)",
                           (feed, work, day, uid, now))
                changed += 1
        db.execute("INSERT OR REPLACE INTO feeds VALUES(?,?,?,?,?)",
                   (feed, now, rev, max(r[1] for r in rows), ""))
    return changed, len(expired)


def seed_citations(db):
    # Make the bundled sources available on the first offline query too.
    stamp = hashlib.sha256(sources.CITATIONS.read_bytes()).hexdigest()
    if db.execute("SELECT 1 FROM state WHERE name='cited' AND stamp=?", (stamp,)).fetchone():
        return
    for name in sources.MANUAL:
        rev, rows = sources.fetch(name)
        publish(db, name, rev, rows, 0)
    with db:
        db.execute("INSERT OR REPLACE INTO state VALUES('cited',?, '')", (stamp,))


def sync(db):
    failures, results = 0, []
    for name in sources.FEEDS:
        try:
            rev, rows = sources.fetch(name)
            changed, gone = publish(db, name, rev, rows, int(time.time()))
            results.append(f"{name} {len(rows)} @{rev[:10]} +/~{changed} -{gone}")
        except (OSError, ValueError, KeyError, IndexError, TypeError, sqlite3.Error,
                sources.ET.ParseError) as e:
            failures += 1
            error = type(e).__name__ + " " + clip(clean(str(e)), 72)
            with db:
                db.execute("""INSERT INTO feeds VALUES(?,0,'','',?)
                              ON CONFLICT(feed) DO UPDATE SET problem=excluded.problem""",
                           (name, error))
            results.append(f"{name} FAILED (kept prior) {error}")
    return "\n".join(results), int(bool(failures))


def health(db, detail=False):
    feeds = {r[0]: r[1:] for r in db.execute("SELECT * FROM feeds")}
    if not feeds:
        return "outside empty (run sync)"
    if not detail and feeds.keys() <= set(sources.MANUAL) and not any(v[-1] for v in feeds.values()):
        return "bundled citations only (sync for live)"
    out = []
    for name in sources.FEEDS:
        ok, rev, newest, problem = feeds.get(name, (0, "", "", "missing"))
        age = int((time.time() - ok) / 3600)
        if name not in feeds:
            out.append(f"{name} not synced" if detail else f"{name}:missing")
            continue
        state = "FAILED" if problem else "stale" if age >= 36 else "ok"
        if rev == "manual" and not problem:
            state = "bundled"
        if rev == "rolling" and newest and newest < time.strftime("%Y-%m-%d", time.gmtime(time.time()-2*86400)):
            state = "old-feed" if state == "ok" else state
        if detail:
            count = db.execute("SELECT count(*) FROM items WHERE feed=?", (name,)).fetchone()[0]
            if state == "bundled":
                out.append(f"{name} {state} {count} latest={newest or '?'}")
            else:
                out.append(f"{name} {state} {count} @{rev[:10]} last-ok={age if ok else '?'}h "
                           f"latest={newest or '?'} {problem}".rstrip())
        elif state not in ("ok", "bundled"):
            out.append(f"{name}:{state}")
    return ("\n" if detail else " ").join(out) or "feeds ok"


def terms_unlimited(text):
    return re.findall(r"[^\W_]+", norm(text))


def terms(text):
    keys = terms_unlimited(text)
    skip = {"and", "or", "for", "the", "to", "on", "of", "in", "is", "vs", "a", "an", "neq"}
    return list(dict.fromkeys(k for k in keys if k not in skip))[:10]


def retrieve(db, keys, kinds=(), since="", recent=False, *, seam="", donor="", any_term=False):
    # Bind quoted tokens only. A user query never becomes SQLite or FTS syntax.
    if not keys and not recent:
        return []
    columns = "c.id,c.kind,c.tag,c.source,c.title,c.body"
    sql = f"SELECT {columns} FROM cards c"
    where, params = [], []
    if keys:
        sql += " JOIN words ON c.rowid=words.rowid"
        where.append("words MATCH ?")
        op = " OR " if any_term else " AND "
        params.append(op.join('"' + protect(k) + '"' for k in keys))
    if seam:
        # Scope before BM25 and LIMIT. A mention in a successor is not a hit.
        where.append("(c.tag=? OR c.tag GLOB ?)")
        params.extend((seam.upper(), seam.upper() + " *"))
    if donor:
        # Only scoped cards, never a free-text mention of the donor.
        where.append("(c.tag GLOB ? OR c.tag GLOB ?)")
        params.extend(prefix + donor + " *" for prefix in ("[0-9][0-9]", "[0-9][0-9][0-9]"))
    if kinds:
        where.append("c.kind IN (" + ",".join("?" for _ in kinds) + ")")
        params.extend(kinds)
    if recent:
        sql += " JOIN items i ON i.id=c.id"
        where.append("i.day>=?")
        params.append(since)
    order = ("row_number() OVER (PARTITION BY i.feed ORDER BY i.day DESC,i.changed DESC,c.rowid),i.day DESC"
             if recent else "bm25(words,2,1)")
    # In a scoped report, a heading can match hundreds of short fragments.
    # Keep the body candidates available for the second ranking pass.
    params.append(1024 if seam else 80)
    return db.execute(sql + " WHERE " + " AND ".join(where) +
                      " ORDER BY " + order + ",c.rowid LIMIT ?", params).fetchall()


def choose(rows, limit, by_feed=False):
    if limit <= 0:
        return []
    selected, seen = [], set()
    for row in rows:
        key = row[2].split()[0] if by_feed else (row[1], row[3].rsplit(":", 1)[0])
        if key in seen:
            continue
        seen.add(key)
        selected.append(row)
        if len(selected) == limit:
            break
    return selected


def round_ledger(number):
    """Machine export for sync_round. Keep the original TSV field order."""
    main = git("rev-parse", "--verify", "refs/heads/main").strip()
    entries = {sid: (branch, sha) for branch, (sid, sha, _, _) in
               ledger(git("show", main + ":HISTORY.md")).items() if int(sid[:-1]) == number}
    records = {}
    for _, record in read_audits():
        sid = record["seam"]
        if sid in entries and record["commit"].startswith(entries[sid][1]):
            records[sid] = record
    return dict(entries=entries, records=records)


def cross(db, caller, query, limit):
    """One ranked hit per other lane. Gauge owns the method STOP labels."""
    donors = [k for k in LANES if k != caller]
    keys = terms(query)
    walls_only = "stop" in keys
    topic = [k for k in keys if k != "stop"]
    wanted = set(topic)
    header = f"Cross · excluding {caller} · STOP = method wall · recall show ID"
    walls = {}
    try:
        report = subprocess.check_output([HERE.parents[3] / "tools/gauge", "briefing", "all"],
                                         text=True, stderr=subprocess.PIPE, timeout=5)
    except (OSError, subprocess.SubprocessError):
        report = ""
        header += " · gauge unavailable"
    for line in report.splitlines():
        match = re.match(r"STOP .+ · (\d+([A-Z])) L", line)
        if match and match[2] in donors and wanted <= set(terms_unlimited(line)):
            walls.setdefault(match[2], line)
    lines = []
    for donor in donors:
        if walls_only or (topic and donor in walls):
            if donor in walls:
                lines.append(f"{donor} · {walls[donor]}")
            continue
        if not topic:
            # PROBE is present for every indexed audit, including zero P2.
            row = db.execute("""SELECT tag,title FROM cards WHERE kind='AUDIT'
                                AND tag GLOB ? ORDER BY CAST(tag AS INT) DESC LIMIT 1""",
                             ("[0-9]*" + donor + " PROBE",)).fetchone()
            if row:
                lines.append(row[0].split()[0] + " · " + row[1].partition(" · ")[2]
                             + (" | " + walls[donor] if donor in walls else ""))
            continue
        rows = retrieve(db, topic, ("PAPER", "AUDIT"), donor=donor)
        if rows:
            rows.sort(key=lambda r: (r[5].startswith(("#", "|", "~~~", "```")),
                                     -len(wanted.intersection(terms_unlimited(r[5]))),
                                     not re.search(r"countermodel|obstruction|barrier|counterexample",
                                                   r[5], re.I),
                                     -int(r[2].split()[0][:-1])))
            lines.append(render(rows[0]))
    if not lines:
        return header + "\nNo indexed match in other lanes. Absence proves nothing."
    share = (limit - 1 - len(header.encode())) // len(lines) - 1
    return "\n".join([header] + [clip(line, share) for line in lines])


def scoped_papers(db, sid, topic):
    # Sparse queries often mix the ledger's wording with a result expressed
    # only as a formula in the manuscript. Relax topic conjunctions only
    # inside the requested report. Never relax the seam itself.
    keys = topic or [sid]
    rows = retrieve(db, keys, PAPERS, seam=sid)
    partial = False
    if topic and not any(not r[5].startswith("#") for r in rows):
        rows = retrieve(db, keys, PAPERS, seam=sid, any_term=True)
        partial = True

    def overlap(text):
        words = set(terms_unlimited(text))
        return sum(1 if len(k) < 3 else 3 for k in topic
                   if k in words or k.removesuffix("s") in words or k + "s" in words)

    def priority(row):
        body = row[5]
        sections = row[4].split(" › ")
        # BM25 breaks ties. Prefer content to a heading, path or preamble
        # and give the local section more weight than an inherited title.
        score = overlap(body) + overlap(" ".join(sections[1:])) if topic else 0
        overview = re.search(r"result|claim|finding|theorem|conclusion", sections[-1], re.I)
        return (row[1] == "UNREVIEWED", body.startswith(("#", "~~~", "```", "|")),
                body.lower().startswith(("stage ", "base ")),
                bool(re.search(r"reproduction|finite verification", row[4], re.I)), -score,
                not overview, len(body) < 120,
                int(row[3].rsplit(":", 1)[-1].split("-")[0]) if not topic or overview else 0)

    rows.sort(key=priority)
    # Give a second, different section room when it supports the same query.
    if not rows or not topic:
        return rows[:1], partial
    for row in rows[1:]:
        if row[4] == rows[0][4] or row[1] != rows[0][1]:
            continue
        if row[5].startswith(("#", "|", "Stage ")) or len(row[5]) < 65:
            continue
        if overlap(row[5]):
            return [rows[0], row], partial
    return rows[:1], partial


def seam_results(db, sid, keys, warnings, scope):
    query = [k for k in keys if k != sid]
    intent = {"audit", "referee", "p2", "p3"}
    wants_audit = bool(intent.intersection(query))
    levels = [k for k in query if k in ("p2", "p3")]
    topic = [k for k in query if k not in intent]
    audits = retrieve(db, [sid], ("AUDIT",), seam=sid)
    audits.sort(key=lambda r: r[2])
    if levels:
        audits = [r for r in audits if r[2].split()[1].lower() in levels]
    elif set(topic).intersection({"probe", "mutation", "mutations", "mutants"}):
        audits.sort(key=lambda r: not r[2].endswith(" PROBE"))
    elif not topic:
        audits = [r for r in audits if not r[2].endswith(" PROBE")]
    if topic:
        matching = retrieve(db, topic, ("AUDIT",), seam=sid)
        audits.sort(key=lambda r: r not in matching)
        audits = [r for r in audits if r in matching or not r[2].endswith(" PROBE")]
    if not warnings:
        warnings = retrieve(db, [sid], WARN)
    picks = choose(warnings, 2)
    if scope == "warnings":
        return (picks + audits)[:4], ""
    verdict = [r for r in retrieve(db, [sid], ("LEDGER",))
               if r[5].startswith("| **" + sid.upper() + "**")][:1]
    if wants_audit:
        return (picks + audits + verdict)[:4], "" if audits else "no matching referee entry"
    papers, partial = scoped_papers(db, sid, topic)
    note = ""
    if partial:
        note = "partial topic match" if papers else "no matching report passage"
    return (picks + verdict + papers[:1] + audits[:1] + papers[1:] + audits[1:])[:4], note


def leads(db, keys, **kwargs):
    # The same version can appear in a rolling feed and a bundled citation.
    # Deduplicate by URL, not numeric ID (two providers share the same space).
    rows = retrieve(db, keys, **kwargs)
    unique = {}
    for row in rows:
        unique.setdefault(row[3], row)
    return list(unique.values())


def find(db, ext, query, scope, via):
    keys = terms(query)
    if not keys:
        return [], "supply a topic"
    if scope == "outside":
        rows = leads(ext, keys)
        diverse = choose(rows, 4, True)
        return (diverse + [r for r in rows if r not in diverse])[:4], ""
    warnings = retrieve(db, keys, WARN)
    warnings.sort(key=lambda r: r[1] != "REJECT")
    sid = next((k for k in keys if re.fullmatch(r"\d{2,3}[a-z]", k)), "")
    if sid:
        local_rows, note = seam_results(db, sid, keys, warnings, scope)
        pivot = via or VIA.get(sid)
        if scope or not pivot:
            return local_rows, note
        room = max(int(bool(via)), 4 - len(local_rows))
        related = choose(leads(ext, terms(pivot)), min(2, room), True)
        if related:
            note = clean(note + " outside via " + clip(clean(pivot), 50))
        return local_rows[:4 - len(related)] + related, note
    audits = retrieve(db, keys, ("AUDIT",))
    if scope == "warnings":
        return (warnings + audits)[:4], ""
    matches = retrieve(db, keys, (*PAPERS, "TRACK-RECORD", "LEDGER", "NOTE", "HISTORY", "OLD-LIST"))
    if matches and matches[0][1] in ("PAPER", "REJECT-PAPER"):
        sid = matches[0][2].split()[0].lower()
    if len(keys) == 1 and re.fullmatch(r"track\d+", keys[0]):
        tag = keys[0].capitalize()
        record = db.execute("""SELECT * FROM cards WHERE tag=? AND kind='TRACK-RECORD'
                               ORDER BY body LIKE '#%' ASC, rowid LIMIT 1""", (tag,)).fetchall()
        history = retrieve(db, keys, ("HISTORY",))
        history.sort(key=lambda r: not r[5].startswith(("| Track ", "- **Track ")))
        matches = history[:1] + record + matches
    else:
        matches.sort(key=lambda r: (r[5].startswith(("~~~", "```")), r[5].startswith("#")))
    if not warnings and sid:
        warnings = retrieve(db, [sid], WARN)
    if not warnings and "goldreich4" in keys:
        warnings = retrieve(db, ["goldreich4"], WARN)
    picks = choose(warnings, 2 if sid else 1) + audits[:1]
    if scope == "local":
        return picks + choose(matches, 4 - len(picks)), ""
    external = choose(leads(ext, keys), 2, True)
    pivot = via
    note = ""
    if pivot:
        candidates = leads(ext, terms(pivot))
        related = choose(candidates, 2, True)
        if candidates:
            newest = max(candidates, key=lambda r: r[2].partition(" ")[2])
            if newest not in related:
                related = [related[0], newest]
        if related:
            external = related
            note = "outside via " + clip(clean(pivot), 50)
    external = external[:max(0, 4 - len(picks) - bool(matches))]
    n = 4 - len(picks) - len(external)
    return picks + choose(matches, n) + external, note


def render(row, full=False):
    uid, kind, tag, source, title, body = row
    title = title.replace("**", "")
    if kind == "LEAD":
        if not full:
            return f"{uid} ?{tag.rstrip()} {title} | {body}"
        scope = ""
        family = re.match(r"F(379|382|383|384|385) ", title)
        if tag.startswith("openai ") and family:
            scope = f"\nScope {source.partition('/preprints/')[0]}/lean/docs/{family[1]}.md"
        return f"{uid} LEAD ONLY {tag}\n{source}{scope}\n{title}\n{body}"
    sha, path, line = source.split(":", 2)
    if kind == "AUDIT":
        loc = f"{uid} AUDIT {tag} {sha[:8]}"
        if full:
            return f"{loc}\n{path}:{line} · reviewed {sha}\n{title}\n" + body.replace(" | ", "\n")
        return f"{loc} {body}"
    if full:
        return f"{uid} {kind} {tag}\n{source}\n{title}\n{body}"
    if path == "HISTORY.md":
        loc = "H" + line
    elif path == "OPEN_PROBLEMS.md":
        loc = "OPEN:" + line
    else:
        loc = f"{tag} {sha[:8]}:L{line}"
    if kind in PAPERS and title:
        section = title.split(" › ")[-1]
        if not body.startswith("#"):
            loc += " · " + clip(section, 54)
    if kind in ("LEDGER", "REJECT"):
        body = re.sub(r"\|\s*`explore/seam-[^`]+`\s*(?=\|)", "", body)
    return f"{uid} {kind} {loc} {body.replace('**','').replace('`','')}"


def pack(header, results, limit):
    if not results:
        return header + "\nNo indexed match. Try fewer terms or sync. Absence proves nothing."
    header = clip(header, limit // 3)
    # Share spare bytes from a short verdict or finding with the passages.
    available = limit - len(header.encode()) - 1 - len(results)
    lines = [render(row) for row in results]
    if any(r[1] == "AUDIT" for r in results):
        for i, row in enumerate(results):
            if row[1] == "LEDGER":
                lines[i] = clip(lines[i], 160)
    for rank, i in enumerate(sorted(range(len(lines)), key=lambda j: len(lines[j].encode()))):
        lines[i] = clip(lines[i], available // (len(lines) - rank))
        available -= len(lines[i].encode())
    return "\n".join([header] + lines)


def lane(letter):
    # Use one immutable main revision, even if main moves during the read.
    # No cache setup or full manuscript scan on this path.
    base = git("rev-parse", "--verify", "refs/heads/main").strip()
    history = git("show", base + ":HISTORY.md")
    rows = history.splitlines()
    donors = LANES if letter == "ALL" else letter
    reviews = [r for r in ledger(history).values() if r[0][-1] in donors]
    reviews.sort(key=lambda r: int(r[0][:-1]), reverse=True)
    records = {a["seam"]: a for _, a in read_audits()}
    lines = [f"Lane {letter} · main {base[:9]} · M manuscript, P probe"]
    walls = []
    if letter == "ALL":
        selected = [next((r for r in reviews if r[0][-1] == k), None) for k in donors]
        selected = [r for r in selected if r]
    else:
        selected = reviews[:3]
    for sid, sha, rejected, line in selected:
        record = records.get(sid)
        if record and record["commit"].startswith(sha):
            headline = record["headline"]
            catch = next((k + " " + record[k][0] for k in ("P2", "P3") if record[k]),
                         "No recorded P2/P3")
            walls.append(sid + " " + record["wall"])
        else:
            headline = clean(rows[line - 1].strip("|").split("|")[-1].replace("*", ""))
            catch = "Referee details pending"
        status = "REJECT " if rejected else ""
        lines.append(f"{sid} {sha[:12]} H{line} {status}{clip(headline, 98)}")
        lines.append("  " + clip(catch, 148 if letter == "ALL" else 176))
    if not reviews:
        return lines[0] + "\nNo audited seam on main."
    if letter == "ALL":
        return clip("\n".join(lines), 1499)
    if walls:
        lines.append("Walls · " + " / ".join(clip(w, 104) for w in walls))
    retired = False
    for line, row in enumerate(rows, 1):
        if row.startswith("#"):
            retired = "Retired" in row
        elif retired and row.startswith("- ") and re.search(r"\b\d+" + letter + r"\b", row):
            lines.append(f"Retired H{line} · " + clip(row[2:].replace("*", "").replace("`", ""), 105))
            break
    sid = reviews[0][0].lower()
    files = git("ls-tree", "-r", "--name-only", base, "--", ":/rhofloor/sketches/blueprints/")
    path = next((p for p in files.splitlines() if p.startswith(REPORT + sid + "_")
                 and p.endswith("/SEAM_REPORT.md")), "")
    if path:
        directory = Path(path).parent
        slug = directory.name.split("_", 2)[-1].replace("_", " ")
        lines.append("Search · " + clip(slug, 88))
        probe = f"probe_seam{sid}.py"
        suffix = " + " + probe if str(directory / probe) in files.splitlines() else ""
        lines.append("Read · " + path + suffix)
    else:
        lines.append(f"Inspect · recall ask {sid.upper()} at {reviews[0][1]}")
    return clip("\n".join(lines), 1499)


def command(args, main, ext):
    if args.cmd == "sync":
        return sync(ext)
    seed_citations(ext)
    stats = local(main)
    summary = f"H={stats['base']} {stats['matched']}/{stats['reviews']} reviews"
    if stats["matched"] < stats["reviews"] or stats["reviews"] < 99 or stats["tracks"] < 120:
        summary += " INCOMPLETE"
    if args.cmd == "status":
        return f"{summary} {stats['rejects']} rejects {stats['tracks']} tracks " \
               f"{stats['files']} docs {stats['rows']} passages {stats['audits']} referee reports\n{health(ext, True)}", 0
    if args.cmd == "show":
        for db in main, ext:
            hit = db.execute("SELECT * FROM cards WHERE id=?", (args.id,)).fetchone()
            if hit:
                prefix = health(ext) + "\n" if db is ext else ""
                return prefix + render(hit, True), 0
        work = sources.CITED_HANDLES.get(args.id)
        if work:
            hit = ext.execute("""SELECT c.* FROM cards c JOIN items i ON i.id=c.id
                                 WHERE i.work=?""", (work,)).fetchone()
            if hit:
                return "Original handle absent · bundled version citation\n" + render(hit, True), 0
        return "Handle missing or superseded. Query again.", 1
    if args.cmd == "new":
        results = choose(leads(ext, terms(args.query), since=args.since, recent=True), 4, True)
        note = "dated sample, one/feed"
    else:
        results, note = find(main, ext, args.query, args.only, args.via)
    header = clean(f"{summary} | ?=leads {health(ext)} {note} | show ID")
    return pack(header, results, args.bytes), 0


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bytes", type=int, help="UTF-8 cap 480..2400 (lane ≤1500)")
    sub = parser.add_subparsers(dest="cmd", required=True)
    for name in ("sync", "status"):
        sub.add_parser(name)
    sub.add_parser("show").add_argument("id")
    sub.add_parser("lane", help="latest three reviews or newest per lane, up to 1500 bytes").add_argument(
        "lane", type=str.upper, choices=(*LANES, "ALL"))
    sub.add_parser("ledger", help="export one round for sync_round (JSON)").add_argument(
        "round", type=int)
    other = sub.add_parser("cross", help="search other reviewed lanes, or list STOP walls")
    other.add_argument("lane", type=str.upper, choices=tuple(LANES))
    other.add_argument("query", nargs="*")
    ask = sub.add_parser("ask", aliases=["query"])
    ask.add_argument("query")
    ask.add_argument("--only", choices=("local", "outside", "warnings"))
    ask.add_argument("--via", help="independent outside terms")
    new = sub.add_parser("new")
    new.add_argument("query", nargs="?", default="")
    new.add_argument("--since", type=lambda s: date.fromisoformat(s).isoformat(),
                     default=time.strftime("%Y-%m-%d", time.gmtime(time.time()-7*86400)))
    args = parser.parse_args()
    if args.cmd == "ledger":
        print(json.dumps(round_ledger(args.round), ensure_ascii=False))
        return 0
    if args.cmd == "lane":
        limit = 1500 if args.bytes is None else min(1500, max(480, args.bytes))
        print(clip(lane(args.lane), limit - 1))
        return 0
    args.bytes = 1200 if args.bytes is None else min(2400, max(480, args.bytes))
    CACHE.mkdir(exist_ok=True)
    if args.cmd == "cross":
        with closing(sqlite3.connect(CACHE / "index.db", timeout=45)) as db:
            setup(db)
            local(db)
            print(cross(db, args.lane, " ".join(args.query), args.bytes))
        return 0
    with closing(sqlite3.connect(CACHE / "index.db", timeout=45)) as db, \
         closing(sqlite3.connect(CACHE / "outside.db", timeout=45)) as ext:
        setup(db)
        outside(ext)
        output, code = command(args, db, ext)
    print(clip(output, args.bytes - 1))
    return code


if __name__ == "__main__":
    try:
        sys.exit(cli())
    except (sqlite3.Error, OSError, ValueError, subprocess.CalledProcessError) as err:
        print("Recall unavailable:", clip(clean(str(err)), 220), file=sys.stderr)
        sys.exit(1)
