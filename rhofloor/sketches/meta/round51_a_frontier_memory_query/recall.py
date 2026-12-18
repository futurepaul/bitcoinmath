"""Bounded local research lookup. Only 'sync' makes HTTP requests."""
import argparse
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
SCHEMA = "4"
REPORT = "rhofloor/sketches/blueprints/seam_"
WARN = ("REJECT", "RETIRED", "WALL", "UPDATE")
# Literature search pivots only. No claim of implication.
VIA = {"39a": "VNP", "50n": "sunflowers", "50i": "F379 Fourier",
       "50f": "XOR", "50w": "witness isolation", "50s": "proofdoors"}
MATH = (
    (r"\\(?:mathrm|mathsf|mathbf|mathcal|text)\{([^{}]+)\}", r"\1"),
    (r"\btrack[ _-]*(\d+)", r"track\1"),
    (r"\bseam[ _-]*(\d+[a-z])", r"\1"),
    (r"\bac\s*\^?\s*0\s*\[\s*(\d+)\s*\]", r"ac0mod\1"),
    (r"\bmod[ _{]*(\d+)", r"mod\1"),
    (r"\bthr\s*(?:∘|\\circ|of|[- ])\s*thr\b", "thrthr"),
    (r"\b(?:erh|rh)\b", "riemann hypothesis"),
    (r"\bvp\s*(?:≠|!=|vs\.?|\\neq?)\s*vnp\b", "vp vnp"),
    (r"\bq[_ ]?(\d+)\b", r"q\1"),
    (r"\bgoldreich4spec\b", "goldreich4"),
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


def add(db, kind, tag, source, title, body):
    title, body = clean(title), clean(body)
    uid = digest("\n".join([kind, tag, source, title, body]))[:12]
    row = db.execute("INSERT INTO cards VALUES(?,?,?,?,?,?)",
                     (uid, kind, tag, source, title, body))
    db.execute("INSERT INTO words(rowid,heads,prose) VALUES(?,?,?)",
               (row.lastrowid, protect(norm(tag + " " + title)), protect(norm(body))))
    return uid


def paragraphs(db, path, rev, text, label, tag):
    section, context, part = "", "", ""
    lines, first = [], 0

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
        add(db, kind, tag, f"{rev}:{path}:{first}", heading, body)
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
            if len(heading[1]) == 2:
                part = section
        if path == "HISTORY.md" and "Wall Map" in section and re.match(r"^\d+\.", s):
            context = s
        if not lines:
            first = i
        lines.append(s)
        if item or heading:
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
                 tracks=sum(x[2] == "TRACK-RECORD" for x in docs.values()),
                 rejects=sum(x[2] == "REJECT-PAPER" for x in docs.values()),
                 rows=db.execute("SELECT count(*) FROM cards").fetchone()[0])
    db.execute("INSERT OR REPLACE INTO state VALUES('refs',?,?)", (stamp, json.dumps(stats)))
    return stats


def local(db):
    tips = refs()
    stamp = digest(SCHEMA + json.dumps(tips, sort_keys=True))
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
    out = []
    for name in sources.FEEDS:
        ok, rev, newest, problem = feeds.get(name, (0, "", "", "missing"))
        age = int((time.time() - ok) / 3600)
        state = "FAILED" if problem else "stale" if age >= 36 else "ok"
        if rev == "rolling" and newest and newest < time.strftime("%Y-%m-%d", time.gmtime(time.time()-2*86400)):
            state = "old-feed" if state == "ok" else state
        if detail:
            count = db.execute("SELECT count(*) FROM items WHERE feed=?", (name,)).fetchone()[0]
            out.append(f"{name} {state} {count} @{rev[:10]} last-ok={age if ok else '?'}h "
                       f"latest={newest or '?'} {problem}".rstrip())
        elif state != "ok":
            out.append(f"{name}:{state}")
        elif rev == "manual":
            out.append(f"ECCC manual {newest}")
    return ("\n" if detail else " ").join(out)


def terms(text):
    keys = re.findall(r"[^\W_]+", norm(text))
    skip = {"and", "or", "for", "the", "to", "on", "of", "in", "is", "vs", "a", "an", "neq"}
    return list(dict.fromkeys(k for k in keys if k not in skip))[:10]


def retrieve(db, keys, kinds=(), since="", recent=False):
    # Bind quoted tokens only. A user query never becomes SQLite or FTS syntax.
    if not keys and not recent:
        return []
    columns = "c.id,c.kind,c.tag,c.source,c.title,c.body"
    sql = f"SELECT {columns} FROM cards c"
    where, params = [], []
    if keys:
        sql += " JOIN words ON c.rowid=words.rowid"
        where.append("words MATCH ?")
        params.append(" AND ".join('"' + protect(k) + '"' for k in keys))
    if kinds:
        where.append("c.kind IN (" + ",".join("?" for _ in kinds) + ")")
        params.extend(kinds)
    if recent:
        sql += " JOIN items i ON i.id=c.id"
        where.append("i.day>=?")
        params.append(since)
    order = ("row_number() OVER (PARTITION BY i.feed ORDER BY i.day DESC,i.changed DESC,c.rowid),i.day DESC"
             if recent else "bm25(words,2,1)")
    return db.execute(sql + " WHERE " + " AND ".join(where) +
                      " ORDER BY " + order + " LIMIT 80", params).fetchall()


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


def find(db, ext, query, scope, via):
    keys = terms(query)
    if not keys:
        return [], "supply a topic"
    if scope == "outside":
        rows = retrieve(ext, keys)
        diverse = choose(rows, 4, True)
        return (diverse + [r for r in rows if r not in diverse])[:4], ""
    warnings = retrieve(db, keys, WARN)
    warnings.sort(key=lambda r: r[1] != "REJECT")
    if scope == "warnings":
        return warnings[:4], ""
    matches = retrieve(db, keys, ("PAPER", "REJECT-PAPER", "UNREVIEWED", "TRACK-RECORD", "LEDGER",
                                  "NOTE", "HISTORY", "OLD-LIST"))
    # Keep one adjacent negative result even if the query is a phrase inside a paper.
    sid = next((k for k in keys if re.fullmatch(r"\d{2,3}[a-z]", k)), "")
    if sid:
        matches = [r for r in matches if r[2].split()[0].lower() == sid or
                   (r[1] in ("LEDGER", "HISTORY") and sid in r[5].lower())]
    explicit_sid = bool(sid)
    if not sid and matches and matches[0][1] in ("PAPER", "REJECT-PAPER"):
        sid = matches[0][2].split()[0].lower()
    if len(keys) == 1 and re.fullmatch(r"track\d+", keys[0]):
        tag = keys[0].capitalize()
        record = db.execute("""SELECT * FROM cards WHERE tag=? AND kind='TRACK-RECORD'
                               ORDER BY body LIKE '#%' ASC, rowid LIMIT 1""", (tag,)).fetchall()
        history = retrieve(db, keys, ("HISTORY",))
        history.sort(key=lambda r: not r[5].startswith(("| Track ", "- **Track ")))
        matches = history[:1] + record + matches
    elif explicit_sid and len(keys) == 1:
        # A report can have hundreds of matching passages. Reserve the verdict
        # even if ranking put it below the candidate cut.
        ledger_rows = retrieve(db, keys, ("LEDGER",))
        direct = [r for r in ledger_rows if r[5].startswith("| **" + sid.upper() + "**")]
        matches = direct + [r for r in matches if r[1] != "LEDGER"]
    else:
        matches.sort(key=lambda r: (r[5].startswith(("~~~", "```")), r[5].startswith("#")))
    if not warnings and sid:
        warnings = retrieve(db, [sid], WARN)
    if not warnings and "goldreich4" in keys:
        warnings = retrieve(db, ["goldreich4"], WARN)
    picks = choose(warnings, 2 if sid else 1)
    if scope == "local":
        return picks + choose(matches, 4 - len(picks)), ""
    external = choose(retrieve(ext, keys), 2, True)
    pivot = via or (VIA.get(sid) if explicit_sid else None)
    note = ""
    if pivot:
        candidates = retrieve(ext, terms(pivot))
        related = choose(candidates, 2, True)
        if candidates:
            newest = max(candidates, key=lambda r: r[2].partition(" ")[2])
            if newest not in related:
                related = [related[0], newest]
        if related:
            external = related
            note = "outside via " + clip(clean(pivot), 50)
    if matches and len(picks) == 2:
        external = external[:1]
    n = 4 - len(picks) - len(external)
    return picks + choose(matches, n) + external, note


def render(row, full=False):
    uid, kind, tag, source, title, body = row
    title = title.replace("**", "")
    if kind == "LEAD":
        if not full:
            return f"{uid} ?{tag} {title} | {body}"
        scope = ""
        family = re.match(r"F(379|382|383|384|385) ", title)
        if tag.startswith("openai ") and family:
            scope = f"\nScope {source.partition('/preprints/')[0]}/lean/docs/{family[1]}.md"
        return f"{uid} LEAD ONLY {tag}\n{source}{scope}\n{title}\n{body}"
    sha, path, line = source.split(":", 2)
    if full:
        return f"{uid} {kind} {tag}\n{source}\n{title}\n{body}"
    if path == "HISTORY.md":
        loc = "H" + line
    elif path == "OPEN_PROBLEMS.md":
        loc = "OPEN:" + line
    else:
        loc = f"{tag} {sha[:8]}:L{line}"
    if kind in ("LEDGER", "REJECT"):
        body = re.sub(r"`explore/seam-[^`]+`", "", body)
    return f"{uid} {kind} {loc} {body.replace('**','').replace('`','')}"


def pack(header, results, limit):
    if not results:
        return header + "\nNo indexed match. Try fewer terms or sync. Absence proves nothing."
    header = clip(header, limit // 3)
    share = (limit - len(header.encode()) - 1) // len(results) - 1
    return "\n".join([header] + [clip(render(row), share) for row in results])


def command(args, main, ext):
    if args.cmd == "sync":
        return sync(ext)
    stats = local(main)
    summary = f"H={stats['base']} {stats['matched']}/{stats['reviews']} reviews"
    if stats["matched"] < stats["reviews"] or stats["reviews"] < 99 or stats["tracks"] < 120:
        summary += " INCOMPLETE"
    if args.cmd == "status":
        return f"{summary} {stats['rejects']} rejects {stats['tracks']} tracks " \
               f"{stats['files']} docs {stats['rows']} passages\n{health(ext, True)}", 0
    if args.cmd == "show":
        for db in main, ext:
            hit = db.execute("SELECT * FROM cards WHERE id=?", (args.id,)).fetchone()
            if hit:
                prefix = health(ext) + "\n" if db is ext else ""
                return prefix + render(hit, True), 0
        return "Handle missing or superseded. Query again.", 1
    if args.cmd == "new":
        results = choose(retrieve(ext, terms(args.query), since=args.since, recent=True), 4, True)
        note = "dated sample, one/feed"
    else:
        results, note = find(main, ext, args.query, args.only, args.via)
    header = clean(f"{summary} | ?=leads {health(ext)} {note} | show ID")
    return pack(header, results, args.bytes), 0


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bytes", type=int, default=1200, help="UTF-8 cap 480..2400")
    sub = parser.add_subparsers(dest="cmd", required=True)
    for name in ("sync", "status"):
        sub.add_parser(name)
    sub.add_parser("show").add_argument("id")
    ask = sub.add_parser("ask")
    ask.add_argument("query")
    ask.add_argument("--only", choices=("local", "outside", "warnings"))
    ask.add_argument("--via", help="independent outside terms")
    new = sub.add_parser("new")
    new.add_argument("query", nargs="?", default="")
    new.add_argument("--since", type=lambda s: date.fromisoformat(s).isoformat(),
                     default=time.strftime("%Y-%m-%d", time.gmtime(time.time()-7*86400)))
    args = parser.parse_args()
    args.bytes = min(2400, max(480, args.bytes))
    CACHE.mkdir(exist_ok=True)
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
