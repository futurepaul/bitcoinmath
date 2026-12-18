"""Metadata only. No URL or network request depends on a local research query."""
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import html
import json
from pathlib import Path
import re
import urllib.request
import xml.etree.ElementTree as ET

GITHUB = "https://github.com/"
OA = "openai/math"
AN = "anthropics/formal-math"
DM = "google-deepmind/formal-papers-2026"
LIMIT = 4 * 1024 * 1024
# Return (identifier, publication or edition date, source, title, excerpt).
# Keys are namespaced by feed. ArXiv and Hexagon have overlapping number spaces.


def get(url):
    request = urllib.request.Request(url, headers={"User-Agent": "research-catalog/1.0"})
    with urllib.request.urlopen(request, timeout=12) as r:
        data = r.read(LIMIT + 1)
        if len(data) > LIMIT:
            raise ValueError("response over cap")
        return data.decode("utf-8")


def commits(repo, n=1):
    rows = json.loads(get(f"https://api.github.com/repos/{repo}/commits?per_page={n}"))
    if not rows or not all(re.fullmatch("[a-f0-9]{40}", row["sha"]) for row in rows):
        raise ValueError("missing commit")
    return rows


def plain(text):
    return html.unescape(re.sub(r"</?[a-zA-Z][^>]*>", "", text)).strip()


def catalog(text, rev):
    count = re.search(r"([\d,]+) manuscripts covering ([\d,]+) result families", text)
    blocks = re.split(r"(?m)^&emsp;\[", text)
    if not count or len(blocks) - 1 != int(count[1].replace(",", "")):
        raise ValueError("catalog count changed")
    family = ""
    for prev, block in zip(blocks, blocks[1:]):
        ids = re.findall(r"\*\*(\d{3})\. ", prev)
        if ids:
            family = ids[-1]
        line, _, rest = block.partition("\n")
        m = re.fullmatch(r"(.+)\]\((preprints/.+\.pdf)\).*", line)
        if not m or not family:
            raise ValueError("catalog format changed")
        title, path = m.groups()
        date = re.search(r"([A-Z][a-z]+-\d{1,2}-20\d\d)/", path)
        day = datetime.strptime(date[1], "%B-%d-%Y").date().isoformat() if date else ""
        abstract = plain(rest.split("</td>", 1)[0])
        yield path, day, f"{GITHUB}{OA}/blob/{rev}/{path}", f"F{family} {plain(title)}", abstract


def projects(text, rev):
    for line in text.splitlines():
        if line.startswith("| [`"):
            m = re.match(r"\| \[`([^/]+)/`\]\(\1/\) \| (.*?) \| (.*) \|", line)
            if not m:
                raise ValueError("project table changed")
            yield m[1], "", f"{GITHUB}{AN}/tree/{rev}/{m[1]}", m[1], m[2] + " " + m[3]


def changes(log):
    # A removal supersedes older additions. This is a delta view, not an inventory.
    seen = set()
    for row in log:
        mode = None
        for line in row["commit"]["message"].splitlines():
            action = re.fullmatch(r"(Added|Updated|Removed) \(\d+\):", line)
            if action:
                mode = action[1]
            if not (mode and line.startswith("- ")):
                continue
            path, _, detail = line[2:].partition(" ")
            path = path.replace("arXiv:", "arxiv/")
            if path.startswith(".github/") or path in seen:
                continue
            seen.add(path)
            if mode == "Removed":
                continue
            if not re.fullmatch(r"(arxiv|journals|other|books)/[\w.-]+", path):
                raise ValueError("unknown shard path")
            day = row["commit"]["committer"]["date"][:10]
            url = f"{GITHUB}{DM}/blob/{row['sha']}/{path}/formalization.yaml"
            yield path, day, url, detail, f"{mode} {path}. Check source version and status.axioms."


def rss(text, arxiv):
    tree = ET.fromstring(text)
    for item in tree.findall("./channel/item"):
        link = item.findtext("link", "")
        title = item.findtext("title", "")
        desc = plain(item.findtext("description", ""))
        creator = item.findtext("{http://purl.org/dc/elements/1.1/}creator", "")
        day = parsedate_to_datetime(item.findtext("pubDate")).astimezone(timezone.utc).date()
        if arxiv:
            version = re.match(r"arXiv:(\d{4}\.\d{4,5})(v\d+)\b", desc)
            if not version or link != "https://arxiv.org/abs/" + version[1]:
                raise ValueError("unknown arXiv version")
            key = version[1]
            link += version[2]
        else:
            version = re.fullmatch(r"https://hexagonmath.org/(\d{4}\.\d+)v\d+", link)
            if not version:
                raise ValueError("unknown Hexagon version")
            key = version[1]
        yield key, day.isoformat(), link, title, f"{creator} {desc}"


# Versioned citations recorded in 52X and 53W. Old handles can be absent
# from an unsynced checkout even while that precise edition is bundled.
CITED_HANDLES = {"4d9ad09ecbd3": "arXiv:2612.29353v1", "9d80733604a4": "Hexagon:2612.02958v1",
                 "5b0bd6cea522": "Hexagon:2612.03796v1", "a473885962d6": "Hexagon:2612.03715v1"}
CITATIONS = Path(__file__).with_name("eccc.tsv")
MANUAL = ("eccc-manual", "arXiv-cited", "hex-cited")


def cited(feed):
    # Blank days deliberately stay out of "new". Do not invent a listing date
    # from a paper ID or confuse a Hexagon work with the same arXiv number.
    for line in CITATIONS.read_text(encoding="utf-8").splitlines():
        day, ident, title, memo = line.split("\t")
        if re.fullmatch(r"TR\d\d-\d{3}", ident):
            name = "eccc-manual"
            url = f"https://eccc.weizmann.ac.il/report/20{ident[2:4]}/{ident[5:]}/"
        elif re.fullmatch(r"arXiv:\d{4}\.\d{5}v\d+", ident):
            name = "arXiv-cited"
            url = "https://arxiv.org/abs/" + ident.split(":")[1]
        elif re.fullmatch(r"Hexagon:\d{4}\.\d{5}v\d+", ident):
            name = "hex-cited"
            url = "https://hexagonmath.org/" + ident.split(":")[1]
        else:
            raise ValueError("unknown citation identifier")
        if name == feed:
            yield ident, day, url, ident + " " + title, memo


FEEDS = ("openai", "anthropic", "deepmind26", "ax.CC", "ax.CO", "hex.CC", *MANUAL)


def fetch(name):
    if name in MANUAL:
        return "manual", list(cited(name))
    if name == "deepmind26":
        log = commits(DM, 100)
        return log[0]["sha"], list(changes(log))
    if name in ("openai", "anthropic"):
        repo, filename, parse = ((OA, "CONTENTS.md", catalog) if name == "openai"
                                 else (AN, "README.md", projects))
        rev = commits(repo)[0]["sha"]
        text = get(f"https://raw.githubusercontent.com/{repo}/{rev}/{filename}")
        return rev, list(parse(text, rev))
    url = {"ax.CC": "https://rss.arxiv.org/rss/cs.CC",
           "ax.CO": "https://rss.arxiv.org/rss/math.CO",
           "hex.CC": "https://hexagonmath.org/rss/cs.CC"}[name]
    return "rolling", list(rss(get(url), name.startswith("ax.")))
