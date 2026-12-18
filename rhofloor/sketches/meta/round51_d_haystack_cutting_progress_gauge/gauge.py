"""Local CLI for the replay and the next-lemma check."""
import argparse
import subprocess
import sys

from docket import GOALS, QUESTIONS
from frontier import Frontier, HERE, read, sources
from routes import preflight, witnesses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(41, 56), default=55)
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("verify", "render", "list"):
        sub.add_parser(command)
    query = sub.add_parser("hunt")
    query.add_argument("key")
    query.add_argument("--via", help="required lemma or method ID")
    query.add_argument("trials", nargs="*")
    sub.add_parser("show").add_argument("seam")
    args = parser.parse_args()
    facts = read()
    board = Frontier.replay(facts, args.through)
    if args.command == "list":
        for key, goal in GOALS.items():
            forms = list(goal.cases)
            if goal.mode == "bound":
                forms.append("power,log-power")
            print(key, "/".join(forms), "·", goal.title)
        for key, title in QUESTIONS.items():
            print(key, "·", title)
    elif args.command == "show":
        hits = [(f, d) for f, d in board.changes if f.seam == args.seam.upper()]
        if not hits:
            raise ValueError("no evidence for this seam at cutoff")
        for f, d in hits:
            print(f"{f.ref} · {f.key} · {d.describe()}\n{f.note}")
    elif args.command == "hunt":
        print("\n".join(preflight(board, args.key, args.trials, args.via)))
    else:
        if args.through != 55:
            raise ValueError("verify and render use the full replay")
        refs = sources(facts)
        print(f"{len(facts)} claim anchors · {len(refs)} reports · all 55 seams in rounds 44–50 & 52–55")
        print(*witnesses().values(), sep="\n")
        if args.command == "render":
            from view import render
            (HERE / "index.html").write_text(render(board, refs), encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
