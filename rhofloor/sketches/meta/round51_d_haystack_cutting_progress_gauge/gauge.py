"""Local CLI for the replay and the next-lemma check."""
import argparse
import subprocess
import sys

from briefing import briefing
from docket import GOALS, LANES, QUESTIONS
from frontier import FIRST_ROUND, Frontier, HERE, read, sources, summary
from routes import preflight, witnesses


def main(argv=None):
    facts = read()
    max_round = facts[-1].round  # read enforces numeric seam order
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(FIRST_ROUND, max_round + 1),
                        default=max_round, metavar=f"{FIRST_ROUND}..{max_round}")
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("verify", "render", "list"):
        sub.add_parser(command)
    query = sub.add_parser("hunt")
    query.add_argument("key")
    query.add_argument("--via", help="required lemma or method ID")
    query.add_argument("trials", nargs="*")
    sub.add_parser("show").add_argument("seam")
    sub.add_parser("briefing", help="lane targets, recent evidence, stops and transfer gaps").add_argument(
        "lane", choices=(*LANES, "all"), type=lambda s: "all" if s.lower() == "all" else s.upper())
    args = parser.parse_args(argv)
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
    elif args.command == "briefing":
        print(briefing(board, args.lane))
    else:
        if args.through != max_round:
            raise ValueError("verify and render use the full replay")
        refs = sources(facts)
        print(summary(facts, refs))
        print(*witnesses().values(), sep="\n")
        if args.command == "render":
            from view import render
            (HERE / "index.html").write_text(render(board, refs), encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
