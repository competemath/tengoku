#!/usr/bin/env python3
"""UNTRUSTED helper. Where each stress case stands, from the notes its relay legs left in this run.

Every stress case runs as the first leg of a relay (poc-relay-case.yml): it finishes there, or it is frozen when
its leg's time is up. Each leg leaves a small note, an artifact named relay-<slug>-leg-<n> holding state.json
(the relay's own record: new, paused, done or lost) and, once the case has ended, the case's result.json.

    relayed.py overflow NOTES CASES_JSON LEGS   -> the frozen cases, as a matrix for more legs (JSON list)
    relayed.py collect  NOTES CASES_JSON OUT    -> OUT/<slug>/result.json for every case, for board.py

NOTES is a directory with one subdirectory per downloaded note (as `gh run download -p 'relay-*-leg-*'` makes
it). CASES_JSON is the config job's list of {"case", "slug"}. A case whose newest note is missing, lost, or still
frozen after its last leg is written down as a failure with the reason; nothing here can make a case pass that
the case's own result.json does not say passed.
"""
import json
import os
import re
import sys


def newest(notes, slug):
    """(leg number, state, result or None) of the newest note of this case, or None if it left none."""
    best = None
    pat = re.compile(rf"^relay-{re.escape(slug)}-leg-(\d+)$")
    for name in os.listdir(notes) if os.path.isdir(notes) else []:
        m = pat.match(name)
        if m and (best is None or int(m.group(1)) > best[0]):
            best = (int(m.group(1)), name)
    if best is None:
        return None
    d = os.path.join(notes, best[1])
    try:
        st = json.load(open(os.path.join(d, "state.json")))
    except (OSError, ValueError):
        st = {"status": "unreadable"}
    res = None
    if os.path.exists(os.path.join(d, "result.json")):
        try:
            res = json.load(open(os.path.join(d, "result.json")))
        except ValueError:
            res = None
    return best[0], st, res


def overflow(notes, cases, legs):
    out = []
    for c in cases:
        got = newest(notes, c["slug"])
        if got and got[1].get("status") == "paused":
            out.append({"case": c["case"], "slug": c["slug"], "legs": json.dumps(list(range(2, 2 + legs))), "tamper": ""})
    return out


def collect(notes, cases, out):
    for c in cases:
        # `shape:size` or `shape:size:FRUGAL_X=v,...` (a variant run beside the plain case; never on the board)
        shape, size, *variant = c["case"].split(":", 2)
        got = newest(notes, c["slug"])
        if got and got[1].get("status") == "done" and got[2] is not None:
            res = got[2]
        else:
            why = ("no leg of this case left a note" if not got else
                   f"relay: {got[1].get('status')} after leg {got[0]}" + (" (finished but wrote no result)" if got[1].get("status") == "done" else ""))
            res = {"shape": shape, "size": int(size), "pass": False, "stopped_at": "harness", "why": why, "stages": {}}
        if variant:
            res["variant"] = variant[0]
        if got:
            res["relay"] = {"legs": got[0], "status": got[1].get("status"), "ran_seconds": got[1].get("ran_seconds")}
        d = os.path.join(out, c["slug"])
        os.makedirs(d, exist_ok=True)
        json.dump(res, open(os.path.join(d, "result.json"), "w"), indent=1)


if __name__ == "__main__":
    cmd, notes, cases = sys.argv[1], sys.argv[2], json.loads(sys.argv[3])
    if cmd == "overflow":
        print(json.dumps(overflow(notes, cases, int(sys.argv[4]))))
    elif cmd == "collect":
        collect(notes, cases, sys.argv[4])
    else:
        sys.exit("relayed.py overflow|collect ...")
