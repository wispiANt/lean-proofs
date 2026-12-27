"""Export only polynomial lists. Lean reconstructs the target and reads the raw multipliers."""
import json
import sys
from pathlib import Path

source = Path(__file__).resolve().parent
sys.path.insert(0, str(source))
import four_cutoff_check as checker


def encode(poly):
    return [[a, [4*i+"BHUV".index(x) for i,x in w]] for a,w in poly]


def capture(frame, event, arg):
    if event == "call" and frame.f_code.co_name == "gram" and frame.f_globals is vars(checker):
        args = frame.f_locals
        blocks.append([encode(args["M"]), [encode(args["N"]), list(map(encode, args["basis"]))]])


for n in range(4, 8):
    blocks = []
    sys.setprofile(capture)
    checker.check(n, json.loads((source / f"four-cutoff-{n}.json").read_text()))
    sys.setprofile(None)
    Path(f".lake/basis-{n}.json").write_text(json.dumps(blocks))
