#!/usr/bin/env python3
"""Second check with no code shared with witness.py. Rebuilds the 266 triples from the formulas, compares
them with the witness file and with Witness.lean, and searches for a 7-sunflower directly by backtracking."""
import re, sys
from itertools import combinations as C
from pathlib import Path
R = Path(__file__).resolve().parent.parent

def build():
    B = {frozenset(t) for t in C(range(7), 3)}
    mid = {(a, b): next(m for m in range(7) if (2*m - a - b) % 7 == 0) for a in range(7) for b in range(7)}
    B |= {frozenset((a, b, 7 + mid[a, b])) for a, b in C(range(7), 2)}
    B |= {frozenset((a, 7+b, 7+c)) for a in range(7) for b, c in C(range(7), 2) if a != mid[b, c]}
    S = [{frozenset((z, u, v)) for s in (z+1, z+8) for u, v in C(range(s, s+7), 2)} for z in (14, 29)]
    return B, S

def disjoint(masks, r, dead):
    """Are there r pairwise disjoint masks? Exhaustive: the lowest live point is used or discarded."""
    if r == 0: return True
    if len(masks) < r: return False
    key = (r, frozenset(masks))
    if key in dead: return False
    low = min(m & -m for m in masks); rest = [m for m in masks if not m & low]
    if any(disjoint([x for x in rest if not x & m], r-1, dead) for m in masks if m & low) or disjoint(rest, r, dead):
        return True
    dead.add(key); return False

def sunflower_core(F, k):
    """Core size of some k-sunflower in F, or None. Tries every possible core."""
    M = [sum(1 << x for x in t) for t in F]; pts = [1 << x for x in sorted(set().union(*F))]
    for size in (2, 1, 0):
        for core in C(pts, size):
            c = sum(core)
            if disjoint([m ^ c for m in M if m & c == c], k, set()): return size
    return None

def main():
    B, S = build(); F = B | S[0] | S[1]
    sizes = (len(B), len(S[0]), len(S[1]), len(F)); assert sizes == (182, 42, 42, 266), sizes
    rows = [frozenset(map(int, l.split())) for l in (R/"witnesses/f3_k7.txt").read_text().splitlines()]
    assert len(rows) == 266 and set(rows) == F, "witness file"
    lean = [frozenset(map(int, t)) for t in re.findall(r"\((\d+), (\d+), (\d+)\)", (R/"Witness.lean").read_text())]
    assert lean == rows, "Witness.lean"
    print("182 + 42 + 42 = 266; formulas, witness file and Witness.lean agree")
    for name, G, want in (("core 0", [(3*i, 3*i+1, 3*i+2) for i in range(7)], 0),
                          ("core 1", [(0, 2*i+1, 2*i+2) for i in range(7)], 1), ("core 2", [(0, 1, i+2) for i in range(7)], 2)):
        assert sunflower_core(G, 7) == want and sunflower_core(G[1:], 7) is None, name
    print("controls: planted 7-petal sunflowers with cores of size 0, 1, 2 found")
    assert sunflower_core(F, 7) is None; assert sunflower_core(F, 6) is not None
    print("exhaustive search over all cores: no 7-sunflower (a 6-sunflower exists)\nCROSSCHECK PASS")
if __name__ == "__main__":
    if not __debug__: sys.exit("do not run with -O")
    main()
