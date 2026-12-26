#!/usr/bin/env python3
"""Exact check that the 266 triples in witnesses/f3_k7.txt contain no 7-petal sunflower.
Integers and the standard library only. Exit 0: verified. Exit 10: family rejected. --self-test plants errors.

A sunflower of distinct triples has a core of 0, 1 or 2 points, so the family is free of them iff
  no pair of points lies in 7 triples, no point has 7 triples through it that are otherwise disjoint,
  and no 7 triples are pairwise disjoint.  Each condition is decided exactly by exhaustive search."""
import subprocess, sys, tempfile
from collections import defaultdict
from itertools import combinations
from pathlib import Path
HERE = Path(__file__).resolve().parent
K, SIZE = 7, 266

def components(sets):
    out = []
    for s in sets:
        s = set(s); hit = [c for c in out if c & s]
        out = [c for c in out if not c & s] + [s.union(*hit)]
    return out

def matching_number(sets):
    """Exact maximum number of pairwise disjoint sets (memoised subset recursion on each component)."""
    total = 0
    for comp in components(sets):
        at = {v: i for i, v in enumerate(sorted(comp))}
        by_low = defaultdict(list)
        for s in sets:
            if s[0] in comp:
                m = sum(1 << at[v] for v in s); by_low[m & -m].append(m)
        memo = {0: 0}
        def best(free):
            if free not in memo:
                low = free & -free
                memo[free] = max([best(free ^ low)] + [1 + best(free ^ m) for m in by_low[low] if m & free == m])
            return memo[free]
        total += best((1 << len(at)) - 1)
    return total

def judge(F, k=K):
    """(reason or None, maxima). None means: no k-sunflower."""
    if any(len(t) != 3 or not t[0] < t[1] < t[2] for t in F): return "not an increasing triple", None
    if len(set(F)) != len(F): return "repeated triple", None
    pair, link = defaultdict(int), defaultdict(list)
    for t in F:
        for p in combinations(t, 2): pair[p] += 1
        for x in t: link[x].append(tuple(y for y in t if y != x))
    m2 = max(pair.values())
    if m2 >= k: return "core of size 2", m2
    m1 = max(map(matching_number, link.values()))
    if m1 >= k: return "core of size 1", m1
    m0 = matching_number(F)
    if m0 >= k: return "core of size 0", m0
    return None, (m2, m1, m0)

def is_sunflower(S):
    core = set(S[0]) & set(S[1])
    return len(set(S)) == len(S) and all(set(a) & set(b) == core for a, b in combinations(S, 2))

def load(path=HERE.parent / "witnesses" / "f3_k7.txt"):
    return [tuple(map(int, l.split())) for l in Path(path).read_text().splitlines()]

def main():
    F = load(); why, m = judge(F)
    if why: print("VIOLATION:", why); return 10
    if len(F) != SIZE: print("VIOLATION: wrong size", len(F)); return 10
    print(f"{len(F)} distinct triples on {len(set().union(*F))} points")
    print("most triples on one pair, most disjoint pairs in a link, most disjoint triples:", *m)
    print(f"no 7-petal sunflower: F(3,7) >= {len(F)} > 259\nVERIFIED"); return 0

def self_test():
    F = load(); ok = []
    def t(name, cond): ok.append(bool(cond)); print("ok  " if cond else "BAD ", name)
    # Each planted error carries an explicit 7-sunflower, checked from the definition.
    unused = next(c for c in range(14) if (0, 1, c) not in F and c > 1)
    plants = [
        ("last triple replaced by a disjoint one", F[:-1] + [(44, 45, 46)], "core of size 0",
         [(1,2,12),(3,4,7),(5,8,10),(6,9,11),(14,15,16),(29,30,31),(44,45,46)]),
        ("extra triple on a full pair", F + [(0, 1, unused)], "core of size 2",
         [t_ for t_ in F if t_[:2] == (0, 1)] + [(0, 1, unused)]),
        ("extra pair at a star centre", F + [(14, 44, 45)], "core of size 1",
         [(14,15,16),(14,17,18),(14,19,20),(14,22,23),(14,24,25),(14,26,27),(14,44,45)])]
    for name, G, reason, S in plants:
        t(f"{name}: real 7-sunflower planted", len(S) == 7 and set(S) <= set(G) and is_sunflower(S))
        t(f"{name}: rejected, {reason}", judge(G)[0] == reason)
    t("repeated triple rejected", judge(F + F[:1])[0] == "repeated triple")
    t("malformed triple rejected", judge(F + [(50, 50, 51)])[0] == "not an increasing triple")
    t("genuine family rejected for six petals", judge(F, 6)[0] is not None)
    # The real entry point must exit 10 on a corrupted file and 0 on the restored one.
    with tempfile.TemporaryDirectory() as d:
        d = Path(d); (d/"checks").mkdir(); (d/"witnesses").mkdir()
        (d/"checks/witness.py").write_bytes(Path(__file__).read_bytes())
        def run(G):
            (d/"witnesses/f3_k7.txt").write_text("".join("%d %d %d\n" % x for x in G))
            return subprocess.run([sys.executable, str(d/"checks/witness.py")], capture_output=True, text=True).returncode
        t("entry point exits 10 on the same-size corruption", run(plants[0][1]) == 10)
        t("entry point exits 10 when one triple is missing", run(F[1:]) == 10)
        t("entry point exits 0 on the genuine file", run(F) == 0)
    print("SELF-TEST PASS" if all(ok) else "SELF-TEST FAILED"); return 0 if all(ok) else 1

if __name__ == "__main__": sys.exit(self_test() if "--self-test" in sys.argv[1:] else main())
