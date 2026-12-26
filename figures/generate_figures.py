#!/usr/bin/env python3
"""Figures for the #20 partial. Needs matplotlib. Counts are taken from the witness file and asserted."""
import sys
from collections import Counter
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
HERE = Path(__file__).resolve().parent; sys.path.insert(0, str(HERE.parent/"checks")); sys.dont_write_bytecode = True
from witness import load, judge, matching_number
BLUE, ORANGE, INK, MUTED, BG = "#2a78d6", "#eb6834", "#0b0b0b", "#52514e", "#fcfcfb"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "text.color": INK, "svg.hashsalt": "20", "axes.facecolor": BG})
def save(fig, name):
    for ext in ("png", "svg"):
        fig.savefig(HERE/f"{name}.{ext}", dpi=170, bbox_inches="tight", facecolor=BG, metadata={"Date": None} if ext == "svg" else None)
    plt.close(fig)

F = load(); assert judge(F) == (None, (6, 6, 6)) and len(F) == 266
block = [t for t in F if t[2] < 14]; stars = [[t for t in F if t[0] == z] for z in (14, 29)]
level = Counter(sum(x < 7 for x in t) for t in block)
assert (len(block), *map(len, stars)) == (182, 42, 42) and level == {3: 35, 2: 21, 1: 126}
assert matching_number(block) == 4 and [matching_number(s) for s in stars] == [1, 1]
assert set(Counter(p for t in block for p in combinations(t, 2)).values()) == {6}

def construction():
    fig, ax = plt.subplots(figsize=(11, 5.4)); ax.set_aspect("equal"); ax.axis("off")
    top, bot = [(i*.95, 1.9) for i in range(7)], [(i*.95, 0) for i in range(7)]
    pos = lambda v: top[v] if v < 7 else bot[v-7]
    ex = [((0, 1, 2), 0), ((3, 5, 11), 0), ((6, 8, 10), 0)]      # one triple of each type
    for t, _ in ex:
        assert t in block
        if t == (0, 1, 2):
            ax.plot([0, 1.9], [1.9, 1.9], color=BLUE, lw=9, alpha=.3, solid_capstyle="round")
        else:
            ax.fill(*zip(*map(pos, t)), facecolor=BLUE, alpha=.22, edgecolor=BLUE, lw=1.6, joinstyle="round")
    for v in range(14):
        x, y = pos(v); ax.plot(x, y, "o", ms=9, color=BLUE, mec=BG, mew=1.5, zorder=4)
        ax.text(x, y+(.28 if v < 7 else -.42), str(v), ha="center", color=MUTED, fontsize=9)
    ax.text(2.85, 3.25, "Block: 182 triples on 14 points", ha="center", fontsize=12, weight="bold")
    ax.text(2.85, 2.8, "every pair of points in exactly 6 triples", ha="center", color=MUTED)
    ax.text(2.85, -1.0, "35 triples inside the top row,\n21 with two points on top, 126 with one\n(one example of each is shaded)", ha="center", va="top", color=MUTED)
    ax.text(2.85, -2.75, "at most 4 disjoint triples", ha="center")
    for z, S, cx in ((14, stars[0], 8.6), (29, stars[1], 12.9)):
        P = {z: (cx, 1.0)}
        for side, s in ((-1, z+1), (1, z+8)):
            for i in range(7): P[s+i] = (cx+side*1.08+.72*cos(pi/2+2*pi*i/7), 1.0+.72*sin(pi/2+2*pi*i/7)-(0))
        for _, u, v in S: ax.plot(*zip(P[u], P[v]), color=ORANGE, lw=.8, alpha=.75, zorder=2)
        for v, (x, y) in P.items():
            if v != z: ax.plot(x, y, "o", ms=6, color=ORANGE, mec=BG, mew=1, zorder=4)
        ax.plot(cx, 2.35, "o", ms=11, color=ORANGE, mec=BG, mew=1.5, zorder=4); ax.text(cx+.25, 2.35, f"centre {z}", va="center", color=MUTED, fontsize=9)
        ax.text(cx, 3.25, "Star: 42 triples", ha="center", fontsize=12, weight="bold")
        ax.text(cx, 2.8, "centre + one drawn edge", ha="center", color=MUTED)
        ax.text(cx, -1.0, f"leaves {z+1}–{z+14}: two complete\ngraphs on 7 points, 42 edges", ha="center", va="top", color=MUTED)
        ax.text(cx, -2.75, "no two triples disjoint", ha="center")
    ax.text(7.2, -3.6, "182 + 42 + 42 = 266 triples,  at most 4 + 1 + 1 = 6 of them disjoint", ha="center", fontsize=12, weight="bold")
    save(fig, "construction_266")

def comparison():
    rows = [("Frankl–Wang (2025),\nproduct bound", [252], None, "252"),
            ("Axante et al. (2026),\nTheorem 7.5", [217], [42], "259"),
            ("This construction", [len(block)], [len(s) for s in stars], str(len(F)))]
    fig, ax = plt.subplots(figsize=(8.6, 3.1))
    for y, (name, a, b, tot) in zip((2, 1, 0), rows):
        x = 0; assert sum(a)+sum(b or []) == int(tot)
        for w, c in [(v, BLUE) for v in a]+[(v, ORANGE) for v in b or []]:
            ax.barh(y, w, left=x, height=.5, color=c, edgecolor=BG, lw=2)
            ax.text(x+w/2, y, str(w), ha="center", va="center", color="white" if c == BLUE else INK, fontsize=10); x += w
        ax.text(x+4, y, tot, va="center", weight="bold", fontsize=12)
    ax.set_yticks((2, 1, 0), [r[0] for r in rows]); ax.set_xticks([]); ax.set_xlim(0, 290); ax.tick_params(length=0)
    for s in ("top", "right", "bottom"): ax.spines[s].set_visible(False)
    ax.spines["left"].set_color(MUTED)
    ax.set_title("Triples with no seven-petal sunflower", loc="left", fontsize=12, weight="bold", pad=26)
    ax.legend(handles=[Patch(color=BLUE, label="main component"), Patch(color=ORANGE, label="stars of 42")],
              loc="lower left", bbox_to_anchor=(-.01, .97), ncol=2, frameon=False)
    save(fig, "comparison_259_266")
construction(); comparison(); print("figures match the verified counts: 182 + 42 + 42 = 266")
