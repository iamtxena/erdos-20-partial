# 266 triples without a seven-petal sunflower

**Erdős problem:** [#20](https://www.erdosproblems.com/20)
**Submission type:** partial result (one explicit finite lower bound)
**Public name:** Txena

## Claim

A *k-sunflower* is a collection of $k$ distinct sets whose pairwise intersections are all the same set, the *core*. In #20, $f(n,k)$ is the least $m$ such that every family of at least $m$ distinct $n$-element sets contains a $k$-sunflower. Write $F(n,k)=f(n,k)-1$ for the largest family without one.

> **Theorem.** There are 266 distinct triples with no 7-sunflower. Hence $F(3,7)\ge266$, that is, $f(3,7)\ge267$.

The best earlier bound we found is $F(3,7)\ge259$, from [Axante, Budala, Chitic, Dumitru and Nacu, Theorem 7.5](https://arxiv.org/html/2609.06175v1#S7.SS2) (September 2026). The same theorem gives the upper bound 474.

**This does not solve #20**, which asks for an exponential upper bound as $n$ grows.

## Construction

Put $a\circ b=(a+b)/2$ modulo 7.

**Block.** On the points $a_0,a_1$ with $a\in\{0,\dots,6\}$, take

1. every triple of distinct points $\{a_0,b_0,c_0\}$ (35 triples);
2. $\{a_0,b_0,(a\circ b)_1\}$ for $a<b$ (21 triples);
3. $\{a_0,b_1,c_1\}$ for $b<c$ and $a\ne b\circ c$ (126 triples).

This gives 182 triples on 14 points.

**Stars.** Take two disjoint complete graphs on seven points each, 42 edges in all, and add one new point, the centre, to every edge. Use two such stars on new points.

The total is $182+42+42=266$ triples on $14+15+15=44$ points. They are listed in `witnesses/f3_k7.txt`, with $a_0,a_1$ written $a$ and $7+a$.

## Proof

A sunflower of distinct triples has a core of 0, 1 or 2 points.

**Core of two points.** Some pair would lie in 7 triples. In the block every pair lies in exactly 6:

- $a_0,b_0$: five triples of type 1 and one of type 2.
- $b_1,c_1$: six triples of type 3.
- $a_0,c_1$ with $a\ne c$: one triple of type 2, since $a\circ b=c$ has a unique solution $b$, and $b\ne a$. There are also five of type 3, since of the six choices of $b\ne c$ exactly one has $b\circ c=a$.
- $a_0,a_1$: none of type 2, because $a\circ b=a$ only for $b=a$. All six choices of $b\ne a$ give a triple of type 3.

In a star, a pair containing the centre lies in 6 triples and any other pair in at most one.

**Core of one point $x$.** The rest of the seven triples would be 7 disjoint pairs. For $x$ in the block these pairs lie in the other 13 points, so there are at most 6. For a star centre they are edges of two 7-point graphs, at most 3 from each. For any other star point they all contain the centre, so there is at most one.

**Empty core.** There would be 7 disjoint triples. The block has 14 points, so it contributes at most 4. Triples in one star share the centre, so each star contributes at most one. The total is at most 6. $\square$

**Where the gain comes from.** Axante et al. use 217 triples on 17 points, with at most 5 disjoint, and one star. A 14-point block has 35 fewer triples but at most 4 disjoint, which leaves room for a second star of 42.

## Verification

```sh
lake build                              # Lean 4.37.1, about 15 s
python3 checks/witness.py               # ends with VERIFIED
python3 checks/witness.py --self-test   # ends with SELF-TEST PASS
python3 checks/crosscheck.py            # ends with CROSSCHECK PASS
```

The Python programs use integers and the standard library only, and run in under a second.

- **Lean 4, no Mathlib.** The whole theorem is proved from the definition of a sunflower: `family_266` and `threshold_267` in `Solution.lean`, with statements in `Challenge.lean`. There is no `sorry`, no `native_decide` and no added axiom. The proof depends only on Lean's standard `propext`, `Classical.choice` and `Quot.sound`. `family7_eq_construction` proves that the listed triples are exactly those given by the formulas.
- **`checks/witness.py`** reads the 266 triples and decides each core size by exact search. The maxima are 6, 6 and 6. Its self-test plants a real 7-sunflower with each core size and requires rejection for the right reason.
- **`checks/crosscheck.py`** shares no code with it. It rebuilds the family from the formulas, compares it with the witness file and the Lean data, and searches every possible core for seven petals.

## Scope and limitations

- **One number is claimed: $F(3,7)\ge266$.** We do not claim that 266 is the maximum, any upper bound, or any change in growth rate.
- Lean and the two programs check that bound completely. They do not check novelty or the statements quoted from other papers.
- The status of #20 itself is separate. Its [page](https://www.erdosproblems.com/20) links a claimed proof of the full conjecture, and the [tracker](https://erdosproblemaday.com/problem/20) reports checking a Lean version. Nothing here uses it.
- **Novelty rests on a limited search** made on 26 December 2026. The full texts of [Abbott–Hanson (1974)](https://doi.org/10.1016/0012-365X(74)90103-4) and [Abbott–Exoo (1992)](https://doi.org/10.1007/BF01271703) were not available to us. Axante et al. cite both, and their Table 1 gives 252, from [Frankl and Wang](https://doi.org/10.37236/13277), as the best published lower bound before 259. We claim no priority beyond this search.
- The method is not new. Combining families on disjoint supports goes back to Abbott and Hanson. The contribution is the 14-point block and the resulting room for a second star.
- The same pattern works for other $k\equiv1\pmod3$. We make no claim about those cases here, since they are not covered by the Lean proof.

## AI tools used

Claude (requested model `claude-opus-5-6`, returned version unrecorded) found the construction and wrote the first proof and checks. OpenAI Codex (GPT-6) audited the proof and sources and strengthened the tests. In a separate review Claude Opus 5.6 repeated the literature check and wrote the Lean files, the programs in `checks/` and the figures. No human has checked the mathematics.
