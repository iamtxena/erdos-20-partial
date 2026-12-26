# Erdős #20: 266 triples without a seven-petal sunflower (partial result)

**Author:** Txena (Independent)

[Problem 20](https://www.erdosproblems.com/20) concerns $f(n,k)$, the least $m$ such that every family of $m$ distinct $n$-element sets contains $k$ sets with the same pairwise intersections (a $k$-sunflower).

**Result.** An explicit family of 266 triples has no 7-sunflower, so $f(3,7)\ge267$. The best earlier family we found has 259 triples ([Axante et al., Theorem 7.5](https://arxiv.org/html/2609.06175v1#S7.SS2)).

**This is not a solution of #20.** It is one finite lower bound. The proof is in [SUBMISSION_DRAFT.md](SUBMISSION_DRAFT.md).

![The 266 triples](figures/construction_266.png)

![Comparison with earlier bounds](figures/comparison_259_266.png)

## Reproduction

```sh
lake build                              # Lean 4.37.1, about 15 s
python3 checks/witness.py               # ends with VERIFIED
python3 checks/witness.py --self-test   # ends with SELF-TEST PASS
python3 checks/crosscheck.py            # ends with CROSSCHECK PASS
python3 figures/generate_figures.py     # needs matplotlib
```

## What Lean proves

| Theorem | Statement |
|---|---|
| `family_266` | Some 266 distinct triples contain no 7-sunflower |
| `threshold_267` | If every family of at least $m$ distinct triples contains a 7-sunflower, then $m\ge267$ |
| `family7_eq_construction` | The listed triples are exactly those given by the formulas |
| `triple_ext` | Triples with the same elements are equal, so the encoding of sets is faithful |
| `check_sound` | The checker is correct for every family and every number of petals |
| `family7_has_six`, `extra_triple_has_seven`, `checker_rejects_extra` | Controls: sunflowers do exist where expected, and a bad family is rejected |

`Challenge.lean` has the definitions and statements, `Witness.lean` the 266 triples, and `Solution.lean` the proofs. There is no Mathlib, `sorry`, `native_decide` or added axiom. The proofs depend at most on `propext`, `Classical.choice` and `Quot.sound`.

## Scope and limitations

- The only claim is $F(3,7)\ge266$. Lean proves all of it. No upper bound, exact value or growth rate is claimed.
- Lean does not check novelty, or the figures 252, 259 and 474 quoted from other papers.
- Novelty rests on a limited search on 26 December 2026. Two older papers, Abbott–Hanson (1974) and Abbott–Exoo (1992), could not be read in full. No priority is claimed beyond that search.
- The work is AI-generated and AI-checked. No human has checked the mathematics.
