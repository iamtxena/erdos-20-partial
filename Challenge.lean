/-
Erdős Problem #20 — partial result for triples and seven petals: f(3,7) ≥ 267.
Standalone Lean 4 (zero Mathlib): definitions and statements. Proofs are in Solution.lean.

A 3-element set of naturals is written as its increasing triple (a, b, c), a < b < c, so equal
sets are equal triples (`Statement_ext`). Finite families on any ground set can be relabelled by naturals.
-/

namespace Erdos20Partial

abbrev Triple := Nat × Nat × Nat

/-- The triple is strictly increasing, so it represents a set with exactly three elements. -/
def Valid (t : Triple) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- `x` is an element of the set represented by `t`. -/
def Mem (x : Nat) (t : Triple) : Prop := x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

/-- A finite family of distinct 3-element sets. -/
def IsFamily (F : List Triple) : Prop := F.Nodup ∧ ∀ t ∈ F, Valid t

/-- `S` consists of `k` distinct sets, and any two different members have the same intersection `core`. -/
def IsSunflower (k : Nat) (S : List Triple) : Prop :=
  S.length = k ∧ S.Nodup ∧
    ∃ core : Nat → Prop, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x, (Mem x A ∧ Mem x B) ↔ core x

/-- Some `k` members of `F` form a sunflower. -/
def HasSunflower (k : Nat) (F : List Triple) : Prop :=
  ∃ S : List Triple, (∀ t ∈ S, t ∈ F) ∧ IsSunflower k S

/-- Every family of at least `m` distinct triples contains a `k`-sunflower.
    The number f(3,k) of Problem #20 is the least such `m`. -/
def Forces (k m : Nat) : Prop :=
  ∀ F : List Triple, IsFamily F → m ≤ F.length → HasSunflower k F

/-- F(3,7) ≥ 266: some 266 distinct triples contain no 7-sunflower. -/
def Statement_family : Prop :=
  ∃ F : List Triple, IsFamily F ∧ F.length = 266 ∧ ¬ HasSunflower 7 F

/-- f(3,7) ≥ 267: no threshold m ≤ 266 forces a 7-sunflower. -/
def Statement_threshold : Prop := ∀ m : Nat, Forces 7 m → 267 ≤ m

/-- The encoding is faithful: valid triples with the same elements are equal. -/
def Statement_ext : Prop :=
  ∀ s t : Triple, Valid s → Valid t → (∀ x, Mem x s ↔ Mem x t) → s = t

/-! ### The construction in formulas

Points: `a` and `7 + a` (0 ≤ a < 7) are the two copies of the label `a`. Each star has a centre `z`
and fourteen leaves. -/

/-- Midpoint modulo 7: `2 * mid a b ≡ a + b`. -/
def mid (a b : Nat) : Nat := (a + b) * 4 % 7

/-- The 182 triples on the points 0..13. -/
def block : List Triple :=
  let R := List.range 7
  let up := fun b => R.filter fun c => decide (b < c)
  (R.flatMap fun a => (up a).flatMap fun b => (up b).map fun c => (a, b, c)) ++
  (R.flatMap fun a => (up a).map fun b => (a, b, 7 + mid a b)) ++
  (R.flatMap fun a => R.flatMap fun b =>
    ((up b).filter fun c => a != mid b c).map fun c => (a, 7 + b, 7 + c))

/-- The 42 triples `{z} ∪ e`, for the edges `e` of two disjoint complete graphs on seven leaves. -/
def star (z : Nat) : List Triple :=
  let R := List.range 7
  [z + 1, z + 8].flatMap fun s => R.flatMap fun a =>
    (R.filter fun b => decide (a < b)).map fun b => (z, s + a, s + b)

def construction : List Triple := block ++ star 14 ++ star 29

end Erdos20Partial
