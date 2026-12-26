import Challenge
import Witness

/-! Proofs. A Boolean checker `check` is proved sound for every family, every number of petals and
every certificate, then run once by the kernel on the 266 triples. -/

namespace Erdos20Partial

instance (x : Nat) (t : Triple) : Decidable (Mem x t) := by unfold Mem; infer_instance
instance (t : Triple) : Decidable (Valid t) := by unfold Valid; infer_instance

/-- Boolean membership. -/
def has (x : Nat) (t : Triple) : Bool := x == t.1 || (x == t.2.1 || x == t.2.2)

theorem has_iff {x : Nat} {t : Triple} : has x t = true ↔ Mem x t := by
  simp [has, Mem]

/-! ### Counting lemmas -/

theorem length_split {α : Type} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter fun a => !p a).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

/-- Distinct members of `L` number at most `L.length`. -/
theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (S L : List α), S.Nodup → (∀ a ∈ S, a ∈ L) → S.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | a :: S, L, hn, hs => by
    have ha : a ∈ L := hs a (by simp)
    have hn' := List.nodup_cons.1 hn
    have ih := length_le_of_subset S (L.erase a) hn'.2 (fun b hb => by
      have hne : b ≠ a := fun e => hn'.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).2 (hs b (by simp [hb])))
    have hl := List.length_erase_of_mem ha
    have hp := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- How many points of `V` lie in `t`. -/
def cnt (V : List Nat) (t : Triple) : Nat := (V.filter fun x => has x t).length

/-- No two different members of `S` share a point of `V`. -/
def Apart (V : List Nat) (S : List Triple) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ V, ¬ (Mem x A ∧ Mem x B)

/-- If the members of `S` are disjoint inside `V` and each has `w` points there, then `w|S| ≤ |V|`. -/
theorem apart_bound (w : Nat) : ∀ (S : List Triple) (V : List Nat), S.Nodup → Apart V S →
    (∀ A ∈ S, w ≤ cnt V A) → S.length * w ≤ V.length
  | [], _, _, _, _ => by simp
  | A :: S, V, hn, hd, hw => by
    have hn' := List.nodup_cons.1 hn
    have ih := apart_bound w S (V.filter fun x => !has x A) hn'.2
      (fun B hB C hC hne x hx => hd B (by simp [hB]) C (by simp [hC]) hne x (List.mem_filter.1 hx).1)
      (fun B hB => by
        have hne : A ≠ B := fun e => hn'.1 (e ▸ hB)
        have e : cnt (V.filter fun x => !has x A) B = cnt V B := by
          unfold cnt
          rw [List.filter_filter]
          congr 1
          apply List.filter_congr
          intro x hx
          have h := hd A (by simp) B (by simp [hB]) hne x hx
          rw [← has_iff, ← has_iff] at h
          cases h1 : has x A <;> cases h2 : has x B <;> simp_all
        rw [e]; exact hw B (by simp [hB]))
    have hA : w ≤ (V.filter fun x => has x A).length := hw A (by simp)
    have hs := length_split (fun x => has x A) V
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-! ### Certificates for matching bounds -/

/-- A part `(V, w)` covers the triples with at least `w` points in `V`. -/
abbrev Part := List Nat × Nat

def covers (P : List Part) (t : Triple) : Bool := P.any fun p => decide (p.2 ≤ cnt p.1 t)

/-- At most `|V| / w` disjoint triples are covered by `(V, w)`. -/
def bound (P : List Part) : Nat := (P.map fun p => p.1.length / p.2).sum

theorem parts_bound : ∀ (P : List Part) (S : List Triple), S.Nodup →
    (∀ p ∈ P, 0 < p.2 ∧ Apart p.1 S) → (∀ A ∈ S, covers P A = true) → S.length ≤ bound P
  | [], S, _, _, hc => by
    cases S with
    | nil => simp
    | cons A S => exact absurd (hc A (by simp)) (by simp [covers])
  | p :: P, S, hn, hp, hc => by
    have sub : ∀ (q : Triple → Bool) (V : List Nat), Apart V S → Apart V (S.filter q) :=
      fun q V h A hA B hB => h A (List.mem_filter.1 hA).1 B (List.mem_filter.1 hB).1
    have hp0 := hp p (by simp)
    have h1 := apart_bound p.2 (S.filter fun A => decide (p.2 ≤ cnt p.1 A)) p.1
      (hn.sublist List.filter_sublist) (sub _ _ hp0.2)
      (fun A hA => by simpa using (List.mem_filter.1 hA).2)
    have h2 := parts_bound P (S.filter fun A => !decide (p.2 ≤ cnt p.1 A))
      (hn.sublist List.filter_sublist)
      (fun q hq => ⟨(hp q (by simp [hq])).1, sub _ _ (hp q (by simp [hq])).2⟩)
      (fun A hA => by
        have hA' := List.mem_filter.1 hA
        have h := hc A hA'.1
        have hnot := hA'.2
        simp only [covers, List.any_cons, Bool.or_eq_true] at h ⊢
        cases h with
        | inl h => simp [h] at hnot
        | inr h => exact h)
    have hs := length_split (fun A => decide (p.2 ≤ cnt p.1 A)) S
    have h1' := (Nat.le_div_iff_mul_le hp0.1).2 h1
    simp only [bound, List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-! ### The checker and its soundness -/

/-- `glob` bounds disjoint members of `F`. `link x` bounds members through `x` disjoint elsewhere. -/
def check (k n : Nat) (F : List Triple) (glob : List Part) (link : Nat → List Part) : Bool :=
  F.all (fun t => decide (t.1 < n) && (decide (t.2.1 < n) && decide (t.2.2 < n))) &&
  (glob.all (fun p => decide (0 < p.2)) && (F.all (covers glob) && decide (bound glob < k))) &&
  (List.range n).all fun x =>
    let G := F.filter (has x)
    ((List.range n).all fun y => x == y || decide ((G.filter (has y)).length < k)) &&
    ((link x).all (fun p => decide (0 < p.2) && !p.1.contains x) &&
      (G.all (covers (link x)) && decide (bound (link x) < k)))

/-- In a list of at least two distinct elements every member has a different partner. -/
theorem exists_ne {S : List Triple} (hn : S.Nodup) (h2 : 2 ≤ S.length) {A : Triple} (_ : A ∈ S) :
    ∃ B ∈ S, A ≠ B := by
  match S, hn, h2 with
  | B :: C :: S, hn, _ =>
    by_cases h : A = B
    · refine ⟨C, by simp, fun e => ?_⟩
      have := (List.nodup_cons.1 hn).1
      exact this (by simp [← h, ← e])
    · exact ⟨B, by simp, h⟩

/-- **Soundness**: an accepted family has no `k`-sunflower, whatever the certificate. -/
theorem check_sound {k n : Nat} {F : List Triple} {glob : List Part} {link : Nat → List Part}
    (hk : 2 ≤ k) (h : check k n F glob link = true) : ¬ HasSunflower k F := by
  rintro ⟨S, hSF, hlen, hn, core, hcore⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hrange, hglob0, hglobc, hglobb⟩, hx⟩ := h
  have inAll : ∀ x, core x → ∀ A ∈ S, Mem x A := fun x hc A hA =>
    let ⟨B, hB, hne⟩ := exists_ne hn (hlen ▸ hk) hA
    ((hcore A hA B hB hne x).2 hc).1
  have lt_n : ∀ x, core x → x < n := fun x hc => by
    match S, hlen, inAll x hc, hSF with
    | [], hl, _, _ => simp at hl; omega
    | A :: _, _, hin, hsub =>
      have hr := hrange A (hsub A (by simp))
      rcases hin A (by simp) with e | e | e <;> omega
  by_cases hex : ∃ x, core x
  · obtain ⟨x, hc⟩ := hex
    obtain ⟨hpair, hl0, hlc, hlb⟩ := hx x (lt_n x hc)
    have hSG : ∀ A ∈ S, A ∈ F.filter (has x) := fun A hA =>
      List.mem_filter.2 ⟨hSF A hA, has_iff.2 (inAll x hc A hA)⟩
    by_cases hey : ∃ y, core y ∧ x ≠ y
    · obtain ⟨y, hcy, hxy⟩ := hey
      have hlt := (hpair y (lt_n y hcy)).resolve_left hxy
      have hle := length_le_of_subset S _ hn (fun A hA =>
        List.mem_filter.2 ⟨hSG A hA, has_iff.2 (inAll y hcy A hA)⟩)
      exact absurd hlt (Nat.not_lt.2 (hlen ▸ hle))
    · have hle := parts_bound (link x) S hn
        (fun p hp => ⟨(hl0 p hp).1, fun A hA B hB hne y hy hm => by
          have hcy := (hcore A hA B hB hne y).1 hm
          have hxy : x ≠ y := fun e => by
            have := (hl0 p hp).2
            simp [e, hy] at this
          exact hey ⟨y, hcy, hxy⟩⟩)
        (fun A hA => hlc A (hSG A hA))
      omega
  · have hle := parts_bound glob S hn
      (fun p hp => ⟨hglob0 p hp, fun A hA B hB hne y _ hm =>
        hex ⟨y, (hcore A hA B hB hne y).1 hm⟩⟩)
      (fun A hA => hglobc A (hSF A hA))
    omega

/-! ### The 266 triples -/

/-- Block on 14 points (at most ⌊14/3⌋ = 4 disjoint triples) and two stars (one each). -/
def glob7 : List Part := [(List.range 14, 3), ([14], 1), ([29], 1)]

/-- Block point: 13 other points. Centre: two sets of 7 leaves. Leaf: every pair uses the centre. -/
def link7 (x : Nat) : List Part :=
  if x < 14 then [((List.range 14).filter (· != x), 2)]
  else
    let z := if x < 29 then 14 else 29
    if x = z then [((List.range 7).map (z + 1 + ·), 2), ((List.range 7).map (z + 8 + ·), 2)]
    else [([z], 1)]

theorem family7_checked : check 7 44 family7 glob7 link7 = true := by decide +kernel

theorem family7_length : family7.length = 266 := by decide +kernel

/-- Lexicographic order on triples. -/
def lexLt (s t : Triple) : Bool :=
  decide (s.1 < t.1) || (s.1 == t.1 && (decide (s.2.1 < t.2.1) || (s.2.1 == t.2.1 && decide (s.2.2 < t.2.2))))

def increasing : List Triple → Bool
  | [] => true
  | a :: l => l.all (lexLt a) && increasing l

theorem nodup_of_increasing : ∀ l : List Triple, increasing l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [increasing, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_increasing l h.2⟩
    have := h.1 a ha
    simp [lexLt] at this

theorem family7_isFamily : IsFamily family7 :=
  ⟨nodup_of_increasing _ (by decide +kernel), by decide +kernel⟩

theorem family7_no_sunflower : ¬ HasSunflower 7 family7 :=
  check_sound (by decide) family7_checked

/-- **F(3,7) ≥ 266.** -/
theorem family_266 : Statement_family :=
  ⟨family7, family7_isFamily, family7_length, family7_no_sunflower⟩

/-- **f(3,7) ≥ 267.** -/
theorem threshold_267 : Statement_threshold := by
  intro m h
  have hm : ¬ m ≤ 266 := fun hle =>
    family7_no_sunflower (h family7 family7_isFamily (by rw [family7_length]; exact hle))
  omega

theorem triple_ext : Statement_ext := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨h1, h2⟩ ⟨h3, h4⟩ h
  simp only [Mem] at h h1 h2 h3 h4
  have ha := (h a).1 (by simp)
  have hb := (h b).1 (by simp)
  have hc := (h c).1 (by simp)
  have hd := (h d).2 (by simp)
  have he := (h e).2 (by simp)
  have hf := (h f).2 (by simp)
  have : a = d ∧ b = e ∧ c = f := by omega
  simp [this]

/-! ### The data agree with the construction, and controls -/

theorem family7_eq_construction : ∀ t, t ∈ family7 ↔ t ∈ construction := by
  have h : (family7.all fun t => construction.any (· == t)) = true ∧
      (construction.all fun t => family7.any (· == t)) = true := by decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  intro t
  exact ⟨fun ht => let ⟨_, hs, e⟩ := h.1 t ht; e ▸ hs, fun ht => let ⟨_, hs, e⟩ := h.2 t ht; e ▸ hs⟩

theorem component_sizes :
    block.length = 182 ∧ (star 14).length = 42 ∧ (star 29).length = 42 ∧
      construction.length = 266 := by decide +kernel

/-- Control: `HasSunflower` is satisfiable. The same family does contain a 6-sunflower. -/
theorem family7_has_six : HasSunflower 6 family7 :=
  ⟨[(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 1, 11)], by decide +kernel,
    rfl, by decide, fun x => x = 0 ∨ x = 1, by
      intro A hA B hB hne x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [Mem] <;> omega⟩

/-- Control: adding one triple on fresh points creates a 7-sunflower, and the checker rejects it. -/
theorem extra_triple_has_seven : HasSunflower 7 (family7 ++ [(44, 45, 46)]) :=
  ⟨[(1, 2, 12), (3, 4, 7), (5, 8, 10), (6, 9, 11), (14, 15, 16), (29, 30, 31), (44, 45, 46)],
    by decide +kernel, rfl, by decide, fun _ => False, by
      intro A hA B hB hne x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [Mem] <;> omega⟩

theorem checker_rejects_extra :
    check 7 47 (family7 ++ [(44, 45, 46)]) (glob7 ++ [([44], 1)])
      (fun x => if x < 44 then link7 x else [([44, 45, 46].filter (· != x), 2)]) = false := by
  decide +kernel

end Erdos20Partial

#print axioms Erdos20Partial.family_266
#print axioms Erdos20Partial.threshold_267
#print axioms Erdos20Partial.triple_ext
#print axioms Erdos20Partial.check_sound
#print axioms Erdos20Partial.family7_eq_construction
#print axioms Erdos20Partial.component_sizes
#print axioms Erdos20Partial.family7_has_six
#print axioms Erdos20Partial.extra_triple_has_seven
#print axioms Erdos20Partial.checker_rejects_extra
