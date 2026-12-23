module

public import Diamonds.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Diamonds on four given vertices, and the 5-vertex property
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace TournamentDiamonds
namespace Tournament

variable {V : Type*} (T : Tournament V)

theorem ne_of_arc {T : Tournament V} {v w : V} (h : T.arc v w) : v ≠ w := by
  rintro rfl; exact T.irrefl _ h

/-- A diamond has four vertices. -/
theorem IsDiamond.ncard {T : Tournament V} {S : Set V} (h : T.IsDiamond S) : S.ncard = 4 := by
  obtain ⟨v, a, b, c, rfl, ⟨h1, h2, h3⟩, h⟩ := h
  have n1 := ne_of_arc h1
  have n2 := ne_of_arc h2
  have n3 := ne_of_arc h3
  have : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    rcases h with ⟨p, q, r⟩ | ⟨p, q, r⟩
    · exact ⟨ne_of_arc p, ne_of_arc q, ne_of_arc r⟩
    · exact ⟨(ne_of_arc p).symm, (ne_of_arc q).symm, (ne_of_arc r).symm⟩
  rw [Set.ncard_eq_succ]
  refine ⟨v, {a, b, c}, by simp [this], rfl, ?_⟩
  rw [Set.ncard_eq_three]
  exact ⟨a, b, c, n1, n3.symm, n2, rfl⟩

/-- The test on four distinct vertices: `S` is a diamond iff the three signed terms of the Pfaffian
`s_xy s_zw - s_xz s_yw + s_xw s_yz` have the same sign. -/
def test (p q r s t u : Prop) : Prop := ((p ↔ u) ↔ (r ↔ s)) ∧ ¬ ((p ↔ u) ↔ (q ↔ t))

/-- `v` together with the 3-cycle on `a, b, c` (in some direction) is a diamond. -/
def Rooted (v a b c : V) : Prop :=
  ((T.arc a b ∧ T.arc b c ∧ T.arc c a) ∨ (T.arc a c ∧ T.arc c b ∧ T.arc b a)) ∧
    ((T.arc v a ∧ T.arc v b ∧ T.arc v c) ∨ (T.arc a v ∧ T.arc b v ∧ T.arc c v))

theorem Rooted.isDiamond {T : Tournament V} {v a b c : V} (h : T.Rooted v a b c) :
    T.IsDiamond {v, a, b, c} := by
  rcases h with ⟨h | h, h'⟩
  · exact ⟨v, a, b, c, rfl, h, h'⟩
  · exact ⟨v, a, c, b, by rw [Set.pair_comm b c], h, by tauto⟩

theorem isDiamond_iff {x y z w : V} (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z)
    (yw : y ≠ w) (zw : z ≠ w) :
    T.IsDiamond {x, y, z, w} ↔
      test (T.arc x y) (T.arc x z) (T.arc x w) (T.arc y z) (T.arc y w) (T.arc z w) := by
  have a1 := T.oneArc y x xy.symm
  have a2 := T.oneArc z x xz.symm
  have a3 := T.oneArc w x xw.symm
  have a4 := T.oneArc z y yz.symm
  have a5 := T.oneArc w y yw.symm
  have a6 := T.oneArc w z zw.symm
  have i1 := T.irrefl x
  have i2 := T.irrefl y
  have i3 := T.irrefl z
  have i4 := T.irrefl w
  unfold test
  constructor
  · rintro ⟨v, a, b, c, e, h⟩
    have hv : v ∈ ({x, y, z, w} : Set V) := by rw [e]; simp
    have ha : a ∈ ({x, y, z, w} : Set V) := by rw [e]; simp
    have hb : b ∈ ({x, y, z, w} : Set V) := by rw [e]; simp
    have hc : c ∈ ({x, y, z, w} : Set V) := by rw [e]; simp
    clear e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ha hb hc
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rw [ha, hb] at h <;>
      first
      | exact absurd h.1.1 (T.irrefl _)
      | (rcases hc with hc | hc | hc | hc <;> rw [hc] at h <;>
          first
          | exact absurd h.1.2.1 (T.irrefl _)
          | exact absurd h.1.2.2 (T.irrefl _)
          | (rcases hv with hv | hv | hv | hv <;> rw [hv] at h <;>
              (simp only [a1, a2, a3, a4, a5, a6, i1, i2, i3, i4, false_and, and_false, or_false]
                at h) <;> (clear * - h; tauto)))
  · intro h
    have : T.Rooted x y z w ∨ T.Rooted y x z w ∨ T.Rooted z x y w ∨ T.Rooted w x y z := by
      simp only [Rooted, a1, a2, a3, a4, a5, a6]
      clear * - h
      by_cases p : T.arc x y <;> by_cases q : T.arc x z <;> by_cases r : T.arc x w <;>
        by_cases s : T.arc y z <;> by_cases t : T.arc y w <;> by_cases u : T.arc z w <;>
        simp [p, q, r, s, t, u] at h ⊢
    rcases this with h | h | h | h
    · exact h.isDiamond
    · rw [Set.insert_comm]; exact h.isDiamond
    · rw [Set.insert_comm y z, Set.insert_comm x z]; exact h.isDiamond
    · rw [Set.pair_comm z w, Set.insert_comm y w, Set.insert_comm x w]; exact h.isDiamond

/-- The test for truth values. -/
def testB (p q r s t u : Bool) : Bool := ((p == u) == (r == s)) && !((p == u) == (q == t))

theorem test_iff (p q r s t u : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    [Decidable t] [Decidable u] :
    test p q r s t u ↔ testB (decide p) (decide q) (decide r) (decide s) (decide t) (decide u) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> by_cases t <;> by_cases u <;>
    simp [test, testB, *]

/-- The finite check behind the 5-vertex property: among the five 4-subsets of `{0, 1, 2, 3, 4}`,
0 or 2 pass the test, for all 1024 labelled tournaments. -/
theorem five_check : ∀ a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool,
    let k := (testB a12 a13 a14 a23 a24 a34).toNat + (testB a02 a03 a04 a23 a24 a34).toNat +
      (testB a01 a03 a04 a13 a14 a34).toNat + (testB a01 a02 a04 a12 a14 a24).toNat +
      (testB a01 a02 a03 a12 a13 a23).toNat
    k = 0 ∨ k = 2 := by decide +kernel

/-- Every 4-subset of a 5-set omits one vertex. -/
theorem sub_five {W e : Set V} (hW : W.ncard = 5) (he : e.ncard = 4) (h : e ⊆ W) :
    ∃ v ∈ W, e = W \ {v} := by
  have fW : W.Finite := Set.finite_of_ncard_pos (by omega)
  have h1 : (W \ e).ncard = 1 := by
    rw [Set.ncard_sdiff h (fW.subset h)]; omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
  have : v ∈ W \ e := by rw [hv]; rfl
  refine ⟨v, this.1, ?_⟩
  rw [← hv, Set.diff_diff_cancel_left h]

theorem omit_five {W : Set V} {p q r s t v a b c d : V} (hW : W = {p, q, r, s, t})
    (h : ∀ x, (x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = t) ↔ (x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d))
    (n : a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v) : W \ {v} = {a, b, c, d} := by
  obtain ⟨n1, n2, n3, n4⟩ := n
  ext x
  simp only [hW, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, h]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rcases h with rfl | rfl | rfl | rfl <;> assumption

/-- Five vertices of any tournament contain 0 or 2 diamonds. -/
theorem isFF4_diamonds : IsFF4 T.diamonds := by
  classical
  refine ⟨fun e he => IsDiamond.ncard he, fun W hW => ?_⟩
  have fW : W.Finite := Set.finite_of_ncard_pos (by omega)
  have : Fintype W := fW.fintype
  have cW : Fintype.card W = 5 := by rw [← Nat.card_eq_fintype_card]; exact hW
  let g : Fin 5 ≃ W := (Fintype.equivFinOfCardEq cW).symm
  have gi : ∀ {i j}, i ≠ j → (g i : V) ≠ g j := fun h e => h (g.injective (Subtype.ext e))
  have hs : {e | e ∈ T.diamonds ∧ e ⊆ W} =
      (fun i => W \ {(g i : V)}) '' {i | T.IsDiamond (W \ {(g i : V)})} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv, rfl⟩ := sub_five hW (IsDiamond.ncard h1) h2
      exact ⟨g.symm ⟨v, hv⟩, by show T.IsDiamond _; rw [Equiv.apply_symm_apply]; exact h1, by simp⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨h, Set.sdiff_subset⟩
  have inj : Function.Injective (fun i => W \ {(g i : V)}) := by
    intro i j h
    by_contra hij
    have : (g i : V) ∈ W \ {(g j : V)} := ⟨(g i).2, gi hij⟩
    simp only at h
    rw [← h] at this
    exact this.2 rfl
  rw [hs, Set.ncard_image_of_injective _ inj, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_filter]
  have hW' : W = {(g 0 : V), (g 1 : V), (g 2 : V), (g 3 : V), (g 4 : V)} := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := g.surjective ⟨v, hv⟩
      have : v = g i := by rw [hi]
      subst this
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl | rfl) <;> exact Subtype.property _
  have n01 := gi (show (0 : Fin 5) ≠ 1 by decide)
  have n02 := gi (show (0 : Fin 5) ≠ 2 by decide)
  have n03 := gi (show (0 : Fin 5) ≠ 3 by decide)
  have n04 := gi (show (0 : Fin 5) ≠ 4 by decide)
  have n12 := gi (show (1 : Fin 5) ≠ 2 by decide)
  have n13 := gi (show (1 : Fin 5) ≠ 3 by decide)
  have n14 := gi (show (1 : Fin 5) ≠ 4 by decide)
  have n23 := gi (show (2 : Fin 5) ≠ 3 by decide)
  have n24 := gi (show (2 : Fin 5) ≠ 4 by decide)
  have n34 := gi (show (3 : Fin 5) ≠ 4 by decide)
  have e0 : W \ {(g 0 : V)} = {(g 1 : V), (g 2 : V), (g 3 : V), (g 4 : V)} :=
    omit_five hW' (by intro x; tauto) ⟨n01.symm, n02.symm, n03.symm, n04.symm⟩
  have e1 : W \ {(g 1 : V)} = {(g 0 : V), (g 2 : V), (g 3 : V), (g 4 : V)} :=
    omit_five hW' (by intro x; tauto) ⟨n01, n12.symm, n13.symm, n14.symm⟩
  have e2 : W \ {(g 2 : V)} = {(g 0 : V), (g 1 : V), (g 3 : V), (g 4 : V)} :=
    omit_five hW' (by intro x; tauto) ⟨n02, n12, n23.symm, n24.symm⟩
  have e3 : W \ {(g 3 : V)} = {(g 0 : V), (g 1 : V), (g 2 : V), (g 4 : V)} :=
    omit_five hW' (by intro x; tauto) ⟨n03, n13, n23, n34.symm⟩
  have e4 : W \ {(g 4 : V)} = {(g 0 : V), (g 1 : V), (g 2 : V), (g 3 : V)} :=
    omit_five hW' (by intro x; tauto) ⟨n04, n14, n24, n34⟩
  have key := five_check (decide (T.arc (g 0) (g 1))) (decide (T.arc (g 0) (g 2)))
    (decide (T.arc (g 0) (g 3))) (decide (T.arc (g 0) (g 4))) (decide (T.arc (g 1) (g 2)))
    (decide (T.arc (g 1) (g 3))) (decide (T.arc (g 1) (g 4))) (decide (T.arc (g 2) (g 3)))
    (decide (T.arc (g 2) (g 4))) (decide (T.arc (g 3) (g 4)))
  have tn : ∀ b : Bool, b.toNat = if b = true then 1 else 0 := by decide
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4, T.isDiamond_iff n12 n13 n14 n23 n24 n34,
    T.isDiamond_iff n02 n03 n04 n23 n24 n34, T.isDiamond_iff n01 n03 n04 n13 n14 n34,
    T.isDiamond_iff n01 n02 n04 n12 n14 n24, T.isDiamond_iff n01 n02 n03 n12 n13 n23]
  simp only [test_iff]
  simpa only [tn] using key

end Tournament
end TournamentDiamonds
