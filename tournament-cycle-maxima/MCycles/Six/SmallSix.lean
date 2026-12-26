module

public import MCycles.Six.Bound6
public import MCycles.Six.HamSix
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Six-cycles in tournaments of orders 7 and 9

Order 9: `∑ (N - 21/2 A)² ≥ 0` and `(∑ (s² - 2 t))² = 9 σ²` with the identity for `384 c₆` give
`384 c₆ ≤ 129762 - 312 σ`, so `c₆ ≤ 337`. No enumeration is used.

Order 7: every 6-cycle misses exactly one vertex, and a tournament on 6 vertices has at most five
Hamiltonian cycles (`ham_check`).

Taken over from the five-cycle package of this project, `FiveCycles/SmallSix.lean`.
-/

namespace SixGap
open Finset Matrix

/-! ### Order 9 -/

theorem six_cycles_nine_raw {V : Type*} [Fintype V] (T : Tournament V) (h9 : Fintype.card V = 9) :
    T.cycleCount 6 ≤ 337 := by
  classical
  have h := sgn_isSkew T
  have i := six_cycles T
  have a := h.norm_shift (21 / 2)
  have b := h.square_ge
  have c := h.tau_le
  have d := IsSkew.sg_nonneg (A := sgn T)
  have o : ord V = 9 := by rw [ord, h9]; norm_num
  rw [o] at i a b c
  have : (T.cycleCount 6 : ℚ) < 338 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-- **Order 9.** -/
theorem six_cycles_nine {V : Type*} [Fintype V] (T : Tournament V) (h9 : Fintype.card V = 9) :
    384 * T.cycleCount 6 ≤ 129600 := by
  have := six_cycles_nine_raw T h9; omega

/-! ### Order 7 -/

theorem mem_orders6 : ∀ a b c d e : Fin 6, [0, a, b, c, d, e].Nodup →
    [a.val, b.val, c.val, d.val, e.val] ∈ orders6 := by decide +kernel

instance {V : Type*} [Finite V] (T : Tournament V) (k : ℕ) : Finite (ClosedSeq T k) :=
  Subtype.finite

/-- Closed sequences of length 6 that start at `0`, for a tournament on `Fin 6`. -/
theorem card_start (T : Tournament (Fin 6)) : Nat.card {x : ClosedSeq T 5 // x.1 0 = 0} ≤ 5 := by
  classical
  set f : ℕ → Bool := fun k => decide (∃ i j : Fin 6, T.arc i j ∧ k = acode i j) with hf
  have acinj : ∀ i j a b : Fin 6, acode i j = acode a b → i = a ∧ j = b := by
    intro i j a b h; unfold acode at h; omega
  have hfa : ∀ i j : Fin 6, f (acode i j) = true ↔ T.arc i j := by
    intro i j
    simp only [hf, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, h, e⟩
      obtain ⟨rfl, rfl⟩ := acinj _ _ _ _ e; exact h
    · intro h; exact ⟨i, j, h, rfl⟩
  have pr : ∀ p ∈ pairs6, f (acode p.1 p.2) = false ∨ f (acode p.2 p.1) = false := by
    have : ∀ p ∈ pairs6, ∃ i j : Fin 6, i ≠ j ∧ p = (i.val, j.val) := by decide
    intro p hp
    obtain ⟨i, j, ne, rfl⟩ := this p hp
    by_contra hc
    simp only [not_or, Bool.not_eq_false, hfa] at hc
    exact (T.oneArc i j ne).mp hc.1 hc.2
  have main := atMostFive_sound f pairs6 _ pr ham_check
  set L := (orders6.map arcsOf).filter fun c => c.all f with hL
  let g : {x : ClosedSeq T 5 // x.1 0 = 0} → List ℕ := fun x =>
    arcsOf [x.1.1 1, x.1.1 2, x.1.1 3, x.1.1 4, x.1.1 5]
  have gL : ∀ x, g x ∈ L := by
    rintro ⟨⟨x, inj, arc⟩, x0⟩
    rw [hL, List.mem_filter]
    constructor
    · refine List.mem_map_of_mem ?_
      have x0 : x 0 = 0 := x0
      refine mem_orders6 (x 1) (x 2) (x 3) (x 4) (x 5) ?_
      have nd := List.nodup_ofFn.mpr inj
      rw [← x0]
      simpa [List.ofFn_succ] using nd
    · have a0 := (hfa _ _).mpr (arc 0); have a1 := (hfa _ _).mpr (arc 1)
      have a2 := (hfa _ _).mpr (arc 2); have a3 := (hfa _ _).mpr (arc 3)
      have a4 := (hfa _ _).mpr (arc 4); have a5 := (hfa _ _).mpr (arc 5)
      have x0 : x 0 = 0 := x0
      rw [x0] at a0
      rw [show (5 : Fin 6) + 1 = 0 by decide, x0] at a5
      simp only [g, arcsOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨a0, a1, a2, a3, a4, a5⟩
  have ginj : Function.Injective g := by
    rintro ⟨⟨x, inj, arc⟩, x0⟩ ⟨⟨y, inj', arc'⟩, y0⟩ e
    have x0 : x 0 = 0 := x0
    have y0 : y 0 = 0 := y0
    simp only [g, arcsOf, List.cons.injEq, and_true] at e
    obtain ⟨-, e1, e2, e3, e4, -⟩ := e
    have e1 := acinj _ _ _ _ e1; have e2 := acinj _ _ _ _ e2
    have e3 := acinj _ _ _ _ e3; have e4 := acinj _ _ _ _ e4
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    show x i = y i
    fin_cases i
    · exact x0.trans y0.symm
    · exact e1.1
    · exact e2.1
    · exact e3.1
    · exact e4.1
    · exact e4.2
  have : Nat.card {x : ClosedSeq T 5 // x.1 0 = 0} ≤ Nat.card {l // l ∈ L.toFinset} :=
    Nat.card_le_card_of_injective (fun x => ⟨g x, List.mem_toFinset.mpr (gL x)⟩)
      fun x y e => ginj (congrArg Subtype.val e)
  rw [Nat.card_eq_fintype_card (α := {l // l ∈ L.toFinset}), Fintype.card_coe] at this
  exact this.trans ((List.toFinset_card_le L).trans main)

/-- A tournament on 6 vertices has at most five Hamiltonian cycles. -/
theorem ham_six (T : Tournament (Fin 6)) : T.cycleCount 6 ≤ 5 := by
  refine le_trans ?_ (card_start T)
  have moves : ∀ σ : cycleSet T 6, (σ : Equiv.Perm (Fin 6)) 0 ≠ 0 := by
    rintro ⟨σ, hσ⟩ h0
    have : {v | σ v ≠ v} ⊆ ({0}ᶜ : Set (Fin 6)) := by
      intro v hv e; rw [Set.mem_singleton_iff] at e; subst e; exact hv h0
    have := Set.ncard_le_ncard this
    rw [hσ.2.1, Set.ncard_compl] at this
    simp at this
  refine Nat.card_le_card_of_injective
    (α := cycleSet T 6) (fun σ => ⟨trace T 5 ⟨σ, ⟨0, moves σ⟩⟩, rfl⟩) fun σ τ e => ?_
  have := (trace_bijective T 5 (by norm_num)).1 (congrArg Subtype.val e)
  exact congrArg Sigma.fst this

/-- The same tournament on another vertex set. -/
def relabelSix {V W : Type*} (T : Tournament V) (f : W ≃ V) : Tournament W where
  arc v w := T.arc (f v) (f w)
  irrefl _ := T.irrefl _
  oneArc _ _ h := T.oneArc _ _ fun e => h (f.injective e)

theorem six_cycles_seven_raw {V : Type*} [Fintype V] (T : Tournament V)
    (h7 : Fintype.card V = 7) : T.cycleCount 6 ≤ 35 := by
  classical
  have cv : ∀ v : V, Nonempty (Fin 6 ≃ {w // w ≠ v}) := by
    intro v
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    simp [h7]
  let f : ∀ v : V, Fin 6 ≃ {w // w ≠ v} := fun v => (cv v).some
  let U : V → Tournament (Fin 6) := fun v => relabelSix (T.induce {w | w ≠ v}) (f v)
  have miss : ∀ x : ClosedSeq T 5, ∃ v, ∀ i, x.1 i ≠ v := by
    intro x
    by_contra hc
    push Not at hc
    have := Fintype.card_le_of_surjective x.1 hc
    simp [h7] at this
  have bound : Nat.card (ClosedSeq T 5) ≤ Nat.card (Σ v, ClosedSeq (U v) 5) := by
    refine Nat.card_le_card_of_injective (fun x => ⟨(miss x).choose, fun i =>
      (f _).symm ⟨x.1 i, (miss x).choose_spec i⟩, ?_, ?_⟩) ?_
    · intro i j e
      have := (f _).symm.injective e
      exact x.2.1 (congrArg Subtype.val this)
    · intro i
      show T.arc (f _ ((f _).symm _)).1 (f _ ((f _).symm _)).1
      simp only [Equiv.apply_symm_apply]
      exact x.2.2 i
    · intro x y e
      let back : (Σ v, ClosedSeq (U v) 5) → Fin 6 → V := fun p i => (f p.1 (p.2.1 i)).1
      have := congrArg back e
      simp only [back, Equiv.apply_symm_apply] at this
      exact Subtype.ext this
  rw [Nat.card_sigma, ← cycleCount_mul T 5 (by norm_num)] at bound
  have each : ∀ v, Nat.card (ClosedSeq (U v) 5) ≤ 30 := by
    intro v
    rw [← cycleCount_mul (U v) 5 (by norm_num)]
    exact Nat.mul_le_mul_left 6 (ham_six (U v))
  have := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => each v
  rw [sum_const, card_univ, h7] at this
  norm_num at bound this
  omega

/-- **Order 7.** -/
theorem six_cycles_seven {V : Type*} [Fintype V] (T : Tournament V) (h7 : Fintype.card V = 7) :
    384 * T.cycleCount 6 ≤ 13440 := by
  have := six_cycles_seven_raw T h7; omega

end SixGap
