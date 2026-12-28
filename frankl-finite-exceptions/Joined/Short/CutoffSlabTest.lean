module

public import Joined.ChainGeometry
public import Joined.Short.CutoffSlabs

@[expose] public section

/-! (28.1) for the cutoff, and the resulting `SlabTest`. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- Difference between the coefficients and their rounding, centred on the parts. -/
noncomputable def centredError {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (u v : ℝ) (x : Fin n) : ℝ :=
  c x - roundedCoeff m c x + if x.val < m then u else v

theorem sum_sq_shift {α : Type*} (A : Finset α) (e : α → ℝ) {u : ℝ}
    (hu : ∑ x ∈ A, (e x + u) = 0) : ∑ x ∈ A, (e x + u)^2 ≤ ∑ x ∈ A, (e x)^2 := by
  have h₁ : ∑ x ∈ A, (e x)^2 = ∑ x ∈ A, (e x + u)^2 - 2 * u * ∑ x ∈ A, (e x + u) +
      A.card * u^2 := by
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h₁, hu]
  have : 0 ≤ (A.card : ℝ) * u^2 := by positivity
  linarith

variable {a : Parameters} {b : Split a}

theorem centredError_facts (hm : b.m ≤ a.n) (hm₀ : 0 < b.m) (hN₀ : 0 < b.N) {c : Fin a.n → ℝ}
    (hc : CenteredOnParts b c) :
    let e' := centredError b.m c (((insideSlab b.m c).card : ℝ) / b.m)
      (-(((outsideSlab b.m c).card : ℝ) / b.N))
    CenteredOnParts b e' ∧ ∑ x, (e' x)^2 ≤ ∑ x, (c x - roundedCoeff b.m c x)^2 := by
  classical
  intro e'
  let P := initialSegment a.n b.m
  have cP : P.card = b.m := card_initialSegment hm
  have cQ : Pᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, cP]; rfl
  have hmR : (0 : ℝ) < b.m := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < b.N := by exact_mod_cast hN₀
  have memP (x : Fin a.n) : x ∈ P ↔ x.val < b.m := by simp [P, initialSegment]
  have hsub₁ : P ∩ insideSlab b.m c = insideSlab b.m c :=
    inter_eq_right.mpr fun x hx => (memP x).mpr (mem_filter.mp hx).2.1
  have hsub₂ : P ∩ outsideSlab b.m c = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x h₁ h₂ => ?_)
    exact (mem_filter.mp h₂).2.1 ((memP x).mp h₁)
  have hsub₃ : Pᶜ ∩ insideSlab b.m c = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x h₁ h₂ => ?_)
    exact mem_compl.mp h₁ ((memP x).mpr (mem_filter.mp h₂).2.1)
  have hsub₄ : Pᶜ ∩ outsideSlab b.m c = outsideSlab b.m c :=
    inter_eq_right.mpr fun x hx => mem_compl.mpr fun h => (mem_filter.mp hx).2.1 ((memP x).mp h)
  have rin : ∑ x ∈ P, roundedCoeff b.m c x = (insideSlab b.m c).card := by
    have := score_rounded b.m c P
    rw [hsub₁, hsub₂, card_empty, Nat.cast_zero, sub_zero] at this
    exact this
  have rout : ∑ x ∈ Pᶜ, roundedCoeff b.m c x = -((outsideSlab b.m c).card : ℝ) := by
    have := score_rounded b.m c Pᶜ
    rw [hsub₃, hsub₄, card_empty, Nat.cast_zero, zero_sub] at this
    exact this
  have ein (x) (hx : x ∈ P) : e' x = c x - roundedCoeff b.m c x +
      ((insideSlab b.m c).card : ℝ) / b.m := by
    simp only [e', centredError, if_pos ((memP x).mp hx)]
  have eout (x) (hx : x ∈ Pᶜ) : e' x = c x - roundedCoeff b.m c x +
      -(((outsideSlab b.m c).card : ℝ) / b.N) := by
    simp only [e', centredError, if_neg fun h => mem_compl.mp hx ((memP x).mpr h)]
  have zin : ∑ x ∈ P, (c x - roundedCoeff b.m c x + ((insideSlab b.m c).card : ℝ) / b.m) = 0 := by
    rw [sum_add_distrib, sum_sub_distrib, hc.1, rin, sum_const, cP, nsmul_eq_mul]
    field_simp; ring
  have zout : ∑ x ∈ Pᶜ, (c x - roundedCoeff b.m c x +
      -(((outsideSlab b.m c).card : ℝ) / b.N)) = 0 := by
    rw [sum_add_distrib, sum_sub_distrib, hc.2, rout, sum_const, cQ, nsmul_eq_mul]
    field_simp; ring
  refine ⟨⟨(sum_congr rfl ein).trans zin, (sum_congr rfl eout).trans zout⟩, ?_⟩
  rw [← sum_add_sum_compl P, ← sum_add_sum_compl P (fun x => (c x - roundedCoeff b.m c x)^2)]
  refine add_le_add ?_ ?_
  · rw [sum_congr rfl fun x hx => by rw [ein x hx]]
    exact sum_sq_shift P _ zin
  · rw [sum_congr rfl fun x hx => by rw [eout x hx]]
    exact sum_sq_shift Pᶜ _ zout

/-- The score of a function constant on the two parts. -/
theorem score_step (hm : b.m ≤ a.n) (u v : ℝ) (o : ChainOrders b) {j : ℤ} (hj : Feasible b j) :
    score (fun x : Fin a.n => if x.val < b.m then u else v) ((chainOfOrders o).row j) =
      u * (b.K + j) + v * (b.g - j) := by
  have h := chain_score hm o (fun x : Fin a.n => if x.val < b.m then u else v) j
  rw [h]
  obtain ⟨p₁, p₂, p₃, p₄⟩ := hj
  have c₁ : (orderedPrefix o.1 ((b.K : ℤ) + j).toNat).card = ((b.K : ℤ) + j).toNat :=
    prefix_permutation_card _ (by omega)
  have c₂ : (orderedPrefix o.2 ((b.g : ℤ) - j).toNat).card = ((b.g : ℤ) - j).toNat :=
    prefix_permutation_card _ (by omega)
  have q₁ : (((b.K : ℤ) + j).toNat : ℝ) = b.K + j := by
    exact_mod_cast Int.toNat_of_nonneg p₁
  have q₂ : (((b.g : ℤ) - j).toNat : ℝ) = b.g - j := by
    exact_mod_cast Int.toNat_of_nonneg p₃
  have s₁ : ∀ x ∈ orderedPrefix o.1 ((b.K : ℤ) + j).toNat,
      (if (insideLabel hm x).val < b.m then u else v) = u := fun x _ => if_pos x.isLt
  have s₂ : ∀ y ∈ orderedPrefix o.2 ((b.g : ℤ) - j).toNat,
      (if (outsideLabel hm y).val < b.m then u else v) = v :=
    fun y _ => if_neg (not_lt.mpr (Nat.le_add_right _ _))
  rw [sum_congr rfl s₁, sum_congr rfl s₂, sum_const, sum_const, c₁, c₂, nsmul_eq_mul,
    nsmul_eq_mul, q₁, q₂]
  ring

/-- The score of a chain row and its slab score. -/
theorem score_eq_slabScore (hm : b.m ≤ a.n) {c : Fin a.n → ℝ} (u v : ℝ) (o : ChainOrders b)
    {j : ℤ} (hj : Feasible b j) (r : ℕ) :
    score c ((chainOfOrders o).row j) =
      slabScore (insideSlab b.m c) (outsideSlab b.m c) r ((chainOfOrders o).row j) +
      score (centredError b.m c u v) ((chainOfOrders o).row j) +
      (((insideSlab b.m c).card : ℝ) - (outsideSlab b.m c).card) / r -
        u * (b.K + j) - v * (b.g - j) := by
  classical
  set X := (chainOfOrders o).row j with hX
  have h₁ : score (centredError b.m c u v) X = score c X - score (roundedCoeff b.m c) X +
      ∑ x ∈ X, if x.val < b.m then u else v := by
    unfold score centredError
    rw [sum_add_distrib, sum_sub_distrib]
  have h₂ : (∑ x ∈ X, if x.val < b.m then u else v) = u * (b.K + j) + v * (b.g - j) := by
    exact score_step hm u v o hj
  rw [h₁, h₂, score_rounded]
  unfold slabScore
  ring

end WindowShort
