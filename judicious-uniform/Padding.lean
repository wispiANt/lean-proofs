module

public import TraceRun

@[expose] public section

/-! Dummy vertices can be added algebraically after taking the
conditional rectangle bound. No extended probability space is needed. -/
open Finset MeasureTheory
noncomputable section
namespace TwoColours
variable {V D : Type} [DecidableEq V] [DecidableEq D]

def boxCost (r : ℕ) (U : Finset V) (p H : Finset V → ℝ)
    (u : Finset V → V → ℝ) (m : Finset V → ℝ) :=
  ∑ J ∈ U.powerset, (H J^J.card * ∏ i ∈ U \ J, u J i) *
    (factor r U.card J.card (p J) (H J) * (1+m J))

def padded (H : Finset V → ℝ) (u : Finset V → V → ℝ) (J : Finset (V ⊕ D)) :
    V ⊕ D → ℝ := Sum.elim (u J.toLeft) (fun _ => 1-H J.toLeft)

omit [DecidableEq V] [DecidableEq D] in
lemma disjSum_subsets (U : Finset V) (B : Finset D) (g : Finset (V ⊕ D) → ℝ) :
    ∑ J ∈ (U.disjSum B).powerset, g J =
      ∑ J ∈ U.powerset, ∑ K ∈ B.powerset, g (J.disjSum K) := by
  rw [← sum_product']
  refine sum_bij' (fun J _ => (J.toLeft,J.toRight)) (fun P _ => P.1.disjSum P.2)
    ?_ ?_ ?_ ?_ ?_
  · intro J h; simpa [subset_disjSum] using h
  · intro P h; simpa [subset_disjSum] using h
  · intro J _; exact toLeft_disjSum_toRight
  · intro P _; simp
  · intro J _; simp [toLeft_disjSum_toRight]

theorem padding {r : ℕ} (U : Finset V) (B : Finset D) (hk : U.card+B.card ≤ r)
    (p H : Finset V → ℝ) (u : Finset V → V → ℝ) (m : Finset V → ℝ)
    (hh : ∀ J ⊆ U, 0 < H J) :
    boxCost r U p H u m = boxCost r (U.disjSum B)
      (fun J => p J.toLeft) (fun J => H J.toLeft) (padded H u) (fun J => m J.toLeft) := by
  rw [boxCost,boxCost,disjSum_subsets]
  refine sum_congr rfl fun J hJ => ?_
  have he := hh J (mem_powerset.mp hJ)
  let g := (H J ^ J.card * ∏ i ∈ U \ J, u J i) *
    (factor r (U.card+B.card) J.card (p J) (H J) * (1+m J))
  calc
    _ = g * (1-p J)^B.card := by
      unfold g factor
      rw [show r-U.card = r-(U.card+B.card)+B.card by omega,pow_add]
      ring
    _ = g * ∑ K ∈ B.powerset, (∏ _i ∈ K, H J*(1-p J/H J)) * ∏ _i ∈ B \ K, (1-H J) := by
      rw [← prod_add,prod_const]
      have h : H J*(1-p J/H J)+(1-H J) = 1-p J := by field_simp; ring
      rw [h]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun K _ => ?_
      have hd : U.disjSum B \ J.disjSum K = (U \ J).disjSum (B \ K) := by
        ext i; cases i <;> simp
      rw [hd,prod_disjSum,prod_const,prod_const]
      simp only [padded,Sum.elim_inl,Sum.elim_inr,toLeft_disjSum,card_disjSum,prod_const]
      unfold g factor
      rw [mul_pow,pow_add,pow_add]
      ring

open Greedy
variable [Fintype V] {r : ℕ} {C : Clock r} {R : ℝ → ℝ}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

theorem conditional_box (hw : ∀ S ∈ T, 0 ≤ w S) (ht : ∀ S ∈ T, S.card < r)
    (hπ : C.Roots T w π) (hR : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p)
    {U : Finset V} (L : List V) (cover : ∀ i ∈ U, i ∈ L) (σ : V → ℝ) :
    let Q := forced π U L σ
    let p := fun J => π (Q J)
    let H := fun J => C.h (p J)
    let m := fun J => R (p J) * overlap r T w (Q J) (p J) (H J) (C.τ (p J)) U
    let u := fun J i => 1-C.h (threshold π σ i J (outsideOrder U L σ))
    (∫ t, unitCost C R T w π U (outcome π L (resample U σ t)) ∂iid C.distribution.measure) ≤
      boxCost r U p H u m := by
  intro Q p H m u
  rw [partition π C.distribution.measure (hπ.anti hw) U L cover]
  refine sum_le_sum fun J hj => ?_
  rw [unit_eq (forced_inter π U L σ (mem_powerset.mp hj))]
  have hp := (hπ (Q J)).1
  have h1 : 0 ≤ 1-p J/H J := sub_nonneg.mpr
    ((div_le_one (C.hpos (Set.Ioo_subset_Icc_self hp))).mpr (C.above _ hp))
  have h2 : 0 ≤ 1-p J := (sub_pos.mpr hp.2).le
  have h3 : 0 ≤ m J := mul_nonneg (hR _ hp) (overlap_bounds hw ht hπ (Q J) U).1
  have h4 : 0 ≤ factor r U.card J.card (p J) (H J) * (1+m J) := by unfold factor; positivity
  exact mul_le_mul_of_nonneg_right (conditional_run hπ hw U J σ L cover) h4

end TwoColours
