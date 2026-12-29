module

public import GeneralPosition.Colorful
public import GeneralPosition.Reduction

@[expose] public section

open Set Module
open scoped ENNReal
namespace Cascade
noncomputable section
variable {d m : ℕ}

private abbrev Lift (d m : ℕ) := EuclideanSpace ℝ (Fin m × Option (Fin d))

private def hom (x : Point d) : Option (Fin d) → ℝ
  | none => 1
  | some i => x i

/-- Sarkaria lift in coordinates. The last part contributes to all blocks. -/
private def offer (x : Point d) (j : Option (Fin m)) : Lift d m :=
  WithLp.toLp 2 fun p =>
    (if j = some p.1 then hom x p.2 else 0) - (if j = none then hom x p.2 else 0)

private theorem offer_zero (x : Point d) :
    (0 : Lift d m) ∈ convexHull ℝ (range (offer x)) := by
  have he : ∑ j : Option (Fin m), offer x j = 0 := by
    ext ⟨i,k⟩
    simp [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_option, offer]
  have hp : 0 < ∑ _j : Option (Fin m), (1 : ℝ) := by simp; positivity
  have hm := (convex_convexHull ℝ (range (offer x))).centerMass_mem
    (fun _ _ => zero_le_one) hp (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
  simpa [Finset.centerMass, he] using hm

theorem affine_tverberg (X : Finset (Point d)) (r : ℕ) (hr : 1 ≤ r)
    (hn : (r-1)*(d+1)+1 ≤ X.card) : (T X r).Nonempty := by
  classical
  obtain _ | m := r
  · omega
  let v : ↥X → Option (Fin m) → Lift d m := fun x => offer x.val
  have hc : finrank ℝ (Lift d m) < Fintype.card ↥X := by
    simpa [Lift, Fintype.card_prod] using hn
  obtain ⟨f, hf⟩ := colorful v hc (fun x => offer_zero x.val)
  rw [convexHull_range_eq_exists_affineCombination] at hf
  obtain ⟨s,w,hw,ho,hs⟩ := hf
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ho] at hs
  let part := fun j => s.filter (fun i => f i = j)
  have he (j : Option (Fin m)) (k : Option (Fin d)) :
      ∑ i ∈ part j, w i * hom i.val k = ∑ i ∈ part none, w i * hom i.val k := by
    cases j with
    | none => rfl
    | some j =>
      have h := congrArg (fun y : Lift d m => y.ofLp (j,k)) hs
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        v, offer, mul_sub, mul_ite, mul_zero,
        Finset.sum_sub_distrib, PiLp.zero_apply, sub_eq_zero] at h
      simpa only [part, Finset.sum_filter] using h
  have mass (j) : ∑ i ∈ part j, w i = ∑ i ∈ part none, w i := by
    simpa [hom] using he j none
  have hp : 0 < ∑ i ∈ part none, w i := by
    by_contra! h
    have hz : ∑ j, ∑ i ∈ part j, w i ≤ 0 :=
      Finset.sum_nonpos fun j _ => (mass j).trans_le h
    unfold part at hz
    rw [Finset.sum_fiberwise, ho] at hz
    exact one_pos.not_ge hz
  let p := fun x : ↥X => x.val
  let e : Fin (m+1) ≃ Option (Fin m) := Fintype.equivOfCardEq (by simp)
  refine ⟨(part none).centerMass w p, fun j => p '' ↑(part (e j)), ?_, ?_, ?_⟩
  · rintro j _ ⟨i,_,rfl⟩
    exact i.property
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
    have hba : b = a := Subtype.ext hab
    subst b
    exact hij (e.injective (((Finset.mem_filter.mp ha).2).symm.trans
      (Finset.mem_filter.mp hb).2))
  · intro j
    have hv : ∑ i ∈ part (e j), w i • p i = ∑ i ∈ part none, w i • p i := by
      funext k
      simpa [Finset.sum_apply, p, hom] using he (e j) (some k)
    have hm : (part (e j)).centerMass w p ∈ convexHull ℝ (p '' ↑(part (e j))) :=
      (convex_convexHull ℝ _).centerMass_mem
        (fun i hi => hw i (Finset.mem_filter.mp hi).1) (hp.trans_eq (mass _).symm)
        (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
    simpa only [Finset.centerMass, mass (e j), hv] using hm

/-- Remaining positive-dimensional case after affine Tverberg. -/
theorem reay_of_positive (core : ∀ (Y : Finset (Point d)), GeneralPosition Y →
    ∀ r k : ℕ, 2 ≤ r → 1 ≤ k → k ≤ d → Y.card = (r - 1) * (d + 1) + k + 1 →
      (k : ℝ≥0∞) ≤ dimH (T Y r))
    {X : Finset (Point d)} (hg : GeneralPosition X) : ReayBound X := by
  apply reay_of_exact _ hg
  intro Y hY r k hr hk hn
  refine ⟨affine_tverberg Y r (by omega) (by omega), ?_⟩
  by_cases h : k = 0
  · simp [h]
  exact core Y hY r k hr (by omega) hk hn

end
end Cascade
