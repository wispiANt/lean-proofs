module

public import Mathlib.Analysis.MeanInequalities
public import Joined.Recover.LogWidthWitness

@[expose] public section

open Finset Diffuse

namespace Window.Recover

/-- The Young inequality absorption in §9(3). -/
theorem log_width_absorb {β A s : ℝ} (hβ : 0 ≤ β) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    A*β^(3/4 : ℝ)*s^(1/4 : ℝ) ≤ s/4+(3/4 : ℝ)*A^(4/3 : ℝ)*β := by
  have hP : (4 : ℝ).HolderConjugate (4/3 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hs (1/4 : ℝ))
    (mul_nonneg hA (Real.rpow_nonneg hβ (3/4 : ℝ))) hP
  rw [← Real.rpow_mul hs, Real.mul_rpow hA (Real.rpow_nonneg hβ _),
    ← Real.rpow_mul hβ] at h
  norm_num at h
  nlinarith only [h]

/-- At every cut, the part perpendicular to the central cut only loses an
additive multiple of the scale `β` after thickening. -/
theorem log_width_enlargement_radius {β A B s : ℝ}
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hSmall : B*β ≤ 1/2) {q : ℝ}
    (hEdge : β^(3/4 : ℝ)*q ≤ β) :
    1-(B+A+(3/4 : ℝ)*A^(4/3 : ℝ))*β ≤
      (1-B*β)*(1+s)-A*β^(3/4 : ℝ)*(s^(1/4 : ℝ)+q) := by
  have h := log_width_absorb hβ hA hs
  have he := mul_le_mul_of_nonneg_left hEdge hA
  have hm := mul_le_mul_of_nonneg_right hSmall hs
  nlinarith only [h,he,hm,hs]

/-- Zero-sum points stay a positive total distance from the enlarged carrier
if each cut has the directional lower bound computed in §9(3). -/
theorem log_width_sum_distances {a : Parameters} {D : Family a.n}
    (ha : a.Valid) (hu : 0 ≤ a.u) (hShift : Shifted D) (hAdm : Admissible a D)
    {σ : ℝ} (hσ : 0 < σ) (error : ℕ → ℝ) (m : ℕ) {d R : ℝ}
    (hp : ∀ j, 0 < j → j < a.n →
      (a.r : ℝ)*R + (a.r : ℝ)*d*‖unitPrefix a.n j -
        inner ℝ (unitPrefix a.n m) (unitPrefix a.n j) • unitPrefix a.n m‖ ≤
      ((a.t : ℝ)+(a.u : ℝ)*j/a.n-(a.r : ℝ)*error j)/(σ*‖prefixVec a.n j‖))
    (x g e : Fin a.r → Vec a.n) (hx : ∑ i, x i = 0)
    (hg : ∀ i, g i ∈ logWidthCarrier a D σ error)
    (he : ∀ i, ‖e i‖ ≤ d ∧ inner ℝ (unitPrefix a.n m) (e i) = 0) :
    (a.r : ℝ)*R ≤ ∑ i, ‖x i-(g i+e i)‖ := by
  obtain ⟨j,hj,hjn,hW⟩ := log_width_directional_witness a D ha hu hShift hAdm hσ error g hg
  let u := unitPrefix a.n j
  let v := unitPrefix a.n m
  let p := u - inner ℝ v u • v
  have hU : ‖u‖ = 1 := unitPrefix_norm hj hjn
  have hE (i : Fin a.r) : inner ℝ u (e i) ≤ d * ‖p‖ := by
    have hh : inner ℝ p (e i) = inner ℝ u (e i) := by
      dsimp [p,v]
      rw [inner_sub_left,real_inner_smul_left,(he i).2,mul_zero,sub_zero]
    rw [← hh]
    calc
      _ ≤ ‖p‖*‖e i‖ := real_inner_le_norm _ _
      _ ≤ ‖p‖*d := mul_le_mul_of_nonneg_left (he i).1 (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hC (i : Fin a.r) : inner ℝ u (x i-(g i+e i)) ≤ ‖x i-(g i+e i)‖ := by
    simpa only [hU,one_mul] using (real_inner_le_norm u (x i-(g i+e i)))
  have hs := sum_le_sum (s := (univ : Finset (Fin a.r))) (fun i _ => hC i)
  have hE' := sum_le_sum (s := (univ : Finset (Fin a.r))) (fun i _ => hE i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hE'
  simp only [inner_sub_right,inner_add_right,sum_sub_distrib,sum_add_distrib,← inner_sum,
    hx,inner_zero_right] at hs
  have hw := (hp j hj hjn).trans hW
  simp only [u,v,p] at hE'
  simp only [u,inner_sum] at hs
  nlinarith only [hE',hs,hw]

end Window.Recover
