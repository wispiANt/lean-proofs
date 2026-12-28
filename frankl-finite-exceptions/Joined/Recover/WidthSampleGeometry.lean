module

public import Joined.Recover.WidthGeometry

@[expose] public section

namespace Window.Recover

/-- The parameters of the adjacent samples used by the pure-width ratio. -/
noncomputable def leftDisp (a : Parameters) (j : ℕ) : ℝ := (a.t : ℝ)/width a (j+1)
noncomputable def rightDisp (a : Parameters) (j : ℕ) : ℝ :=
  ((a.t : ℝ)+a.u)/(a.n-width a j : ℕ)

set_option maxHeartbeats 1000000 in
/-- The two sample sizes are expressed exactly by the displacements.
The second uses t+u, which is at least t. -/
theorem width_sample_sizes (a : Parameters) {j : ℕ} (ha : a.Valid) (hu : 0 ≤ a.u)
    (hj : j < a.d) (hw : width a (j+1) ≤ a.n) :
    let α := leftDisp a j
    let β := rightDisp a j
    0 < α ∧ α < 1 ∧ 0 < β ∧
      ((j+1 : ℕ) : ℝ) = a.lam*(1-α)/α ∧
      (a.d-j : ℕ) = (((a.t : ℝ)+a.u)/a.r)*(1+β)/β ∧
      a.lam/β ≤ ((a.d-j : ℕ) : ℝ) := by
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := ha.2.1; omega : 0 < a.t)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := ha.1; omega : 0 < a.r)
  have htu : 0 < (a.t : ℝ)+a.u := by
    have hh : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
    linarith
  have hS : width a (j+1) = width a j+a.r := by simp [width,Nat.mul_succ,Nat.add_assoc]
  have hw₁ : width a j < a.n := by have := ha.1; omega
  have hW₁ : (0 : ℝ) < (a.n-width a j : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hw₁)
  have hW₂ : (a.t : ℝ) < width a (j+1) := by
    exact_mod_cast (show a.t < width a (j+1) from
      Nat.lt_add_of_pos_right (Nat.mul_pos (by have := ha.1; omega) (by omega)))
  have hα : 0 < leftDisp a j := div_pos ht (ht.trans hW₂)
  have hβ : 0 < rightDisp a j := by unfold rightDisp; positivity
  have hα' : leftDisp a j < 1 := by unfold leftDisp; exact (div_lt_one (ht.trans hW₂)).mpr hW₂
  have ⟨h₁,h₂⟩ := width_adjacent_means a ha hj hw
  have h₂' : (((a.d-j : ℕ) : ℝ)) = (((a.t : ℝ)+a.u)/a.r)*(1+rightDisp a j)/rightDisp a j := by
    change hitMean (a.n-width a j) (a.d-j) a.r = 1+rightDisp a j at h₂
    rw [← h₂]
    unfold rightDisp hitMean
    field_simp [hr.ne',hW₁.ne',htu.ne']
  refine ⟨hα,hα',hβ,?_,h₂',?_⟩
  · change hitMean (width a (j+1)) (j+1) a.r = 1-leftDisp a j at h₁
    rw [← h₁]
    unfold hitMean leftDisp Parameters.lam
    field_simp [hr.ne',ht.ne',(ht.trans hW₂).ne']
  · rw [h₂']
    apply div_le_div_of_nonneg_right _ hβ.le
    have hU : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
    have hL : a.lam ≤ ((a.t : ℝ)+a.u)/a.r :=
      div_le_div_of_nonneg_right (by linarith) hr.le
    exact hL.trans (by
      have hT : 0 ≤ ((a.t : ℝ)+a.u)/a.r := by positivity
      nlinarith only [mul_nonneg hT hβ.le])

/-- The left-window conditions force the left displacement above the central
tilt while the right displacement is at most that tilt. -/
theorem width_sample_left (a : Parameters) {j : ℕ} (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) (hw : width a (j+1) ≤ a.n) {ρ : ℝ}
    (hρ : 0 < ρ) (_hρ' : ρ < 1)
    (hLeft : (width a (j+1) : ℝ) ≤ (1-ρ)*a.w) :
    a.ϑ ≤ (1-ρ)*leftDisp a j ∧ rightDisp a j ≤ a.ϑ := by
  obtain ⟨hn,ht,hu',hv,hvw,hvN,_⟩ := width_center_identities a ha hu hd
  have h₁ : (0 : ℝ) < width a (j+1) := by
    exact_mod_cast (show 0 < width a (j+1) by unfold width; have := ha.2.1; omega)
  have hS : width a (j+1) = width a j+a.r := by simp [width,Nat.mul_succ,Nat.add_assoc]
  have hW₁ : width a j < a.n := by have := ha.1; omega
  have hW₁' : (0 : ℝ) < (a.n-width a j : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hW₁)
  have hwv : a.ϑ*a.w=(a.t : ℝ) := by rw [hvw,mul_div_cancel₀ _ hv.ne']
  have hwm : (width a j : ℝ) ≤ width a (j+1) := by exact_mod_cast (show width a j ≤ width a (j+1) by omega)
  have hwp : 0 ≤ a.w := by rw [hvw]; positivity
  constructor
  · unfold leftDisp
    rw [← mul_div_assoc,le_div_iff₀ h₁]
    have hh := mul_le_mul_of_nonneg_left hLeft hv.le
    nlinarith only [hh,congrArg (fun x : ℝ => x*(1-ρ)) hwv]
  · unfold rightDisp
    rw [div_le_iff₀ hW₁',Nat.cast_sub hW₁.le]
    have he : (width a j : ℝ) ≤ a.w := by nlinarith only [hwm,hLeft,mul_nonneg hρ.le hwp]
    have hh := mul_le_mul_of_nonneg_left (show (a.n : ℝ)-a.w ≤ a.n-width a j by linarith) hv.le
    exact hvN.symm.trans_le hh

/-- At a right-tail width the right displacement dominates the central
tilt, and the left displacement has a fixed relative gap. -/
theorem width_sample_right (a : Parameters) {j : ℕ} (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) (hw : width a (j+1) ≤ a.n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hRight : (1+ρ)*a.w ≤ (width a j : ℝ)) :
    leftDisp a j ≤ a.ϑ/(1+ρ) ∧ a.ϑ ≤ rightDisp a j ∧
      leftDisp a j ≤ (1-ρ/2)*rightDisp a j := by
  obtain ⟨hn,ht,hu',hv,hvw,hvN,_⟩ := width_center_identities a ha hu hd
  have h₁ : (0 : ℝ) < width a (j+1) := by
    exact_mod_cast (show 0 < width a (j+1) by unfold width; have := ha.2.1; omega)
  have hS : width a (j+1) = width a j+a.r := by simp [width,Nat.mul_succ,Nat.add_assoc]
  have hW₁ : width a j < a.n := by have := ha.1; omega
  have hW₁' : (0 : ℝ) < (a.n-width a j : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hW₁)
  have hwv : a.ϑ*a.w=(a.t : ℝ) := by rw [hvw,mul_div_cancel₀ _ hv.ne']
  have hwm : (width a j : ℝ) ≤ width a (j+1) := by exact_mod_cast (show width a j ≤ width a (j+1) by omega)
  have hwp : 0 ≤ a.w := by rw [hvw]; positivity
  have h₁' : leftDisp a j ≤ a.ϑ/(1+ρ) := by
    unfold leftDisp
    rw [div_le_div_iff₀ h₁ (by linarith)]
    have hh := mul_le_mul_of_nonneg_right (hRight.trans hwm) hv.le
    nlinarith only [hh,congrArg (fun x : ℝ => x*(1+ρ)) hwv]
  have h₂' : a.ϑ ≤ rightDisp a j := by
    unfold rightDisp
    rw [le_div_iff₀ hW₁',Nat.cast_sub hW₁.le]
    have he : a.w ≤ (width a j : ℝ) := by nlinarith only [hRight,mul_nonneg hρ.le hwp]
    have hh := mul_le_mul_of_nonneg_left (show (a.n : ℝ)-width a j ≤ a.n-a.w by linarith) hv.le
    exact hh.trans_eq hvN
  refine ⟨h₁',h₂',h₁'.trans ?_⟩
  have hh : 1/(1+ρ) ≤ 1-ρ/2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρ')]
  have hh' := mul_le_mul_of_nonneg_right hh hv.le
  have hh'' := mul_le_mul_of_nonneg_left h₂' (show 0 ≤ 1-ρ/2 by linarith)
  nlinarith only [hh',hh'',show a.ϑ/(1+ρ)=(1/(1+ρ))*a.ϑ by ring]

end Window.Recover
