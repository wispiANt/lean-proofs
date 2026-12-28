module

public import Joined.Location.PrefixBudget
public import Joined.Location.PrefixDirection
public import Joined.Location.PrefixSaturation

@[expose] public section

namespace Window.Location

open Finset

noncomputable def normalizedNegativePrefix (L m : ℕ) (r : ℝ) (x : Fin L) : ℝ :=
  -(√r/√((m:ℝ)*(1-(m:ℝ)/L)))*prefixCoeff L m x

noncomputable def prefixPaymentLoad {L : ℕ} (v : Fin L → ℝ) (r z : ℝ) (j : Fin L) : ℝ :=
  z*(-(∑ x ∈ univ.filter (fun x => x ≤ j),v x)/r)

theorem prefix_fraction_range {L : ℕ} (j : Fin L) :
    (((j.val+1:ℕ):ℝ)/(L:ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  exact ⟨by positivity,(div_le_one hL).2 (by exact_mod_cast j.isLt)⟩

theorem prefix_payment_inner_product {L : ℕ} (v : Fin L → ℝ) (hV : ∑ x,v x = 0) (j : Fin L) :
    -(∑ x ∈ univ.filter (fun x => x ≤ j),v x) =
      -(∑ x,v x*prefixCoeff L (j.val+1) x) := by
  have he (x : Fin L) : v x*prefixCoeff L (j.val+1) x =
      (if x ≤ j then v x else 0)-v x*(((j.val+1:ℕ):ℝ)/L) := by
    unfold prefixCoeff
    by_cases hx : x ≤ j
    · have hx' : x.val < j.val+1 := Nat.lt_succ_of_le hx
      simp only [hx,hx',ite_true]
      ring
    · have hx' : ¬x.val < j.val+1 := fun h => hx (Nat.le_of_lt_succ h)
      simp only [hx,hx',ite_false]
      ring
  simp only [sum_filter,he,sum_sub_distrib,← sum_mul,hV,zero_mul,sub_zero]

/-- The first Cauchy--Schwarz comparison of §19.1(3) for every
finite prefix, including the full population. -/
theorem prefix_payment_load_bound {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (v : Fin (r*d) → ℝ) (hV : ∑ x,v x = 0) (hE : ∑ x,(v x)^2 = r)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (j : Fin (r*d)) :
    let L := r*d
    let m := j.val+1
    let x := (m:ℝ)/(L:ℝ)
    let z := 2*√(A*B/(d:ℝ))
    prefixPaymentLoad v r z j ≤ 2*√(A*B*(x*(1-x))) := by
  intro L m x z
  have hL : 0 < L := Nat.mul_pos hr hd
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm : m ≤ L := j.isLt
  have hx := prefix_fraction_range j
  have hVar : 0 ≤ (m:ℝ)*(1-x) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx.2)
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin L)) v (prefixCoeff L m)
  rw [hE,prefix_coeff_second_moment hL hm] at hCS
  change (∑ y,v y*prefixCoeff L m y)^2 ≤ (r:ℝ)*((m:ℝ)*(1-x)) at hCS
  have hp : -(∑ y,v y*prefixCoeff L m y) ≤ √((r:ℝ)*((m:ℝ)*(1-x))) := by
    refine (neg_le_abs _).trans ?_
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs,Real.sq_sqrt (mul_nonneg hr'.le hVar)]
    exact hCS
  have hz : 0 ≤ z := by unfold z; positivity
  unfold prefixPaymentLoad
  rw [prefix_payment_inner_product v hV j]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hr'.le) hz).trans_eq ?_
  have hX : (m:ℝ) = (r:ℝ)*d*x := by
    unfold x L
    rw [Nat.cast_mul]
    field_simp
  have he : √((r:ℝ)*((m:ℝ)*(1-x)))/(r:ℝ) = √((d:ℝ)*(x*(1-x))) := by
    rw [hX,show (r:ℝ)*((r:ℝ)*d*x*(1-x)) = (r:ℝ)^2*((d:ℝ)*(x*(1-x))) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr'.le,mul_div_cancel_left₀ _ hr'.ne']
  rw [he]
  unfold z
  rw [mul_assoc,← Real.sqrt_mul (div_nonneg (mul_nonneg hA hB) hd'.le)]
  congr 2
  field_simp

/-- The normalized prefix has unit energy in the sampling convention
and its correlation with the score is the normalized prefix load. -/
theorem prefix_payment_correlation {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (v : Fin (r*d) → ℝ) (hV : ∑ x,v x = 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (j : Fin (r*d)) (hj : j.val+1 < r*d) :
    let L := r*d
    let m := j.val+1
    let x := (m:ℝ)/(L:ℝ)
    let z := 2*√(A*B/(d:ℝ))
    let e := normalizedNegativePrefix L m r
    (∑ y,e y) = 0 ∧ (∑ y,(e y)^2) = (r:ℝ) ∧
    (∑ y,v y*e y)/(r:ℝ) = prefixPaymentLoad v r z j/(2*√(A*B*(x*(1-x)))) := by
  intro L m x z e
  have hL : 0 < L := Nat.mul_pos hr hd
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.succ_pos j.val
  have hx₀ : 0 < x := div_pos hm' hL'
  have hx₁ : 0 < 1-x := sub_pos.mpr ((div_lt_one hL').2 (by exact_mod_cast hj))
  let V := (m:ℝ)*(1-x)
  have hVar : 0 < V := mul_pos hm' hx₁
  have hRoot : 0 < √V := Real.sqrt_pos.mpr hVar
  have hCoeff (y : Fin L) : e y = -(√(r:ℝ)/√V)*prefixCoeff L m y := rfl
  have hX : (m:ℝ) = (r:ℝ)*d*x := by
    unfold x L
    rw [Nat.cast_mul]
    field_simp
  have hPc : ∑ y,prefixCoeff L m y = 0 := prefix_coeff_centered hL hj.le
  refine ⟨?_,?_,?_⟩
  · simp only [hCoeff,← mul_sum,hPc,mul_zero]
  · simp only [hCoeff,mul_pow,← mul_sum,neg_pow_two,div_pow,Real.sq_sqrt hr'.le,
      Real.sq_sqrt hVar.le]
    rw [prefix_coeff_second_moment (n := L) (m := m) hL (show m ≤ L from hj.le)]
    change (r:ℝ)/V*V = r
    exact div_mul_cancel₀ _ hVar.ne'
  · have hDen : 0 < 2*√(A*B*(x*(1-x))) := by positivity
    have hR : (√(r:ℝ)/√V)*(2*√(A*B*(x*(1-x)))) = z := by
      have hZ : √V = √(r:ℝ)*√((d:ℝ)*(x*(1-x))) := by
        unfold V
        rw [hX,show (r:ℝ)*d*x*(1-x) = (r:ℝ)*((d:ℝ)*(x*(1-x))) by ring,
          Real.sqrt_mul hr'.le]
      have hG : 0 < √((d:ℝ)*(x*(1-x))) := by positivity
      rw [hZ]
      have he : √((d:ℝ)*(x*(1-x)))*z = 2*√(A*B*(x*(1-x))) := by
        unfold z
        rw [mul_left_comm,← Real.sqrt_mul (by positivity : 0 ≤ (d:ℝ)*(x*(1-x)))]
        congr 2
        field_simp
      rw [← he]
      field_simp [(Real.sqrt_pos.mpr hr').ne',hG.ne']
    apply (eq_div_iff hDen.ne').2
    unfold prefixPaymentLoad
    rw [prefix_payment_inner_product v hV j]
    have he (y : Fin L) : v y*e y = -(√(r:ℝ)/√V)*(v y*prefixCoeff L m y) := by rw [hCoeff]; ring
    simp only [he,← mul_sum]
    calc
      _ = ((√(r:ℝ)/√V)*(2*√(A*B*(x*(1-x)))))* (-(∑ y,v y*prefixCoeff L m y)/(r:ℝ)) := by ring
      _ = _ := by rw [hR]

end Window.Location
