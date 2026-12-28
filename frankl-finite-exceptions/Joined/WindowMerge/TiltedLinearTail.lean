module

public import Joined.WindowMerge.FixedCountLinearMoment
public import Joined.WindowMerge.ResetCountTail

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

private abbrev Orders (M : ℕ) := PoolPositions K I O ≃ Fin M

/-- Mixing the fixed-count exponential bounds over the reset Poisson
marks gives a centered exponential bound for the actual displaced pool. -/
theorem poisson_tilted_linear_exp {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ s l θ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ) (hl : 0 < l)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hscore : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1)
    (n₀ : ℕ) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hK : ⌊l+l⌋₊ ≤ K) (hcap : 2*⌊l+l⌋₊+n₀ ≤ M)
    (hc : |-s*d/l| * τ ≤ 1/16) (hθ : |θ| * τ ≤ 1/16)
    (hs : s^2 ≤ a*l) (ht : |θ*s/l| ≤ 1/6) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d)
      (fun U => Real.exp (θ*((∑ i ∈ U, v i)+s))) ≤ 2*Real.exp (36*a*θ^2) := by
  let c := -s*d/l
  let P := Orders (K := K) (I := I) (O := O) M
  let C := Fin (⌊l+l⌋₊+1)
  let F (U : Finset (Fin M)) := Real.exp (θ*((∑ i ∈ U, v i)+s))
  let G (n : C) (U : Finset (Fin M)) := Real.exp (θ*((∑ i ∈ U, v i)-c*n.val/d))
  let T (n : C) := Real.exp ((-θ*s/l)*((n.val : ℝ)-l))
  let D (n : C) (p : P) := ∏ j ∈ Finset.range n.val, (1+c*poolSlot v j p)
  let A := Real.exp (35*a*θ^2)
  change tiltedPoolExpect v l (-s*d) F ≤ _
  rw [← poisson_pool_joint_expectation, Fintype.sum_prod_type]
  change (∑ n : C, ∑ p : P, (resetCountMass l n / (Fintype.card P : ℝ)) *
    (F (referencePool p) * D n p)) ≤ _
  have hF (n : C) (U : Finset (Fin M)) : F U = T n * G n U := by
    dsimp [F,T,G,c]
    rw [← Real.exp_add]
    congr 1
    field_simp
    <;> ring
  have hfix (n : C) :
      (∑ p : P, G n (referencePool p) * D n p)/(Fintype.card P : ℝ) ≤ A := by
    have hn := Nat.le_of_lt_succ n.isLt
    exact fixed_count_tilted_linear_exp hM v a d τ c θ hd hτ ha hscore hcenter hnorm
      n.val n₀ (hn.trans hK) hn₀ hpop (by omega) hc hθ
  have hpoint (n : C) :
      (∑ p : P, (resetCountMass l n / (Fintype.card P : ℝ)) *
        (F (referencePool p) * D n p)) ≤ A*(resetCountMass l n*T n) := by
    simp_rw [hF n]
    calc
      _ = (resetCountMass l n*T n) *
          ((∑ p : P, G n (referencePool p)*D n p)/(Fintype.card P : ℝ)) := by
        simp only [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by
        rw [mul_comm A]
        exact mul_le_mul_of_nonneg_left (hfix n) (mul_nonneg
          (reset_count_mass_nonneg l hl.le n) (Real.exp_nonneg _))
  have hcount := reset_count_centered_exp l (-θ*s/l) hl.le
    (by simpa [abs_div, abs_mul] using ht)
  change (∑ n : C, resetCountMass l n*T n) ≤ 2*Real.exp (l*(-θ*s/l)^2) at hcount
  refine (Finset.sum_le_sum (fun n _ => hpoint n)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hcount (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hh : l*(-θ*s/l)^2 ≤ a*θ^2 := by
    calc
      _ = θ^2*(s^2/l) := by field_simp
      _ ≤ θ^2*a := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hl).2 hs) (sq_nonneg _)
      _ = _ := mul_comm _ _
  linarith only [hh]

private theorem pool_tail_exponential_majorant (y t x : ℝ) (ht : 0 ≤ t) :
    (if y ≤ |x| then (1 : ℝ) else 0) ≤
      Real.exp (-t*y)*(Real.exp (t*x)+Real.exp ((-t)*x)) := by
  by_cases h : y ≤ |x|
  · rcases le_abs.mp h with hp | hn
    · simp only [h, ite_true, mul_add, ← Real.exp_add]
      refine le_trans (Real.one_le_exp_iff.mpr ?_) (le_add_of_nonneg_right (Real.exp_nonneg _))
      linarith only [mul_le_mul_of_nonneg_left hp ht]
    · simp only [h, ite_true, mul_add, ← Real.exp_add]
      refine le_trans (Real.one_le_exp_iff.mpr ?_) (le_add_of_nonneg_left (Real.exp_nonneg _))
      linarith only [mul_le_mul_of_nonneg_left hn ht]
  · simp only [h, ite_false]
    positivity

set_option maxHeartbeats 500000 in
/-- The linear-score tail in §12.3, written with finite displacement,
Taylor, and Poisson budgets. The constants work for every pool size. -/
theorem tilted_linear_score_tail {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ s l y : ℝ) (ha0 : 0 < a) (hd : 0 < d) (hτ : 0 ≤ τ) (hl : 0 < l)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hscore : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1)
    (n₀ : ℕ) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hK : ⌊l+l⌋₊ ≤ K) (hcap : 2*⌊l+l⌋₊+n₀ ≤ M)
    (hc : |-s*d/l| * τ ≤ 1/16) (hy : 0 ≤ y) (hclip : y*τ ≤ (9/2)*a)
    (hs : s^2 ≤ a*l) (hbudget : y*|s| ≤ 12*a*l) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d)
      (fun U => if y ≤ |(∑ i ∈ U, v i)+s| then 1 else 0) ≤
      4*Real.exp (-y^2/(144*a)) := by
  let t := y/(72*a)
  let c := -s*d/l
  let P := Orders (K := K) (I := I) (O := O) M
  let C := Fin (⌊l+l⌋₊+1)
  let F (U : Finset (Fin M)) := if y ≤ |(∑ i ∈ U, v i)+s| then (1 : ℝ) else 0
  let H (u : ℝ) (U : Finset (Fin M)) := Real.exp (u*((∑ i ∈ U, v i)+s))
  let w (n : C) (p : P) := (resetCountMass l n/(Fintype.card P : ℝ)) *
    ∏ j ∈ Finset.range n.val, (1+c*poolSlot v j p)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hth : |t| * τ ≤ 1/16 := by
    rw [abs_of_nonneg ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hclip]
  have hts : |t*s/l| ≤ 1/6 := by
    rw [abs_div, abs_of_pos hl, abs_mul, abs_of_nonneg ht]
    apply (div_le_iff₀ hl).2
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hbudget]
  have hw (n : C) (p : P) : 0 ≤ w n p := by
    apply mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le n) (Nat.cast_nonneg _))
    apply Finset.prod_nonneg
    intro j _
    have hg : |poolSlot v j p| ≤ 2*τ := by
      by_cases hj : j < K
      · rw [poolSlot, dif_pos hj]
        let x := p (Sum.inl (Sum.inl ⟨j,hj⟩))
        let y := p (Sum.inr (Sum.inl ⟨j,hj⟩))
        change |v x-v y| ≤ 2*τ
        have h := abs_add_le (v x) (-v y)
        rw [← sub_eq_add_neg, abs_neg] at h
        linarith only [h,hscore x,hscore y]
      · rw [poolSlot, dif_neg hj, abs_zero]
        linarith only [hτ]
    have hg' : |c*poolSlot v j p| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hg (abs_nonneg c)).trans (by linarith only [hc])
    linarith only [(abs_le.mp hg').1]
  have hmgf (u : ℝ) (hu : u = t ∨ u = -t) :
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (H u) ≤
      2*Real.exp (36*a*t^2) := by
    have hsquare : u^2 = t^2 := by rcases hu with rfl | rfl <;> ring
    rw [← hsquare]
    have h1 : |u| * τ ≤ 1/16 := by rcases hu with rfl | rfl <;> simpa using hth
    have h2 : |u*s/l| ≤ 1/6 := by
      rcases hu with rfl | rfl
      · exact hts
      · simpa [abs_div, abs_mul] using hts
    exact poisson_tilted_linear_exp hM v a d τ s l u hd hτ hl ha hscore hcenter hnorm
      n₀ hn₀ hpop hK hcap hc h1 hs h2
  have hj (f : Finset (Fin M) → ℝ) :
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) f =
      ∑ n : C, ∑ p : P, w n p * f (referencePool p) := by
    rw [← poisson_pool_joint_expectation, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro p _
    dsimp [w,c]
    ring
  change tiltedPoolExpect v l (-s*d) F ≤ _
  calc
    _ ≤ Real.exp (-t*y)*(tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (H t) +
        tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) (H (-t))) := by
      simp only [hj, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro p _
      have he := mul_le_mul_of_nonneg_left
        (pool_tail_exponential_majorant y t ((∑ i ∈ referencePool p, v i)+s) ht) (hw n p)
      dsimp only [F, H]
      nlinarith only [he]
    _ ≤ Real.exp (-t*y)*(4*Real.exp (36*a*t^2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      linarith only [hmgf t (Or.inl rfl), hmgf (-t) (Or.inr rfl)]
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      dsimp [t]
      field_simp
      <;> ring

/-- The §12.3 linear-score tail on the manuscript displacement scale.
The two scale inequalities follow eventually from `R*τ → 0` and
`d/R² → ∞` for every fixed Poisson fraction `cl`. -/
theorem tilted_linear_score_tail_scaled {M : ℕ} (hM : 12 ≤ M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ s l R cl y : ℝ) (ha0 : 0 < a) (hd : 0 < d)
    (hτ : 0 ≤ τ) (hR : 0 ≤ R) (hcl : 0 < cl) (hl : l = cl*a*d)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hscore : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1)
    (hK : ⌊l+l⌋₊ ≤ K) (hcap : 4*⌊l+l⌋₊ ≤ M)
    (hs : |s| ≤ 4*a*R) (hy : 0 ≤ y) (hyR : y ≤ 4*a*R)
    (hscale : R*τ ≤ cl/64) (hscale' : R*τ ≤ 1) (hvariance : 16*R^2 ≤ cl*d) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d)
      (fun U => if y ≤ |(∑ i ∈ U, v i)+s| then 1 else 0) ≤
      4*Real.exp (-y^2/(144*a)) := by
  let n₀ := M-2*⌊l+l⌋₊
  have hn₀ : 6 ≤ n₀ := by dsimp [n₀]; omega
  have hpop : M ≤ 2*n₀ := by dsimp [n₀]; omega
  have hcard : 2*⌊l+l⌋₊+n₀ ≤ M := by dsimp [n₀]; omega
  have hl0 : 0 < l := by rw [hl]; positivity
  have hclip : |-s*d/l| * τ ≤ 1/16 := by
    have he : -s*d/l = -s/(cl*a) := by rw [hl]; field_simp
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hcl ha0), div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos hcl ha0)).2
    have hh := (mul_le_mul_of_nonneg_right hs hτ).trans
      (show 4*a*R*τ ≤ (1/16)*(cl*a) by
        nlinarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4*a by positivity)])
    exact hh
  have hvar : (4*a*R)^2 ≤ a*l := by
    rw [hl]
    nlinarith only [mul_le_mul_of_nonneg_left hvariance (sq_nonneg a)]
  have hyclip : y*τ ≤ (9/2)*a := by
    nlinarith only [mul_le_mul_of_nonneg_right hyR hτ,
      mul_le_mul_of_nonneg_left hscale' (show 0 ≤ 4*a by positivity), ha0.le]
  have hsvar : s^2 ≤ a*l := by
    have hh := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rw [sq_abs] at hh
    exact hh.trans hvar
  have hb : y*|s| ≤ 12*a*l := by
    have hh := mul_le_mul hyR hs (abs_nonneg s) (show 0 ≤ 4*a*R by positivity)
    nlinarith only [hh,hvar,mul_nonneg ha0.le hl0.le]
  exact tilted_linear_score_tail (K := K) (I := I) (O := O) (by omega) v a d τ s l y
    ha0 hd hτ hl0 ha hscore hcenter hnorm n₀ hn₀ hpop hK hcard hclip hy hyclip hsvar hb

end
end WindowMerge
