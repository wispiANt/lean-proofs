module

public import Joined.WindowMerge.OrientedGapMoment
public import Joined.WindowMerge.ResetCountTail

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

abbrev GridPoolOrders (M : ℕ) := PoolPositions K I O ≃ Fin M

/-- Expectation over the reset count and the uniform initial ordering. -/
def resetReferenceMean {M : ℕ} (l : ℝ) :
    ((Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ n, resetCountMass l n * referenceMean (fun p => f (n,p))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    change resetCountMass l n * referenceMean
        ((fun p => f (n,p))+(fun p => g (n,p))) = _
    rw [map_add, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have he : (fun p : GridPoolOrders (K := K) (I := I) (O := O) M => c*f (n,p)) =
        c • (fun p : GridPoolOrders (K := K) (I := I) (O := O) M => f (n,p)) := rfl
    rw [he,map_smul,smul_eq_mul]
    ring

theorem reset_reference_mono {M : ℕ} (l : ℝ) (hl : 0 ≤ l)
    (f g : (Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M) → ℝ) (h : ∀ z, f z ≤ g z) :
    resetReferenceMean l f ≤ resetReferenceMean l g := by
  change (∑ n, resetCountMass l n*referenceMean (fun p => f (n,p))) ≤
    ∑ n, resetCountMass l n*referenceMean (fun p => g (n,p))
  apply Finset.sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (ref_exponential_mono _ _ fun p => h (n,p))
    (reset_count_mass_nonneg l hl n)

theorem reset_reference_const {M : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (l b : ℝ) :
    resetReferenceMean (K := K) (I := I) (O := O) (M := M) l (fun _ => b) = b := by
  change (∑ n, resetCountMass l n * referenceMean (fun _ : GridPoolOrders (K := K) (I := I) (O := O) M => b)) = _
  simp only [ref_mean_const, ← Finset.sum_mul, reset_count_mass_sum, one_mul]

/-- With the reset Poisson count mixed in, the oriented drift sum
has an exponential bound centered at the untruncated mean. -/
theorem reset_oriented_gap_centered_exp {M : ℕ}
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l θ : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hθ : |θ| = 1/τ) (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2) :
    resetReferenceMean (K := K) (I := I) (O := O) l
      (fun z => Real.exp (θ*((∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)-l/d))) ≤
      2*Real.exp (7204*a) := by
  let P := GridPoolOrders (K := K) (I := I) (O := O) M
  let C := Fin (⌊l+l⌋₊+1)
  let F (n : C) (p : P) := Real.exp (θ*((∑ j ∈ Finset.range n.val, (max (poolSlot v j p) 0)^2)-(n.val : ℝ)/d))
  let B (n : C) := Real.exp ((θ/d)*((n.val : ℝ)-l))
  have hF (n : C) (p : P) :
      Real.exp (θ*((∑ j ∈ Finset.range n.val, (max (poolSlot v j p) 0)^2)-l/d)) =
        B n*F n p := by
    dsimp only [B,F]
    rw [← Real.exp_add]
    congr 1
    ring
  have hB (n : C) := Real.exp_nonneg ((θ/d)*((n.val : ℝ)-l))
  have hfixed (n : C) : referenceMean (F n) ≤ Real.exp (7202*a) := by
    have hn := Nat.le_of_lt_succ n.isLt
    exact oriented_gap_centered_exp v a d τ θ hd hτ hsmall hscore hnorm hcenter
      n.val n₀ (hn.trans hK) hn₀ hpop (by omega)
      ((div_le_div_of_nonneg_right (by exact_mod_cast hn) hd.le).trans ha) hθ
  change (∑ n : C, resetCountMass l n * referenceMean
    (fun p : P => Real.exp (θ*((∑ j ∈ Finset.range n.val, (max (poolSlot v j p) 0)^2)-l/d)))) ≤ _
  simp_rw [hF]
  have hpoint (n : C) :
      resetCountMass l n * referenceMean (fun p => B n*F n p) ≤
        Real.exp (7202*a)*(resetCountMass l n*B n) := by
    change resetCountMass l n * referenceMean (B n • F n) ≤ _
    rw [map_smul,smul_eq_mul, ← mul_assoc, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hfixed n)
      (mul_nonneg (reset_count_mass_nonneg l hl.le n) (hB n))
  refine (Finset.sum_le_sum fun n _ => hpoint n).trans ?_
  rw [← Finset.mul_sum]
  have hparam : |θ/d| ≤ 1/6 := by
    rw [abs_div,abs_of_pos hd,hθ]
    rw [div_div]
    apply (div_le_iff₀ (by positivity : 0 < τ*d)).2
    nlinarith only [hdτ]
  have hcount := reset_count_centered_exp l (θ/d) hl.le hparam
  change (∑ n, resetCountMass l n*B n) ≤ _ at hcount
  refine (mul_le_mul_of_nonneg_left hcount (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h : l/(d^2*τ^2) ≤ 2*a := (div_le_iff₀ (by positivity)).2 (by simpa [mul_assoc] using hvariance)
  have he : l*(θ/d)^2 = l/(d^2*τ^2) := by
    rw [← sq_abs (θ/d),abs_div,abs_of_pos hd,hθ]
    field_simp
  linarith only [h,he]

/-- Eighth moment of the centered drift coefficient of the translated
pool, over its zero-time ordering and reset Poisson count. -/
theorem reset_pool_drift_eighth {M : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2) :
    resetReferenceMean (K := K) (I := I) (O := O) l
      (fun z => (d/l*(∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)-1)^8) ≤
      161280*(d/l)^8*Real.exp (7204*a)*τ^8 := by
  let Z := Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M
  let G (z : Z) := (∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)-l/d
  let A := 40320*(d/l)^8*τ^8
  let E (θ : ℝ) (z : Z) := Real.exp (θ*G z)
  have he (θ : ℝ) (hθ : |θ| = 1/τ) :
      resetReferenceMean l (E θ) ≤ 2*Real.exp (7204*a) :=
    reset_oriented_gap_centered_exp v a d τ l θ hd hl hτ hsmall hscore hnorm hcenter
      n₀ hK hn₀ hpop hcap ha hθ hdτ hvariance
  have hp := he (1/τ) (abs_of_nonneg (by positivity))
  have hm := he (-(1/τ)) ((abs_neg _).trans (abs_of_nonneg (by positivity)))
  refine (reset_reference_mono (K := K) (I := I) (O := O) l hl.le _
    (fun z => A*(E (1/τ) z+E (-(1/τ)) z)) ?_).trans ?_
  · intro z
    have hg : d/l*(∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)-1 =
        d/l*G z := by
      dsimp only [G]
      field_simp
      <;> ring
    rw [hg,mul_pow]
    have h := mul_le_mul_of_nonneg_left (eighth_le_two_exp τ (G z) hτ)
      (show 0 ≤ (d/l)^8 by positivity)
    have he' (u : ℝ) : Real.exp (u/τ) = Real.exp ((1/τ)*u) := by congr 1; ring
    rw [he',he', mul_neg, ← neg_mul] at h
    dsimp only [A,E]
    convert h using 1 <;> ring
  · change resetReferenceMean l (A • (E (1/τ)+E (-(1/τ)))) ≤ _
    rw [map_smul,smul_eq_mul,map_add]
    have h := mul_le_mul_of_nonneg_left (add_le_add hp hm) (show 0 ≤ A by dsimp [A]; positivity)
    exact h.trans_eq (by dsimp [A]; ring)

end
end WindowMerge
