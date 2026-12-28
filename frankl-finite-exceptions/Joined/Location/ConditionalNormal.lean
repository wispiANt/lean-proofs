module

public import Joined.Location.ConditionalScore
public import Joined.Location.SliceDistribution

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

noncomputable section

/-- Fixing both exchanged labels costs a constant multiple of the
largest score in the CDF bound. The standard deviation of the conditional
centered score remains uniformly bounded below. -/
theorem exchange_conditioned_normal (M : Finset α) (k : ℕ)
    (hk₀ : 2 ≤ k) (hk : k+2 ≤ M.card) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1/8) (hB : ∀ z ∈ M, |c z| ≤ B)
    {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    let I := (M.erase x).erase y
    ∃ σ : ℝ, 1/3 ≤ σ ∧ ∀ u : ℝ,
      |sprob I (k-1) (fun Z => (∑ z ∈ insert x Z, c z) ≤ u)-Phi (u/σ)| ≤ 200*B := by
  intro I
  let e := exchangeCoefficients M c x y
  let N : ℝ := M.card
  let Δ := ((c x+c y)/(N-2))
  let a := c x-(k-1 : ℕ)*Δ
  have hM : 2 < M.card := by omega
  have hN : 4 ≤ N := by dsimp only [N]; exact_mod_cast (show 4 ≤ M.card by omega)
  have hI : I.card = M.card-2 := exchange_complement_card M hx hy hxy
  have hI' : (I.card : ℝ) = N-2 := by rw [hI,Nat.cast_sub hM.le]; rfl
  have hK : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hK₀ : 2 ≤ (k : ℝ) := by exact_mod_cast hk₀
  have hKN : (k : ℝ)+2 ≤ N := by dsimp only [N]; exact_mod_cast hk
  have hk' : k-1 < I.card := by rw [hI]; omega
  have hk₀' : 0 < k-1 := by omega
  have hcen : ∑ z ∈ I, e z = 0 := exchange_coefficients_centered M c hc hM hx hy hxy
  have hΔ : |Δ| ≤ B := by
    unfold Δ
    rw [abs_div, abs_of_pos (by linarith : 0 < N-2), div_le_iff₀ (by linarith : 0 < N-2)]
    have htri := (abs_add_le (c x) (c y)).trans (add_le_add (hB x hx) (hB y hy))
    nlinarith only [htri, mul_nonneg hB₀ (show 0 ≤ N-4 by linarith)]
  have hcΔ : |c x+c y| ≤ 2*B := by
    linarith only [(abs_add_le (c x) (c y)).trans (add_le_add (hB x hx) (hB y hy))]
  have heB (z : α) (hz : z ∈ I) : |e z| ≤ 2*B := by
    change |c z+Δ| ≤ _
    have hz' := mem_of_mem_erase (mem_of_mem_erase hz)
    linarith only [(abs_add_le _ _).trans (add_le_add (hB z hz') hΔ)]
  have ha : |a| ≤ 3*B := by
    unfold a
    have ht : |((k-1 : ℕ) : ℝ)*Δ| ≤ 2*B := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k-1 : ℕ))]
      unfold Δ
      rw [abs_div, abs_of_pos (by linarith : 0 < N-2), ← mul_div_assoc,
        div_le_iff₀ (by linarith : 0 < N-2), hK]
      have h := mul_le_mul hcΔ (show (k:ℝ)-1 ≤ N-2 by linarith)
        (by linarith : 0 ≤ (k:ℝ)-1) (mul_nonneg (by norm_num) hB₀)
      nlinarith only [h]
    linarith only [(abs_sub _ _).trans (add_le_add (hB x hx) ht)]
  have hV := vfac_pos (show 0 < k by omega) (show k < M.card by omega)
  have hV₁ := vfac_le (show 0 < k by omega) (show k < M.card by omega)
  have hc₂ : (2:ℝ) ≤ ∑ z ∈ M, c z^2 := by
    have hn := sum_nonneg (s := M) (f := fun z => c z^2) fun _ _ => sq_nonneg _
    nlinarith only [hvar, mul_le_mul_of_nonneg_right hV₁ hn]
  have he₂ : (∑ z ∈ M, c z^2)/2 ≤ ∑ z ∈ I, e z^2 := by
    have hEq := exchange_coefficients_energy M c hc hM hx hy hxy
    change _ = (∑ z ∈ M, c z^2)-c x^2-c y^2-(c x+c y)^2/(N-2) at hEq
    change _ ≤ ∑ z ∈ (M.erase x).erase y, (exchangeCoefficients M c x y z)^2
    rw [hEq]
    have hx₂ := (sq_le_sq₀ (abs_nonneg (c x)) hB₀).mpr (hB x hx)
    have hy₂ := (sq_le_sq₀ (abs_nonneg (c y)) hB₀).mpr (hB y hy)
    rw [sq_abs] at hx₂ hy₂
    have hxy₂ := (sq_le_sq₀ (abs_nonneg (c x+c y)) (by positivity)).mpr hcΔ
    rw [sq_abs] at hxy₂
    have hΔ₂ : (c x+c y)^2/(N-2) ≤ 2*B^2 := by
      rw [div_le_iff₀ (by linarith : 0 < N-2)]
      nlinarith only [hxy₂,mul_nonneg (sq_nonneg B) (show 0 ≤ N-4 by linarith)]
    nlinarith only [hc₂,hx₂,hy₂,hΔ₂,
      mul_nonneg (sub_nonneg.mpr hB₁) (show 0 ≤ 1/8+B by positivity)]
  have he₂₀ : 0 < ∑ z ∈ I, e z^2 := by linarith only [he₂,hc₂]
  have hvRatio : vfac M k / 4 ≤ vfac I (k-1) := by
    unfold vfac
    rw [hI',hK,div_div]
    change (k:ℝ)*(N-k)/(N*(N-1)*4) ≤
      ((k:ℝ)-1)*(N-2-((k:ℝ)-1))/((N-2)*(N-2-1))
    have hNum : (k:ℝ)*(N-k)/4 ≤ ((k:ℝ)-1)*(N-2-((k:ℝ)-1)) := by
      have h := mul_le_mul (show (k:ℝ)/2 ≤ (k:ℝ)-1 by linarith)
        (show (N-k)/2 ≤ N-2-((k:ℝ)-1) by linarith)
        (show 0 ≤ (N-k)/2 by linarith) (show 0 ≤ (k:ℝ)-1 by linarith)
      linarith only [h]
    have hDen : (N-2)*(N-2-1) ≤ N*(N-1) := by
      apply mul_le_mul <;> linarith
    rw [← div_div]
    -- Compare the decreased numerator and then the decreased denominator.
    calc
      _ ≤ ((k:ℝ)*(N-k)/4)/(N*(N-1)) := by
        have hh : (k:ℝ)*(N-k)/(N*(N-1))/4 = ((k:ℝ)*(N-k)/4)/(N*(N-1)) := by ring
        exact hh.le
      _ ≤ (((k:ℝ)-1)*(N-2-((k:ℝ)-1)))/(N*(N-1)) :=
        div_le_div_of_nonneg_right hNum (mul_nonneg (by linarith) (by linarith))
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith)) hDen
  let σ := √(vfac I (k-1) * ∑ z ∈ I, e z^2)
  have hP : 0 < vfac I (k-1)*(∑ z ∈ I, e z^2) := mul_pos (vfac_pos hk₀' hk') he₂₀
  have hs : 1/3 ≤ σ := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hP.le]
    have h := mul_le_mul hvRatio he₂ (by linarith only [hc₂]) (vfac_pos hk₀' hk').le
    nlinarith only [h,hvar]
  have hs₀ : 0 < σ := by linarith
  refine ⟨σ,hs,fun u => ?_⟩
  have h := slice_cdf_natural_variance I (k-1) hk₀' hk' e hcen he₂₀ (2*B) a (by positivity) heB u
  change |sprob I (k-1) (fun Z => (∑ z ∈ Z,e z)+a ≤ u)-Phi (u/σ)| ≤ _ at h
  have hEq : sprob I (k-1) (fun Z => (∑ z ∈ insert x Z,c z) ≤ u) =
      sprob I (k-1) (fun Z => (∑ z ∈ Z,e z)+a ≤ u) := by
    unfold sprob
    apply smean_congr
    intro Z hZ hZk
    dsimp only
    simp only [exchange_conditioned_score M c (show Z ⊆ (M.erase x).erase y from hZ), hZk]
    rfl
  rw [hEq]
  apply h.trans
  rw [div_le_iff₀ hs₀]
  nlinarith only [ha,hB₀,mul_le_mul_of_nonneg_left hs (show 0 ≤ 200*B by positivity)]

end
end Location
