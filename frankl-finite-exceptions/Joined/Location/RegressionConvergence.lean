module

public import Joined.Location.RegressionNormal

@[expose] public section

namespace Location

open Filter Finset LastTools
open scoped Topology

variable {α : Type*} [DecidableEq α]

private theorem pos_part_scale : √(2*Real.pi) * phi 0 = 1 := by
  unfold phi
  have hp : 0 < √(2*Real.pi) := by positivity
  norm_num
  field_simp

private theorem score_halfspace_pair {M : Finset α} (k : ℕ) (c : α → ℝ) :
    smean M k (fun X =>
      (if 0 ≤ ∑ x ∈ X, c x then (1:ℝ) else 0) * ∑ x ∈ X, c x) =
      smean M k (fun X => max (∑ x ∈ X, c x) 0) := by
  classical
  apply smean_congr
  intro X _ _
  by_cases h : 0 ≤ (∑ x ∈ X, c x)
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

/-- Quantitative coefficient stability for the halfspace regression.
The estimate compares two positive-part means and uses the conditional
normal bound to control the largest regression coefficient. -/
theorem halfspace_regression_distance (M : Finset α) (k : ℕ)
    (hk₀ : 2 ≤ k) (hk : k+2 ≤ M.card)
    (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1/8) (hB : ∀ z ∈ M, |c z| ≤ B) :
    let γ := √(2*Real.pi)
    let p := (k : ℝ)/M.card
    let H (X : Finset α) := if 0 ≤ ∑ z ∈ X, c z then 1 else 0
    vfac M k * (∑ x ∈ M, (regressionCoeff M k H x-c x)^2) ≤
      (1+1320*γ^2*B)^2+1-2*(vfac M k/p)*(1-6*γ*B) := by
  intro γ p H
  let b := regressionCoeff M k H
  let v := vfac M k
  let T := v*∑ x ∈ M, b x^2
  let s := √T
  have hk₀' : 0 < k := by omega
  have hk' : k < M.card := by omega
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hp : 0 < p := div_pos (by positivity) (by exact_mod_cast (show 0 < M.card by omega))
  have hv : 0 < v := vfac_pos hk₀' hk'
  have hvp : v/p ≤ 1 := by
    have hN : (1:ℝ) < M.card := by exact_mod_cast (show 1 < M.card by omega)
    have hK : (1:ℝ) ≤ k := by exact_mod_cast hk₀'
    rw [div_le_one hp]
    dsimp [v,vfac,p]
    rw [div_mul_eq_div_div, div_le_iff₀ (by linarith : 0 < (M.card:ℝ)-1), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by linarith : 0 < (M.card:ℝ))]
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr hK)]
  have hvp₀ : 0 ≤ v/p := div_nonneg hv.le hp.le
  have hT : 0 ≤ T := mul_nonneg hv.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = T := Real.sq_sqrt hT
  have hb : ∑ x ∈ M, b x = 0 := regression_coeff_centered M k hk₀' hk' H
  have hbB : ∀ x ∈ M, |b x| ≤ γ*(220*B) :=
    fun x hx => threshold_regression_max M k hk₀ hk c hc hvar B hB₀ hB₁ hB x hx
  have hPb := abs_le.mp (score_posPart_sup_error M k hk'.le b hb (γ*(220*B)) (by positivity) hbB)
  have hPc := abs_le.mp (score_posPart_sup_error M k hk'.le c hc B hB₀ hB)
  rw [hvar,Real.sqrt_one,one_mul] at hPc
  have hPair (z : α → ℝ) (hz : ∑ x ∈ M, z x = 0) :
      v * ∑ x ∈ M, b x*z x = (v/p)*γ*smean M k (fun X => H X*∑ x ∈ X, z x) := by
    have h := regression_pairing M k hk₀' hk' H z
    dsimp only at h
    rw [hz,mul_zero,mul_zero,sub_zero] at h
    change γ * _ = p * ∑ x ∈ M, b x*z x at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hp.ne']
    linear_combination (-v)*h
  have hMono : smean M k (fun X => H X*∑ x ∈ X, b x) ≤
      smean M k (fun X => max (∑ x ∈ X, b x) 0) := by
    apply smean_mono
    intro X _ _
    unfold H
    split_ifs <;> simp only [one_mul,zero_mul,le_max_left,le_max_right]
  have hTb : T = (v/p)*γ*smean M k (fun X => H X*∑ x ∈ X, b x) := by
    simpa only [T,sq] using hPair b hb
  have hα : γ*phi 0 = 1 := pos_part_scale
  have hβ : 0 ≤ 1320*γ^2*B := by positivity
  have hupper : T ≤ s+1320*γ^2*B := by
    rw [hTb]
    have hP : smean M k (fun X => max (∑ x ∈ X, b x) 0) ≤ s*phi 0+6*(γ*(220*B)) := by
      change -_ ≤ smean M k _ - s*phi 0 ∧ smean M k _ - s*phi 0 ≤ _ at hPb
      linarith only [hPb.2]
    have h := mul_le_mul_of_nonneg_left (hMono.trans hP) (mul_nonneg hvp₀ hγ.le)
    calc
      _ ≤ _ := h
      _ = (v/p)*(s+1320*γ^2*B) := by
        have he : (v/p)*γ*(s*phi 0+6*(γ*(220*B))) =
            (v/p)*(s*(γ*phi 0)+1320*γ^2*B) := by ring
        rw [he,hα,mul_one]
      _ ≤ _ := mul_le_of_le_one_left (add_nonneg hs hβ) hvp
  have hsupper : s ≤ 1+1320*γ^2*B := by
    by_contra! h
    have hs₁ : 1 ≤ s := by linarith only [h,hβ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₁),hupper,hs₂,h]
  have hTupper : T ≤ (1+1320*γ^2*B)^2 :=
    hs₂ ▸ (sq_le_sq₀ hs (by positivity)).mpr hsupper
  have hLower : (v/p)*(1-6*γ*B) ≤ v*∑ x ∈ M, b x*c x := by
    rw [hPair c hc]
    have hSc := score_halfspace_pair (M := M) k c
    change smean M k (fun X => H X * ∑ x ∈ X, c x) = _ at hSc
    rw [hSc]
    have hu := mul_le_mul_of_nonneg_left
      (show phi 0-6*B ≤ smean M k (fun X => max (∑ x ∈ X, c x) 0) by linarith only [hPc.1])
      (mul_nonneg hvp₀ hγ.le)
    have he : (v/p)*γ*(phi 0-6*B) = (v/p)*(1-6*γ*B) := by
      linear_combination (v/p)*hα
    rwa [he] at hu
  have hE : v * ∑ x ∈ M, (b x-c x)^2 = T - 2*(v*∑ x ∈ M, b x*c x)+1 := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc (2:ℝ), ← mul_sum]
    have hT' : v * (∑ x ∈ M, b x^2) = T := rfl
    have hvC : v * (∑ x ∈ M, c x^2) = 1 := hvar
    rw [mul_add,mul_sub,hT',hvC]
    ring
  change v * (∑ x ∈ M, (b x-c x)^2) ≤ _
  rw [hE]
  linarith only [hTupper,hLower]


/-- Part (a) of Lemma 19.6 in the exact slice variance normalization.
The usual coefficient norm differs by a factor tending to one in dilute
slices. -/
theorem diffuse_regression_convergence_indexed {A : ℕ → Type*} [∀ i, DecidableEq (A i)]
    (M : (i : ℕ) → Finset (A i)) (k : ℕ → ℕ)
    (v : (i : ℕ) → A i → ℝ) (g : (i : ℕ) → Finset (A i) → ℝ) (B : ℕ → ℝ)
    (hp : Tendsto (fun i => (k i : ℝ)/(M i).card) atTop (𝓝 0))
    (hB : Tendsto B atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧ 0 ≤ B i ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ B i) ∧ (∀ X ∈ (M i).powersetCard (k i), g i X ∈ Set.Icc 0 1))
    (hclose : Tendsto (fun i => smean (M i) (k i) (fun X =>
      |g i X - if 0 ≤ ∑ x ∈ X, v i x then 1 else 0|)) atTop (𝓝 0)) :
    Tendsto (fun i => vfac (M i) (k i) *
      (∑ x ∈ M i, (regressionCoeff (M i) (k i) (g i) x-v i x)^2)) atTop (𝓝 0) := by
  let P (i : ℕ) := (k i : ℝ)/(M i).card
  let V (i : ℕ) := vfac (M i) (k i)
  let J (i : ℕ) := (1:ℝ)/(M i).card
  let H (i : ℕ) (X : Finset (A i)) := if 0 ≤ ∑ x ∈ X, v i x then (1:ℝ) else 0
  let γ := √(2*Real.pi)
  have hJ : Tendsto J atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
      (.of_forall fun _ => by dsimp [J]; positivity) ?_
    filter_upwards [hdata] with i hi
    have h : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i from (by have := hi.1; omega))
    exact div_le_div_of_nonneg_right h (by positivity)
  have hRatio : Tendsto (fun i => V i/P i) atTop (𝓝 1) := by
    have hEq : (fun i => V i/P i) =ᶠ[atTop] (fun i => (1-P i)/(1-J i)) := by
      filter_upwards [hdata] with i hi
      have hk₀ : (0:ℝ) < k i := by exact_mod_cast (show 0 < k i by have := hi.1; omega)
      have hN : (1:ℝ) < (M i).card := by
        exact_mod_cast (show 1 < (M i).card by have := hi.1; have := hi.2.1; omega)
      have hN₀ : (0:ℝ) < (M i).card := by linarith
      have hN' : ((M i).card:ℝ)-1 ≠ 0 := by linarith
      have hJ' : 1-J i ≠ 0 := by
        dsimp only [J]
        exact (sub_pos.mpr ((div_lt_one hN₀).2 hN)).ne'
      dsimp [V,P,J,vfac] at *
      field_simp
    refine Tendsto.congr' hEq.symm ?_
    simpa only [P,Pi.div_def,sub_zero,div_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub hp).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub hJ) (by norm_num : 1-0 ≠ (0:ℝ))
  let E (i : ℕ) := (1+1320*γ^2*B i)^2+1-2*(V i/P i)*(1-6*γ*B i)
  let D (i : ℕ) := smean (M i) (k i) (fun X => |g i X-H i X|)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).add (hB.const_mul (1320*γ^2))
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub (hB.const_mul (6*γ))
    have h3 := (hRatio.const_mul 2).mul h2
    convert ((h1.pow 2).add (tendsto_const_nhds (x := (1:ℝ)))).sub h3 using 1
    norm_num
  have hUpper : Tendsto (fun i => 2*(E i+(2*Real.pi)*D i)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hE.add (hclose.const_mul (2*Real.pi))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hdata] with i hi
    have hv := vfac_pos (show 0 < k i by have := hi.1; omega)
      (show k i < (M i).card by have := hi.2.1; omega)
    exact mul_nonneg hv.le (sum_nonneg fun _ _ => sq_nonneg _)
  · filter_upwards [hdata,hB.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with i hi hsmall
    obtain ⟨hk₀,hk,hB₀,hv,hvar,hmax,hg⟩ := hi
    have hR := halfspace_regression_distance (M i) (k i) hk₀ hk (v i) hv hvar
      (B i) hB₀ hsmall.le hmax
    have hS := regression_test_l1_stability (M i) (k i) (by omega) (by omega)
      (g i) (H i) hg (fun X _ => by unfold H; split_ifs <;> norm_num)
    have hV : 0 ≤ V i := (vfac_pos (show 0 < k i by omega) (show k i < (M i).card by omega)).le
    let d (x : A i) := regressionCoeff (M i) (k i) (g i) x - regressionCoeff (M i) (k i) (H i) x
    let f (x : A i) := regressionCoeff (M i) (k i) (H i) x - v i x
    change V i * (∑ x ∈ M i, f x^2) ≤ E i at hR
    change V i * (∑ x ∈ M i, d x^2) ≤ (2*Real.pi)*D i at hS
    calc
      _ ≤ V i * (∑ x ∈ M i, 2*(d x^2+f x^2)) := by
        apply mul_le_mul_of_nonneg_left _ hV
        refine sum_le_sum fun x _ => ?_
        dsimp only [d,f]
        nlinarith only [sq_nonneg
          (regressionCoeff (M i) (k i) (g i) x - regressionCoeff (M i) (k i) (H i) x -
            (regressionCoeff (M i) (k i) (H i) x-v i x))]
      _ = 2*(V i * (∑ x ∈ M i, f x^2)+V i*(∑ x ∈ M i, d x^2)) := by
        rw [← mul_sum,sum_add_distrib]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hR hS) (by norm_num)


theorem diffuse_regression_convergence (M : ℕ → Finset α) (k : ℕ → ℕ)
    (v : ℕ → α → ℝ) (g : ℕ → Finset α → ℝ) (B : ℕ → ℝ)
    (hp : Tendsto (fun i => (k i : ℝ)/(M i).card) atTop (𝓝 0))
    (hB : Tendsto B atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧ 0 ≤ B i ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ B i) ∧ (∀ X ∈ (M i).powersetCard (k i), g i X ∈ Set.Icc 0 1))
    (hclose : Tendsto (fun i => smean (M i) (k i) (fun X =>
      |g i X - if 0 ≤ ∑ x ∈ X, v i x then 1 else 0|)) atTop (𝓝 0)) :
    Tendsto (fun i => vfac (M i) (k i) *
      (∑ x ∈ M i, (regressionCoeff (M i) (k i) (g i) x-v i x)^2)) atTop (𝓝 0) :=
  diffuse_regression_convergence_indexed (A := fun _ => α) M k v g B hp hB hdata hclose

end Location
