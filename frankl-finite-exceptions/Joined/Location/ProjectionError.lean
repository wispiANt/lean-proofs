module

public import Joined.Location.ConditionalNormal
public import Joined.Location.ProjectionMoments
public import Joined.Location.SteinSlice

@[expose] public section

namespace Location

open Filter Finset LastTools
open scoped Topology

variable {α : Type*} [DecidableEq α]

noncomputable section

/-- The uniform positive-part error for a score with variance one.
The cubic moment is multiplied by the largest coefficient, from the
conditional normal crossing and oddness estimates. -/
theorem slice_posPart_sharp_error (M : Finset α) (k : ℕ)
    (hk₀ : 2 ≤ k) (hk : k+2 ≤ M.card) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1/8) (hB : ∀ z ∈ M, |c z| ≤ B) :
    |smean M k (fun X => max (∑ x ∈ X, c x) 0) - phi 0| ≤
      24*steinCurvature * (vfac M k * ∑ x ∈ M, |c x|^4) +
      6000*B * (vfac M k * ∑ x ∈ M, |c x|^3) + 1/(M.card : ℝ) := by
  have hk₀' : 0 < k := by omega
  have hk' : k < M.card := by omega
  have hCond (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M.erase x) :=
    exchange_conditioned_normal M k hk₀ hk c hc hvar B hB₀ hB₁ hB hx
      (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
  have h₁ (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M.erase x) :
      smean ((M.erase x).erase y) (k-1) (fun Z =>
        if |sumScore c (insert x Z)| ≤ |c x-c y| then (1:ℝ) else 0) ≤ 500*B := by
    obtain ⟨σ,hσ,hCDF⟩ := hCond x hx y hy
    have hs : 0 < σ := by linarith
    have h := slice_cdf_small_interval ((M.erase x).erase y) (k-1)
      (fun Z => sumScore c (insert x Z)) σ (200*B) |c x-c y| hs (abs_nonneg _) hCDF
    have hg : |c x-c y| ≤ 2*B := by
      linarith only [(abs_sub (c x) (c y)).trans (add_le_add (hB x hx) (hB y (mem_of_mem_erase hy)))]
    have hdiv : 2*|c x-c y| / σ ≤ 12*B := by
      rw [div_le_iff₀ hs]
      nlinarith only [hg, mul_le_mul_of_nonneg_left hσ (show 0 ≤ 12*B by positivity)]
    exact h.trans (by linarith only [hdiv,hB₀])
  have h₂ (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M.erase x) :
      |smean ((M.erase x).erase y) (k-1) (fun Z => posSteinSecond (sumScore c (insert x Z)))| ≤
        500*B := by
    obtain ⟨σ,_,hCDF⟩ := hCond x hx y hy
    exact (slice_odd_stein_bound ((M.erase x).erase y) (k-1)
      (fun Z => sumScore c (insert x Z)) σ (200*B) (by positivity) hCDF).trans
      (by linarith only [hB₀])
  have hErr := slice_posPart_conditional_error M k hk₀' hk' c hc hvar (500*B)
    (by positivity) h₁ h₂
  dsimp only at hErr
  refine hErr.trans ?_
  rw [add_div, mul_div_assoc, mul_div_assoc]
  have h₃ := slice_exchange_moment_bound M k hk₀' hk' c 3
  have h₄ := slice_exchange_moment_bound M k hk₀' hk' c 4
  norm_num at h₃ h₄
  have hκ := steinCurvature_nonneg
  have hp := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hκ)
  have hq := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 3*(500*B))
  linarith only [hp,hq]


/-- The three positive-part errors in the projection argument share
this bound, uniformly over cell-constant unit directions. -/
theorem projection_perturbed_error (M : Finset α) (k : ℕ)
    (hk₀ : 2 ≤ k) (hk : k+2 ≤ M.card) (v w : α → ℝ)
    (hv : ∑ x ∈ M, v x = 0) (hw : ∑ x ∈ M, w x = 0)
    (hvw : ∑ x ∈ M, v x*w x = 0)
    (hv₂ : vfac M k * ∑ x ∈ M, v x^2 = 1)
    (hw₂ : vfac M k * ∑ x ∈ M, w x^2 ≤ 1)
    (b t D : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (ht : |t| ≤ √b) (hD : 0 ≤ D)
    (hsmall : (1+D)*√b ≤ 1/8)
    (hvB : ∀ x ∈ M, |v x| ≤ b) (hwB : ∀ x ∈ M, |w x| ≤ D) :
    |smean M k (fun X => max (∑ x ∈ X, (v x+t*w x)) 0) -
      √(vfac M k * ∑ x ∈ M, (v x+t*w x)^2) * phi 0| ≤
      2*(192*steinCurvature*(1+D^2)*b^2 +
        24000*(1+D)^2*(b*√b) + 1/(M.card : ℝ)) := by
  let u : α → ℝ := fun x => v x+t*w x
  let σ := √(vfac M k * ∑ x ∈ M, u x^2)
  let c (x : α) := u x/σ
  let B := (1+D)*√b
  have hV := vfac_pos (show 0 < k by omega) (show k < M.card by omega)
  have hW₀ : 0 ≤ vfac M k * ∑ x ∈ M, w x^2 :=
    mul_nonneg hV.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hW : ∑ x ∈ M, w x^2 ≤ ∑ x ∈ M, v x^2 := by
    rw [← hv₂] at hw₂
    exact le_of_mul_le_mul_left hw₂ hV
  have hσ₂ : vfac M k * ∑ x ∈ M, u x^2 = 1+t^2*(vfac M k*∑ x ∈ M, w x^2) := by
    calc
      _ = vfac M k * ((∑ x ∈ M, v x^2)+(2*t)*(∑ x ∈ M, v x*w x)+t^2*(∑ x ∈ M, w x^2)) := by
        congr 1
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by dsimp [u]; ring
      _ = _ := by rw [hvw,mul_zero,add_zero,mul_add,hv₂]; ring
  have hf₂ : 0 < vfac M k * ∑ x ∈ M, u x^2 := by rw [hσ₂]; positivity
  have hσ : 0 < σ := Real.sqrt_pos.mpr hf₂
  have hσsq : σ^2 = vfac M k * ∑ x ∈ M, u x^2 := Real.sq_sqrt hf₂.le
  have ht₂ : t^2 ≤ b := by
    have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr ht
    rwa [sq_abs,Real.sq_sqrt hb] at h
  have hσlo : 1 ≤ σ := by
    apply (sq_le_sq₀ zero_le_one hσ.le).mp
    rw [one_pow,hσsq,hσ₂]
    linarith only [mul_nonneg (sq_nonneg t) hW₀]
  have hσhi : σ ≤ 2 := by
    apply (sq_le_sq₀ hσ.le (by norm_num)).mp
    rw [hσsq,hσ₂]
    nlinarith only [ht₂,hb₁,mul_le_of_le_one_right (sq_nonneg t) hw₂]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : ∑ x ∈ M, c x = 0 := by
    simp only [c, u, ← sum_div, sum_add_distrib, ← mul_sum, hv, hw, mul_zero, add_zero, zero_div]
  have hc₂ : vfac M k * ∑ x ∈ M, c x^2 = 1 := by
    simp only [c, div_pow, ← sum_div, ← mul_div_assoc, ← hσsq, div_self (pow_ne_zero _ hσ.ne')]
  have hbR : b ≤ √b := by
    apply (sq_le_sq₀ hb (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hb]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb₁)]
  have hcB (x) (hx : x ∈ M) : |c x| ≤ B := by
    dsimp only [c,u]
    rw [abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
    have hT := mul_le_mul ht (hwB x hx) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hS := mul_le_mul_of_nonneg_left hσlo hB
    have h := abs_add_le (v x) (t*w x)
    rw [abs_mul] at h
    dsimp only [B] at hS ⊢
    linarith only [h,hS,hT,hbR,hvB x hx]
  have hp (j : ℕ) : vfac M k * (∑ x ∈ M, |c x|^j) ≤ vfac M k * (∑ x ∈ M, |u x|^j) := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hV.le
    dsimp only [c]
    rw [abs_div,abs_of_pos hσ]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_self (abs_nonneg (u x)) hσlo) _
  have hm := projection_perturbation_moments M v w b t D hb ht hD hvB hwB hW hb₁
  have hm₃ := mul_le_mul_of_nonneg_left hm.1 hV.le
  have hm₄ := mul_le_mul_of_nonneg_left hm.2 hV.le
  have he₃ : vfac M k * (∑ x ∈ M, |c x|^3) ≤ 4*(1+D)*b := (hp 3).trans (by
    change vfac M k * _ ≤ _
    convert hm₃ using 1
    rw [mul_left_comm, hv₂,mul_one])
  have he₄ : vfac M k * (∑ x ∈ M, |c x|^4) ≤ 8*(1+D^2)*b^2 := (hp 4).trans (by
    have ha (x : α) : |u x|^4 = (u x)^4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    simp_rw [ha]
    convert hm₄ using 1
    rw [mul_left_comm,hv₂,mul_one])
  have hE := slice_posPart_sharp_error M k hk₀ hk c hc hc₂ B hB hsmall hcB
  have hmean : smean M k (fun X => max (∑ x ∈ X, u x) 0) =
      σ*smean M k (fun X => max (∑ x ∈ X, c x) 0) := by
    rw [← smean_mul_left]
    apply smean_congr
    intro X _ _
    rw [mul_max_of_nonneg _ _ hσ.le, mul_zero]
    simp only [c, ← sum_div,mul_div_cancel₀ _ hσ.ne']
  change |smean M k (fun X => max (∑ x ∈ X, u x) 0)-σ*phi 0| ≤ _
  rw [hmean, ← mul_sub,abs_mul,abs_of_pos hσ]
  have hκ := steinCurvature_nonneg
  have hCut : |smean M k (fun X => max (∑ x ∈ X, c x) 0) - phi 0| ≤
      192*steinCurvature*(1+D^2)*b^2 + 24000*(1+D)^2*(b*√b) + 1/(M.card : ℝ) := by
    refine hE.trans ?_
    have h3 := mul_le_mul_of_nonneg_left he₃ (by positivity : 0 ≤ 6000*B)
    have h4 := mul_le_mul_of_nonneg_left he₄ (by positivity : 0 ≤ 24*steinCurvature)
    dsimp only [B] at h3
    linarith only [h3,h4]
  exact mul_le_mul hσhi hCut (abs_nonneg _) (by norm_num)


/-- Section 19.3 for directions bounded on the scale supplied by a fixed
cell partition. The sequence uses scores of exact variance one. -/
theorem bounded_direction_projection_littleO_indexed {A : ℕ → Type*} [∀ i, DecidableEq (A i)] (M : (i : ℕ) → Finset (A i)) (k : ℕ → ℕ)
    (v : (i : ℕ) → A i → ℝ) (b : ℕ → ℝ) (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/(M i).card ≤ C*(b i)^2) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : A i → ℝ,
      (∑ x ∈ M i, w x) = 0 → (∀ x ∈ M i, |w x| ≤ D) →
      (∑ x ∈ M i, v i x*w x) = 0 → vfac (M i) (k i) * ∑ x ∈ M i, w x^2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i := by
  let eligible (i : ℕ) (w : A i → ℝ) :=
    (∑ x ∈ M i, w x) = 0 ∧ (∀ x ∈ M i, |w x| ≤ D)
  have hh := halfspace_slice_projection_littleO_indexed M k v b eligible
    (hdata.mono fun _ h => h.1) (hdata.mono fun _ h => h.2.2.2.2.1)
    (fun γ ε hγ hε => ?_)
  · intro e he
    filter_upwards [hh e he] with i hi w hw hwB hvw hw₂
    exact hi w ⟨hw,hwB⟩ hvw hw₂
  · let A : ℝ := 1+γ^2
    let b' (i : ℕ) := A*b i
    have hA : 1 ≤ A := by dsimp [A]; nlinarith only [sq_nonneg γ]
    have hb' : Tendsto b' atTop (𝓝 0) := by simpa only [mul_zero] using hb.const_mul A
    have hr : Tendsto (fun i => √(b' i)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hb'.sqrt
    let F (i : ℕ) := 2*(192*steinCurvature*(1+D^2)*A^2*b i +
      24000*(1+D)^2*A*√(b' i)+C*b i)
    have hF : Tendsto F atTop (𝓝 0) := by
      have h₁ := hb.const_mul (192*steinCurvature*(1+D^2)*A^2)
      have h₂ := hr.const_mul (24000*(1+D)^2*A)
      have h₃ := hb.const_mul C
      simpa only [F,mul_zero,add_zero] using ((h₁.add h₂).add h₃).const_mul 2
    have hsmall := (hr.const_mul (1+D)).eventually_lt_const
      (by simp only [mul_zero]; norm_num : (1+D)*0 < 1/8)
    filter_upwards [hdata, hb'.eventually_lt_const zero_lt_one,
      hsmall, hF.eventually_lt_const hε] with i hi hi' hismall hFi w hw hvw hw₂ t ht
    have hb₀ := hi.1.le
    have hwc := hw.1
    have hwb := hw.2
    have hvB (x) (hx : x ∈ M i) : |v i x| ≤ b' i :=
      (hi.2.2.2.2.2.1 x hx).trans (le_mul_of_one_le_left hb₀ hA)
    have hb'₀ : 0 ≤ b' i := mul_nonneg (zero_le_one.trans hA) hb₀
    have ht' : |t| ≤ √(b' i) := by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · simpa only [abs_zero] using Real.sqrt_nonneg (b' i)
      · rw [abs_of_nonneg (by positivity)]
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, Real.sq_sqrt hb₀, Real.sq_sqrt hb'₀]
        dsimp only [b',A]
        nlinarith only [hb₀]
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, Real.sq_sqrt hb₀, Real.sq_sqrt hb'₀]
        dsimp only [b',A]
        nlinarith only [hb₀]
    have h := projection_perturbed_error (M i) (k i) hi.2.1 hi.2.2.1
      (v i) w hi.2.2.2.1 hwc hvw hi.2.2.2.2.1 hw₂
      (b' i) t D hb'₀ hi'.le ht' hD hismall.le hvB hwb
    refine h.trans ((show _ ≤ F i*b i from ?_).trans (mul_le_mul_of_nonneg_right hFi.le hb₀))
    have hE := hi.2.2.2.2.2.2
    dsimp only [F,b'] at *
    rw [mul_pow]
    nlinarith only [hE]

theorem bounded_direction_projection_littleO (M : ℕ → Finset α) (k : ℕ → ℕ)
    (v : ℕ → α → ℝ) (b : ℕ → ℝ) (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/(M i).card ≤ C*(b i)^2) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : α → ℝ,
      (∑ x ∈ M i, w x) = 0 → (∀ x ∈ M i, |w x| ≤ D) →
      (∑ x ∈ M i, v i x*w x) = 0 → vfac (M i) (k i) * ∑ x ∈ M i, w x^2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i :=
  bounded_direction_projection_littleO_indexed (A := fun _ => α) M k v b D C hD hC hb hdata


end
end Location
