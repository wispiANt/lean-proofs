module

public import Mathlib.Tactic
public import Joined.LastTools.SliceNormal
public import Joined.Window.Statements

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

private theorem abs_le_maxAbs {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    |b i| ≤ Window.maxAbs b := by
  unfold Window.maxAbs
  have h : Real.toNNReal |b i| ≤
      Finset.univ.sup (fun j => Real.toNNReal |b j|) :=
    Finset.le_sup (f := fun j => Real.toNNReal |b j|) (Finset.mem_univ i)
  simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h

private theorem sliceProbability_eq {n k : ℕ} (E : Window.Row n → Prop)
    [DecidablePred E] :
    LastTools.sprob (Finset.univ : Window.Row n) k E =
      Window.density (Window.slice n k) E := by
  classical
  rw [LastTools.sprob, LastTools.smean_eq]
  unfold Window.density Window.slice
  rw [Finset.card_powersetCard]
  apply congrArg (fun r : ℝ => r / _)
  let S := (Finset.univ : Window.Row n).powersetCard k
  calc
    _ = ∑ X ∈ S, (if E X then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : E X <;> simp [h]
    _ = _ := Finset.sum_boole E S

private theorem density_congr {Ω : Type*} (S : Finset Ω)
    {E F : Ω → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ X, E X ↔ F X) : Window.density S E = Window.density S F := by
  have he : S.filter E = S.filter F := by
    ext X
    simp only [Finset.mem_filter, h X]
  simp only [Window.density, he]

private theorem cdf_eq (x : ℝ) : LastTools.Phi x = Window.normalCDF x :=
  LastTools.Phi_eq_gaussian x


theorem permutation_bound : Window.Stmt_2_13a := by
  classical
  refine ⟨20, by norm_num, ?_⟩
  intro n k hk b hb hnorm
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hnorm
  have hkn : k < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hhalf : (k : ℝ) / n ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).2
    have hh : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
    linarith
  let s := Real.sqrt ((k : ℝ) / ((n : ℝ) - 1))
  let σ := Real.sqrt (1 - (k : ℝ) / n)
  let ρ := Real.sqrt ((k : ℝ) / n * (1 - (k : ℝ) / n))
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hkR hn1)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (mul_pos (div_pos hkR hn) (by linarith))
  have hs2 : s ^ 2 = (k : ℝ) / ((n : ℝ) - 1) :=
    Real.sq_sqrt (le_of_lt (div_pos hkR hn1))
  have hσ2 : σ ^ 2 = 1 - (k : ℝ) / n := Real.sq_sqrt (by linarith)
  have hρ2 : ρ ^ 2 = (k : ℝ) / n * (1 - (k : ℝ) / n) :=
    Real.sq_sqrt (mul_nonneg (le_of_lt (div_pos hkR hn)) (by linarith))
  let c (i : Fin n) := s * b i
  have hc : ∑ i, c i = 0 := by
    simp only [c, ← Finset.mul_sum, show ∑ i, b i = 0 from hb, mul_zero]
  have hc2 : ∑ i, c i ^ 2 = 1 := by
    simp only [c, mul_pow, ← Finset.mul_sum, hs2]
    rw [div_mul_eq_mul_div]
    exact hnorm
  have hγ : ∀ i ∈ (Finset.univ : Window.Row n), |c i| ≤ s * Window.maxAbs b := by
    intro i _
    simpa only [c, abs_mul, abs_of_pos hs] using
      mul_le_mul_of_nonneg_left (abs_le_maxAbs b i) hs.le
  have hvsq : LastTools.vfac (Finset.univ : Window.Row n) k = (s * σ)^2 := by
    rw [mul_pow, hs2, hσ2]
    simp only [LastTools.vfac, Finset.card_univ, Fintype.card_fin]
    field_simp [hn.ne', hn1.ne']
    <;> ring
  have hvar : Real.sqrt (LastTools.vfac (Finset.univ : Window.Row n) k) = s * σ := by
    rw [hvsq, Real.sqrt_sq (mul_nonneg hs.le hσ.le)]
  have hratio : s ≤ 2 * ρ := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h₁ : (k : ℝ) / ((n : ℝ) - 1) ≤ 2 * ((k : ℝ) / n) := by
      calc
        (k : ℝ) / ((n : ℝ) - 1) ≤ k * (2 / (n : ℝ)) := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hkR.le
          apply (le_div_iff₀ hn).2
          rw [← div_eq_inv_mul, div_le_iff₀ hn1]
          linarith
        _ = 2 * ((k : ℝ) / n) := by ring
    have h₂ : 2 * ((k : ℝ) / n) ≤
        4 * ((k : ℝ) / n * (1 - (k : ℝ) / n)) := by
      nlinarith [mul_nonneg (div_nonneg hkR.le hn.le)
        (show 0 ≤ 1 / 2 - (k : ℝ) / n by linarith)]
    have hh := h₁.trans h₂
    rw [← hs2, ← hρ2] at hh
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith
  intro x
  change |Window.density (Window.slice n k) (fun X => Window.score b X ≤ x) -
      Window.normalCDF (x / σ)| ≤ 20 * Window.maxAbs b
  have h := LastTools.slice_kolmogorov (M := (Finset.univ : Window.Row n))
    hk0 (by simpa using hkn) hc hc2 hγ (x / σ)
  rw [sliceProbability_eq, cdf_eq, hvar] at h
  have hevent : Window.density (Window.slice n k)
        (fun X => ∑ i ∈ X, c i ≤ s * σ * (x / σ)) =
      Window.density (Window.slice n k) (fun X => Window.score b X ≤ x) := by
    apply density_congr
    intro X
    simp only [c, ← Finset.mul_sum, Window.score]
    rw [mul_assoc, mul_div_cancel₀ _ hσ.ne', mul_le_mul_iff_right₀ hs]
  rw [hevent] at h
  apply h.trans
  simp only [Finset.card_univ, Fintype.card_fin]
  change 10 * (s * Window.maxAbs b) / ρ ≤ _
  apply (div_le_iff₀ hρ).2
  have hmax : 0 ≤ Window.maxAbs b := NNReal.coe_nonneg _
  have := mul_le_mul_of_nonneg_right hratio hmax
  linarith

private theorem maxAbs_le {n : ℕ} {b : Fin n → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ j, |b j| ≤ A) : Window.maxAbs b ≤ A := by
  unfold Window.maxAbs
  rw [← Real.coe_toNNReal A hA, NNReal.coe_le_coe]
  exact Finset.sup_le_iff.mpr fun j _ => Real.toNNReal_mono (hb j)

private theorem normal_dilate {u : ℝ} (hu₀ : 1 / 2 ≤ u) (hu₁ : u ≤ 2) (x : ℝ) :
    |Window.normalCDF (u * x) - Window.normalCDF x| ≤ 2 * |u - 1| := by
  have hphi (t : ℝ) : |t| * LastTools.phi t ≤ 1 := by
    have hm : |t| ≤ Real.exp (t ^ 2 / 2) := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      linarith [sq_nonneg (|t| - 1), Real.add_one_le_exp (t ^ 2 / 2)]
    have hφ0 : LastTools.phi 0 ≤ 1 := by linarith [LastTools.phi_zero_lt]
    calc
      |t| * LastTools.phi t ≤ Real.exp (t ^ 2 / 2) * LastTools.phi t :=
        mul_le_mul_of_nonneg_right hm (LastTools.phi_pos t).le
      _ = LastTools.phi 0 := by
        simp only [LastTools.phi, zero_pow (by decide : 2 ≠ 0), neg_zero,
          zero_div, Real.exp_zero]
        rw [← mul_div_assoc, ← Real.exp_add, show t ^ 2 / 2 + -(t ^ 2) / 2 = 0 by ring,
          Real.exp_zero]
      _ ≤ 1 := hφ0
  have hd (v : ℝ) : HasDerivAt (fun w : ℝ => LastTools.Phi (w * x))
      (LastTools.phi (v * x) * x) v :=
    by simpa only [Function.comp_def, id_eq, one_mul] using
      (LastTools.hasDerivAt_Phi (v * x)).comp v ((hasDerivAt_id v).mul_const x)
  have hbound (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ‖LastTools.phi (v * x) * x‖ ≤ 2 := by
    have hv₀ : 0 ≤ v := by linarith [hv.1]
    have hh := hphi (v * x)
    rw [abs_mul, abs_of_nonneg hv₀] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (LastTools.phi_pos _)]
    nlinarith [mul_nonneg (show 0 ≤ v - 1 / 2 from sub_nonneg.mpr hv.1)
      (mul_nonneg (abs_nonneg x) (LastTools.phi_pos (v * x)).le)]
  simpa only [Real.norm_eq_abs, one_mul, cdf_eq] using
    (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hd v).hasDerivWithinAt) hbound
      (show (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 by norm_num) ⟨hu₀, hu₁⟩

open Filter
open scoped Topology


theorem small_bits_clt : Window.Stmt_2_13c := by
  classical
  intro n k b hnk henergy hmax
  obtain ⟨C, hC, hnormal⟩ := permutation_bound
  let P (i : ℕ) := (k i : ℝ) / n i * ∑ j, (b i j)^2
  let Q (i : ℕ) := (k i : ℝ) * (∑ j, (b i j)^2) / ((n i : ℝ) - 1)
  let m (i : ℕ) := Window.maxAbs (b i)
  have hkpos : ∀ᶠ i in atTop, 0 < k i := by
    filter_upwards [henergy.eventually_const_lt (by norm_num : (0 : ℝ) < 1)] with i hi
    by_contra! h
    have hk : k i = 0 := by omega
    simp [hk] at hi
  have hQcmp : ∀ᶠ i in atTop, P i ≤ Q i ∧ Q i ≤ P i + 2 * (m i)^2 := by
    filter_upwards [hkpos] with i hki
    have hnki := (hnk i).1
    have hn₂ : (2 : ℝ) ≤ n i := by exact_mod_cast (show 2 ≤ n i by omega)
    have hn : (0 : ℝ) < n i := by linarith
    have hn₁ : (0 : ℝ) < (n i : ℝ) - 1 := by linarith
    have hk₀ : (0 : ℝ) ≤ k i := by positivity
    have hk₁ : (k i : ℝ) ≤ n i := by exact_mod_cast (show k i ≤ n i by omega)
    have hP₀ : 0 ≤ P i := by
      dsimp [P]
      positivity
    have hPb : P i ≤ (n i : ℝ) * (m i)^2 := by
      calc
        P i ≤ ∑ j, (b i j)^2 := by
          exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
            ((div_le_one hn).2 hk₁)
        _ ≤ ∑ _j : Fin (n i), (m i)^2 := by
          apply sum_le_sum
          intro j _
          have hj : |b i j| ≤ m i := abs_le_maxAbs (b i) j
          nlinarith [sq_abs (b i j), abs_nonneg (b i j)]
        _ = _ := by simp [nsmul_eq_mul]
    have hdiff : Q i = P i + P i / ((n i : ℝ) - 1) := by
      dsimp [P, Q]
      field_simp [hn.ne', hn₁.ne']
      <;> ring
    rw [hdiff]
    refine ⟨le_add_of_nonneg_right (div_nonneg hP₀ hn₁.le), add_le_add_right ?_ _⟩
    apply (div_le_iff₀ hn₁).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₂) (sq_nonneg (m i))]
  have hupper : Tendsto (fun i => P i + 2 * (m i)^2) atTop (𝓝 1) := by
    simpa using henergy.add (tendsto_const_nhds.mul (hmax.pow 2) :
      Tendsto (fun i => 2 * (m i)^2) atTop (𝓝 (2 * (0 : ℝ)^2)))
  have hQ : Tendsto Q atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' henergy hupper
      (hQcmp.mono fun _ h => h.1) (hQcmp.mono fun _ h => h.2)
  let s (i : ℕ) := Real.sqrt (Q i)
  let u (i : ℕ) := (s i)⁻¹
  have hs : Tendsto s atTop (𝓝 1) := by simpa [s] using hQ.sqrt
  have hu : Tendsto u atTop (𝓝 1) := by simpa [u] using hs.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmajor : Tendsto (fun i => C * (m i * u i) + 2 * |u i - 1|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hmax.mul hu)).add
      (tendsto_const_nhds.mul ((hu.sub tendsto_const_nhds).abs) :
        Tendsto (fun i => (2 : ℝ) * |u i - 1|) atTop (𝓝 (2 * |(1 : ℝ) - 1|)))
  intro ε hε
  filter_upwards [hkpos, hQ.eventually_const_lt (by norm_num : (0 : ℝ) < 1),
    hu.eventually_const_lt (by norm_num : (1/2 : ℝ) < 1),
    hu.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    hmajor.eventually_lt_const hε] with i hki hQi hu₀ hu₁ herr
  let c (j : Fin (n i)) := u i * b i j
  have hi : 0 < s i := Real.sqrt_pos.2 hQi
  have hu_i : 0 < u i := inv_pos.mpr hi
  have hc : Window.Centered c := by
    unfold Window.Centered
    simp only [c, ← mul_sum, show ∑ j, b i j = 0 from (hnk i).2, mul_zero]
  have hc2 : (k i : ℝ) * (∑ j, (c j)^2) / ((n i : ℝ) - 1) = 1 := by
    have hs2 : s i ^ 2 = Q i := Real.sq_sqrt hQi.le
    simp only [c, mul_pow, ← mul_sum]
    calc
      (k i : ℝ) * (u i ^ 2 * ∑ j, (b i j)^2) / ((n i : ℝ) - 1) =
          (u i)^2 * Q i := by dsimp [Q]; ring
      _ = 1 := by rw [← hs2]; simp [u, inv_pow, hi.ne']
  have hmc : Window.maxAbs c ≤ m i * u i := by
    apply maxAbs_le (mul_nonneg (NNReal.coe_nonneg _) hu_i.le)
    intro j
    change |u i * b i j| ≤ m i * u i
    rw [abs_mul, abs_of_pos hu_i, mul_comm (m i)]
    exact mul_le_mul_of_nonneg_left (abs_le_maxAbs (b i) j) hu_i.le
  intro x
  let σ := Real.sqrt (1 - (k i : ℝ) / (n i))
  have h := hnormal (n i) (k i) (hnk i).1 c hc hc2 (u i * x)
  change |Window.density (Window.slice (n i) (k i)) (fun X => Window.score c X ≤ u i * x) -
    Window.normalCDF (u i * x / σ)| ≤ C * Window.maxAbs c at h
  have he : Window.density (Window.slice (n i) (k i)) (fun X => Window.score c X ≤ u i * x) =
      Window.density (Window.slice (n i) (k i)) (fun X => Window.score (b i) X ≤ x) := by
    apply density_congr
    intro X
    simp only [Window.score, c, ← mul_sum, mul_le_mul_iff_right₀ hu_i]
  rw [he, mul_div_assoc] at h
  let F := Window.density (Window.slice (n i) (k i)) (fun X => Window.score (b i) X ≤ x)
  change |F - Window.normalCDF (x / σ)| ≤ ε
  calc
    _ ≤ |F - Window.normalCDF (u i * (x / σ))| +
        |Window.normalCDF (u i * (x / σ)) - Window.normalCDF (x / σ)| := by
      convert abs_add_le (F - Window.normalCDF (u i * (x / σ)))
        (Window.normalCDF (u i * (x / σ)) - Window.normalCDF (x / σ)) using 2 <;> ring
    _ ≤ C * (m i * u i) + 2 * |u i - 1| :=
      add_le_add (h.trans (mul_le_mul_of_nonneg_left hmc hC.le))
        (normal_dilate hu₀.le hu₁.le (x / σ))
    _ ≤ ε := herr.le

end WindowCompare
