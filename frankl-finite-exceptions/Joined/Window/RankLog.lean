module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Joined.Window.Ranks

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

theorem log_one_add_error {x : ℝ} (h : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * |x|^2 := by
  have h' : |(-x)| < 1 := by rw [abs_neg]; linarith
  have he := Real.abs_log_sub_add_sum_range_le h' 1
  have hpos : 0 < 1 - |x| := by linarith
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, zero_add, div_one, sub_neg_eq_add,
    abs_neg, show (1 + 1 : ℕ) = 2 by decide] at he
  have hh : |Real.log (1 + x) - x| ≤ |x|^2 / (1 - |x|) := by
    simpa only [sub_eq_add_neg, add_comm] using he
  refine hh.trans ((div_le_iff₀ hpos).mpr ?_)
  have h₂ : (1 : ℝ) ≤ 2 * (1 - |x|) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg |x|)]

theorem four_log_errors {x y z w : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) (hw : |w| ≤ 1 / 2) :
    |(Real.log (1 + x) + Real.log (1 + y) - Real.log (1 + z) - Real.log (1 + w)) -
      (x + y - z - w)| ≤ 2 * (|x|^2 + |y|^2 + |z|^2 + |w|^2) := by
  have he :
      (Real.log (1 + x) + Real.log (1 + y) - Real.log (1 + z) - Real.log (1 + w)) -
        (x + y - z - w) =
      (Real.log (1 + x) - x) + (Real.log (1 + y) - y) -
        (Real.log (1 + z) - z) - (Real.log (1 + w) - w) := by ring
  rw [he]
  let a := Real.log (1 + x) - x
  let b := Real.log (1 + y) - y
  let c := Real.log (1 + z) - z
  let d := Real.log (1 + w) - w
  change |a + b - c - d| ≤ _
  calc
    _ ≤ |a + b - c| + |d| := abs_sub _ _
    _ ≤ |a + b| + |c| + |d| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
    _ ≤ _ := by
      have ha : |a| ≤ 2 * |x|^2 := log_one_add_error hx
      have hb : |b| ≤ 2 * |y|^2 := log_one_add_error hy
      have hc : |c| ≤ 2 * |z|^2 := log_one_add_error hz
      have hd : |d| ≤ 2 * |w|^2 := log_one_add_error hw
      linarith only [ha, hb, hc, hd]

/-- Local Taylor bound for the logarithm of the adjacent-rank ratio in §21.1.
The four arguments are the inside vacancies, inside selections, outside
selections and outside vacancies. -/
theorem log_adjacent_rank_error (u k g v j : ℝ)
    (hu : 0 < u) (hk : 0 < k) (hg : 0 < g) (hv : 0 < v)
    (h₁ : |j / u| ≤ 1 / 2) (h₂ : |j / g| ≤ 1 / 2)
    (h₃ : |(j + 1) / k| ≤ 1 / 2) (h₄ : |(j + 1) / v| ≤ 1 / 2) :
    |Real.log ((u - j) * (g - j) / ((k + j + 1) * (v + j + 1))) -
      Real.log (u * g / (k * v)) + j * (1 / u + 1 / g + 1 / k + 1 / v) +
      (1 / k + 1 / v)| ≤
        2 * (|j / u|^2 + |j / g|^2 + |(j + 1) / k|^2 + |(j + 1) / v|^2) := by
  let x := -(j / u)
  let y := -(j / g)
  let z := (j + 1) / k
  let w := (j + 1) / v
  have hx : |x| ≤ 1 / 2 := by simpa [x] using h₁
  have hy : |y| ≤ 1 / 2 := by simpa [y] using h₂
  have hz : |z| ≤ 1 / 2 := h₃
  have hw : |w| ≤ 1 / 2 := h₄
  have hxp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hyp : 0 < 1 + y := by linarith [(abs_le.mp hy).1]
  have hzp : 0 < 1 + z := by linarith [(abs_le.mp hz).1]
  have hwp : 0 < 1 + w := by linarith [(abs_le.mp hw).1]
  have hfact :
      (u - j) * (g - j) / ((k + j + 1) * (v + j + 1)) =
        (u * g / (k * v)) * ((1 + x) * (1 + y) / ((1 + z) * (1 + w))) := by
    have eu : u - j = u * (1 + x) := by dsimp [x]; field_simp; ring
    have eg : g - j = g * (1 + y) := by dsimp [y]; field_simp; ring
    have ek : k + j + 1 = k * (1 + z) := by dsimp [z]; field_simp; ring
    have ev : v + j + 1 = v * (1 + w) := by dsimp [w]; field_simp; ring
    rw [eu, eg, ek, ev]
    field_simp
  rw [hfact, Real.log_mul (by positivity)
    (div_pos (mul_pos hxp hyp) (mul_pos hzp hwp)).ne',
    Real.log_div (mul_pos hxp hyp).ne' (mul_pos hzp hwp).ne',
    Real.log_mul hxp.ne' hyp.ne', Real.log_mul hzp.ne' hwp.ne']
  have heq : -(x + y - z - w) = j * (1 / u + 1 / g + 1 / k + 1 / v) +
      (1 / k + 1 / v) := by dsimp [x,y,z,w]; ring
  have h := four_log_errors hx hy hz hw
  change _ ≤ 2 * (|j / u|^2 + |j / g|^2 + |z|^2 + |w|^2)
  rw [← abs_neg (j / u), ← abs_neg (j / g)]
  change _ ≤ 2 * (|x|^2 + |y|^2 + |z|^2 + |w|^2)
  have hf :
      Real.log (u * g / (k * v)) +
        (Real.log (1 + x) + Real.log (1 + y) - (Real.log (1 + z) + Real.log (1 + w))) -
        Real.log (u * g / (k * v)) + j * (1 / u + 1 / g + 1 / k + 1 / v) + (1 / k + 1 / v) =
      (Real.log (1 + x) + Real.log (1 + y) - Real.log (1 + z) - Real.log (1 + w)) -
        (x + y - z - w) := by linarith only [heq]
  rwa [hf]


private theorem discrete_error_bound (F : ℤ → ℝ) (N : ℕ) (B : ℝ) (_hB : 0 ≤ B)
    (h : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N → |F (j + 1) - F j| ≤ B) :
    ∀ j : ℤ, |j| ≤ (N : ℤ) → |F j - F 0| ≤ |(j : ℝ)| * B := by
  have forward (n : ℕ) (hn : n ≤ N) : |F n - F 0| ≤ (n : ℝ) * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n ≤ N := (Nat.le_succ _).trans hn
      have hf := ih hn'
      have he := h n (by omega) (by omega)
      have ht := abs_add_le (F ((n : ℤ) + 1) - F n) (F n - F 0)
      rw [show F ((n : ℤ) + 1) - F n + (F n - F 0) = F ((n : ℤ) + 1) - F 0 by ring] at ht
      push_cast
      linarith only [hf, he, ht]
  have backward (n : ℕ) (hn : n ≤ N) : |F (-(n : ℤ)) - F 0| ≤ (n : ℝ) * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n ≤ N := (Nat.le_succ _).trans hn
      have hf := ih hn'
      have he := h (-(n + 1 : ℤ)) (by omega) (by omega)
      rw [show -(n + 1 : ℤ) + 1 = -(n : ℤ) by ring, abs_sub_comm] at he
      have ht := abs_add_le (F (-(n + 1 : ℤ)) - F (-(n : ℤ))) (F (-(n : ℤ)) - F 0)
      rw [show F (-(n + 1 : ℤ)) - F (-(n : ℤ)) + (F (-(n : ℤ)) - F 0) =
        F (-(n + 1 : ℤ)) - F 0 by ring] at ht
      push_cast
      linarith only [hf, he, ht]
  intro j hj
  let n := j.natAbs
  have hnat : (n : ℤ) = |j| := Int.natCast_natAbs j
  have hn : n ≤ N := by exact_mod_cast hnat.trans_le hj
  by_cases hpos : 0 ≤ j
  · have hJ : (n : ℤ) = j := hnat.trans (abs_of_nonneg hpos)
    rw [← hJ]
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using forward n hn
  · have hJ : -(n : ℤ) = j := by rw [hnat, abs_of_neg (lt_of_not_ge hpos), neg_neg]
    rw [← hJ]
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using backward n hn

/-- A uniform per-step bound sums in both directions about the centre. -/
theorem sum_rank_log_error (f : ℤ → ℝ) (ell A B C : ℝ) (N : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N →
      |f (j + 1) - f j - ell + A * ((j : ℝ) + 1 / 2)| ≤ B + C * (|(j : ℝ)| + 1)^2) :
    ∀ j : ℤ, |j| ≤ (N : ℤ) →
      |f j - f 0 - ell * j + A * (j : ℝ)^2 / 2| ≤
        |(j : ℝ)| * (B + C * (|(j : ℝ)| + 1)^2) := by
  intro j hj
  let F (k : ℤ) := f k - ell * k + A * (k : ℝ)^2 / 2
  let M := j.natAbs
  have hM : (M : ℤ) = |j| := Int.natCast_natAbs j
  have hMr : (M : ℝ) = |(j : ℝ)| := by exact_mod_cast hM
  have hMN : (M : ℤ) ≤ N := hM ▸ hj
  have hE (k : ℤ) (hlo : -(M : ℤ) ≤ k) (hhi : k < M) :
      |F (k + 1) - F k| ≤ B + C * ((M : ℝ) + 1)^2 := by
    have hk : |(k : ℝ)| ≤ M := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi.le⟩
    have he : F (k + 1) - F k = f (k + 1) - f k - ell + A * ((k : ℝ) + 1 / 2) := by
      dsimp [F]
      push_cast
      ring
    rw [he]
    exact (h k (by omega) (by omega)).trans (by gcongr)
  have hBound := discrete_error_bound F M (B + C * ((M : ℝ) + 1)^2) (by positivity)
    hE j hM.ge
  have he : F j - F 0 = f j - f 0 - ell * j + A * (j : ℝ)^2 / 2 := by
    dsimp [F]
    push_cast
    ring
  rwa [he, hMr] at hBound


/-- The telescoped logarithmic expansion for adjacent hypergeometric ratios.
The paper's coefficient (c_*/K) is obtained by comparing the four
reciprocals here to their rates (1/r). -/
theorem log_rank_window (p : ℤ → ℝ) (u k g v d : ℝ) (N : ℕ)
    (hd : 0 < d) (hu : d ≤ u) (hk : d ≤ k) (hg : d ≤ g) (hv : d ≤ v)
    (hN : (N : ℝ) + 1 ≤ d / 2)
    (hp : ∀ j : ℤ, |j| ≤ (N : ℤ) → 0 < p j)
    (hr : ∀ j : ℤ, -(N : ℤ) ≤ j → j < N →
      p (j + 1) / p j =
        (u - (j : ℝ)) * (g - j) / ((k + j + 1) * (v + j + 1))) :
    ∀ j : ℤ, |j| ≤ (N : ℤ) →
      |Real.log (p j / p 0) - Real.log (u * g / (k * v)) * j +
        (1/u + 1/g + 1/k + 1/v) * (j : ℝ)^2 / 2| ≤
        |(j : ℝ)| * (4 / d + 8 / d^2 * (|(j : ℝ)| + 1)^2) := by
  let A := 1/u + 1/g + 1/k + 1/v
  let ell := Real.log (u * g / (k * v))
  have hstep (j : ℤ) (hlo : -(N : ℤ) ≤ j) (hhi : j < N) :
      |Real.log (p (j + 1)) - Real.log (p j) - ell + A * ((j : ℝ) + 1/2)| ≤
        4 / d + 8 / d^2 * (|(j : ℝ)| + 1)^2 := by
    have hj : |(j : ℝ)| ≤ N := by exact_mod_cast (abs_le.mpr ⟨hlo, hhi.le⟩)
    have hj' : |(j : ℝ) + 1| ≤ |(j : ℝ)| + 1 := by simpa using abs_add_le (j : ℝ) 1
    let B := (|(j : ℝ)| + 1) / d
    have hB : B ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
    have hdiv (x y : ℝ) (hx : |x| ≤ |(j : ℝ)| + 1) (hy : d ≤ y) : |x / y| ≤ B := by
      rw [abs_div, abs_of_pos (hd.trans_le hy)]
      exact (div_le_div_of_nonneg_right hx (hd.trans_le hy).le).trans
        (div_le_div_of_nonneg_left (by positivity) hd hy)
    have hdiv₁ := hdiv j u (by linarith) hu
    have hdiv₂ := hdiv j g (by linarith) hg
    have hdiv₃ := hdiv ((j : ℝ) + 1) k hj' hk
    have hdiv₄ := hdiv ((j : ℝ) + 1) v hj' hv
    have hloc := log_adjacent_rank_error u k g v j (hd.trans_le hu) (hd.trans_le hk)
      (hd.trans_le hg) (hd.trans_le hv) (hdiv₁.trans hB) (hdiv₂.trans hB)
      (hdiv₃.trans hB) (hdiv₄.trans hB)
    rw [← hr j hlo hhi] at hloc
    have hp₁ := hp j (abs_le.mpr ⟨hlo, hhi.le⟩)
    have hp₂ := hp (j + 1) (abs_le.mpr ⟨by omega, by omega⟩)
    rw [Real.log_div hp₂.ne' hp₁.ne'] at hloc
    change |Real.log (p (j + 1)) - Real.log (p j) - ell +
      (j : ℝ) * A + (1 / k + 1 / v)| ≤ _ at hloc
    have hterm₁ : 1/k ≤ 1/d := div_le_div_of_nonneg_left zero_le_one hd hk
    have hterm₂ : 1/v ≤ 1/d := div_le_div_of_nonneg_left zero_le_one hd hv
    have hterm₃ : 1/u ≤ 1/d := div_le_div_of_nonneg_left zero_le_one hd hu
    have hterm₄ : 1/g ≤ 1/d := div_le_div_of_nonneg_left zero_le_one hd hg
    have hSum : A ≤ 4/d := by
      calc
        _ ≤ 1/d + 1/d + 1/d + 1/d :=
          add_le_add (add_le_add (add_le_add hterm₃ hterm₄) hterm₁) hterm₂
        _ = _ := by ring
    have hKV : 0 ≤ 1/k + 1/v :=
      add_nonneg (one_div_pos.mpr (hd.trans_le hk)).le (one_div_pos.mpr (hd.trans_le hv)).le
    have hA : 0 ≤ A := by
      unfold A
      exact add_nonneg (add_nonneg (add_nonneg (one_div_pos.mpr (hd.trans_le hu)).le
        (one_div_pos.mpr (hd.trans_le hg)).le) (one_div_pos.mpr (hd.trans_le hk)).le)
        (one_div_pos.mpr (hd.trans_le hv)).le
    have hKV' : 1/k + 1/v ≤ 4/d := by
      calc
        _ ≤ 1/d + 1/d := add_le_add hterm₁ hterm₂
        _ ≤ _ := by
          rw [show 4/d = (1/d + 1/d) + (1/d + 1/d) by ring]
          exact le_add_of_nonneg_right (by positivity)
    have hslope : |A / 2 - (1/k + 1/v)| ≤ 4/d :=
      abs_le.mpr ⟨by linarith only [hA,hKV'], by linarith only [hSum,hA,hKV]⟩
    have hsq {x : ℝ} (hh : |x| ≤ B) : |x|^2 ≤ B^2 := pow_le_pow_left₀ (abs_nonneg x) hh 2
    have hloc' :
        |Real.log (p (j + 1)) - Real.log (p j) - ell + (j : ℝ) * A + (1/k + 1/v)| ≤
          8 * B^2 := by
      linarith only [hloc, hsq hdiv₁, hsq hdiv₂, hsq hdiv₃, hsq hdiv₄]
    have heq :
        Real.log (p (j + 1)) - Real.log (p j) - ell + A * ((j : ℝ) + 1/2) =
        (Real.log (p (j + 1)) - Real.log (p j) - ell + (j : ℝ) * A + (1/k + 1/v)) +
          (A/2 - (1/k + 1/v)) := by ring
    rw [heq]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 8 * B^2 + 4/d := add_le_add hloc' hslope
      _ = _ := by dsimp [B]; ring
  intro j hj
  rw [Real.log_div (hp j hj).ne' (hp 0 (by simp)).ne']
  exact sum_rank_log_error (fun i => Real.log (p i)) ell A (4/d) (8/d^2) N
    (by positivity) (by positivity) hstep j hj

end Window
