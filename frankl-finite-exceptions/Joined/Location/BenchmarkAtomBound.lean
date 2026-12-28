module

public import Joined.Location.BenchmarkLogAtom
public import Joined.Location.BenchmarkSummation

@[expose] public section

namespace Location

/-- A single moving cell in the central window pays O(R⁴/σ^2), even if
its mean is much larger than the smallest of the four cell means. -/
theorem benchmark_cell_error_bound (k : ℕ) (a z σ R : ℝ)
    (hσ : 0 < σ) (hR : 1 ≤ R) (ha : σ^2 ≤ a)
    (hz : |z| ≤ σ*R) (hsmall : R ≤ σ/2) (hk : (k : ℝ) = a+z) :
    |z/a| ≤ 1/2 ∧ stirlingCellError k a z ≤ 6 * R^4 / σ^2 := by
  have ha₀ : 0 < a := (sq_pos_of_pos hσ).trans_le ha
  have hK : σ^2 / 2 ≤ (k : ℝ) := by
    rw [hk]
    nlinarith only [(abs_le.mp hz).1, ha, mul_le_mul_of_nonneg_left hsmall hσ.le]
  have hKu : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hK
  have hR₀ : 0 ≤ R := by linarith
  have hu : |z/a| ≤ R/σ := by
    rw [abs_div, abs_of_pos ha₀]
    calc
      _ ≤ (σ*R)/a := div_le_div_of_nonneg_right hz ha₀.le
      _ ≤ (σ*R)/σ^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) ha
      _ = _ := by field_simp
  have hu₁ : |z/a| ≤ 1/2 := hu.trans ((div_le_iff₀ hσ).2 (by linarith only [hsmall]))
  refine ⟨hu₁, ?_⟩
  have hquartic : a * |z / a|^4 ≤ R^4 / σ^2 := by
    rw [abs_div, abs_of_pos ha₀, div_pow]
    calc
      a * (|z|^4/a^4) = |z|^4/a^3 := by field_simp
      _ ≤ (σ*R)^4/(σ^2)^3 :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 4) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (sq_nonneg σ) ha 3))
      _ = _ := by field_simp
  have hquad : |z / a|^2 ≤ R^4 / σ^2 := by
    calc
      _ ≤ (R / σ)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      _ ≤ R^4 / σ^2 := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr
          ((sq_le_sq₀ zero_le_one hR₀).2 hR))]
  have hstir : 1 / (12 * (k : ℝ)) ≤ R^4 / σ^2 := by
    calc
      _ ≤ 1/σ^2 := div_le_div_of_nonneg_left one_pos.le (by positivity) (by linarith only [hK, sq_nonneg σ])
      _ ≤ _ := div_le_div_of_nonneg_right (by
        simpa using pow_le_pow_left₀ zero_le_one hR 4) (sq_nonneg _)
  rw [show stirlingCellError k a z = 1 / (12 * (k : ℝ)) + 4 * a * |z / a|^4 + |z / a|^2 by
    norm_num [stirlingCellError]]
  calc
    _ ≤ R^4 / σ^2 + 4 * (R^4 / σ^2) + R^4 / σ^2 := by
      rw [mul_assoc]
      exact add_le_add (add_le_add hstir (mul_le_mul_of_nonneg_left hquartic (by norm_num))) hquad
    _ = _ := by ring

/-- The bounded-log expansion gives a scaled atom comparison on one lattice
cell. The Gaussian factor is bounded by 1 when estimating the error. -/
theorem benchmark_scaled_atom_from_log (w σ κ y E : ℝ) (hw : 0 < w) (hσ : 0 < σ)
    (herr : |Real.log w -
      (-Real.log (2*Real.pi*σ^2)/2 - y^2/2 + κ*(y^3-3*y))| ≤ E)
    (hsmall : |κ*(y^3-3*y)| + E ≤ 1) :
    |Real.sqrt (2*Real.pi) * w - (1/σ) * benchmarkIntegrand κ y| ≤
      ((|κ*(y^3-3*y)| + E)^2+E)/σ := by
  let C := Real.sqrt (2*Real.pi)
  let g := Real.exp (-y^2/2) / (C*σ)
  let t := κ*(y^3-3*y)
  have hC : 0 < C := by dsimp [C]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hCL : Real.log C = Real.log (2*Real.pi)/2 := Real.log_sqrt (by positivity)
  have hLg : Real.log g = -Real.log (2*Real.pi*σ^2)/2-y^2/2 := by
    dsimp [g]
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hC hσ).ne', Real.log_mul hC.ne' hσ.ne',
      hCL, Real.log_mul (by positivity : (2*Real.pi : ℝ) ≠ 0) (sq_pos_of_pos hσ).ne',
      Real.log_pow, Real.log_exp]
    ring
  have hE : |Real.log w - Real.log g - t| ≤ E := by
    rw [hLg, show Real.log w - (-Real.log (2*Real.pi*σ^2)/2 - y^2/2) - t =
      Real.log w - (-Real.log (2*Real.pi*σ^2)/2 - y^2/2 + t) by ring]
    exact herr
  have hRel := benchmark_relative_atom_remainder hw hg hE hsmall
  have hprod : C*g = Real.exp (-y^2/2)/σ := by dsimp [g]; field_simp
  have heq : C*g * (w/g - (1+t)) = C*w - (1/σ)*benchmarkIntegrand κ y := by
    rw [mul_sub, show C * g * (w/g) = C*w by field_simp]
    rw [hprod]
    dsimp [benchmarkIntegrand, t]
    ring
  have he : Real.exp (-y^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg y])
  change |C*w - (1/σ)*benchmarkIntegrand κ y| ≤ _
  rw [← heq, abs_mul, abs_of_pos (mul_pos hC hg)]
  calc
    _ ≤ C*g * ((|t|+E)^2+E) := mul_le_mul_of_nonneg_left hRel (mul_nonneg hC.le hg.le)
    _ ≤ (1/σ) * ((|t|+E)^2+E) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) ((abs_nonneg _).trans hE))
      rw [hprod]
      exact div_le_div_of_nonneg_right he hσ.le
    _ = _ := by dsimp [t]; ring


/-- Uniform log-atom error on a central band of radius R in standard
deviation units. Each of the nine factorial means is at least σ^2. -/
theorem benchmark_band_log_error (n m d k : ℕ) (p x σ R y : ℝ)
    (hn : 0 < n) (hm : m < n) (hd : d < n) (hk : k ≤ m) (hkd : k ≤ d)
    (hout : d-k ≤ n-m) (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1)
    (hM : (m : ℝ) = n*x) (hD : (d : ℝ) = n*p) (hK : (k : ℝ) = n*p*x + σ*y)
    (hV : σ^2 = (n : ℝ)*p*(1-p)*x*(1-x)) (hσ : 0 < σ)
    (hR : 1 ≤ R) (hsmall : R ≤ σ/2) (hy : |y| ≤ R) :
    let κ := ((1-2*p)*(1-2*x))/(6*σ)
    |Real.log ((m.choose k : ℝ) * (n - m).choose (d - k) / n.choose d) -
      (-Real.log (2*Real.pi*σ^2)/2 - y^2/2 + κ*(y^3-3*y))| ≤ 30 * R^4 / σ^2 := by
  intro κ
  let A := (n : ℝ)*p*x
  let B := (n : ℝ)*p*(1-x)
  let C := (n : ℝ)*(1-p)*x
  let D := (n : ℝ)*(1-p)*(1-x)
  let z := σ*y
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp₀ := hp.1
  have hx₀ := hx.1
  have hp₁ : 0 < 1-p := sub_pos.mpr hp.2
  have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
  have pLe : 1-p ≤ 1 := by linarith only [hp₀]
  have xLe : 1-x ≤ 1 := by linarith only [hx₀]
  have hA : σ^2 ≤ A := by
    rw [hV]
    calc
      _ = A * ((1-p)*(1-x)) := by dsimp [A]; ring
      _ ≤ A := mul_le_of_le_one_right (by dsimp [A]; positivity) ((mul_le_mul_of_nonneg_right pLe hx₁.le).trans (by simpa using xLe))
  have hB : σ^2 ≤ B := by
    rw [hV]
    calc
      _ = B * ((1-p)*x) := by dsimp [B]; ring
      _ ≤ B := mul_le_of_le_one_right (by dsimp [B]; positivity) ((mul_le_mul_of_nonneg_right pLe hx₀.le).trans (by simpa using hx.2.le))
  have hC : σ^2 ≤ C := by
    rw [hV]
    calc
      _ = C * (p*(1-x)) := by dsimp [C]; ring
      _ ≤ C := mul_le_of_le_one_right (by dsimp [C]; positivity) ((mul_le_mul_of_nonneg_right hp.2.le hx₁.le).trans (by simpa using xLe))
  have hD' : σ^2 ≤ D := by
    rw [hV]
    calc
      _ = D * (p*x) := by dsimp [D]; ring
      _ ≤ D := mul_le_of_le_one_right (by dsimp [D]; positivity) ((mul_le_mul_of_nonneg_right hp.2.le hx₀.le).trans (by simpa using hx.2.le))
  have hz : |z| ≤ σ*R := by
    dsimp [z]
    rwa [abs_mul, abs_of_pos hσ, mul_le_mul_iff_right₀ hσ]
  have hzn : |-z| ≤ σ*R := by rwa [abs_neg]
  have hBcount : ((d-k : ℕ) : ℝ) = B + (-z) := by
    rw [Nat.cast_sub hkd, hD, hK]; dsimp [B,z]; ring
  have hCcount : ((m-k : ℕ) : ℝ) = C + (-z) := by
    rw [Nat.cast_sub hk,hM,hK]; dsimp [C,z]; ring
  have hDcount : ((n-m-(d-k) : ℕ) : ℝ) = D + z := by
    rw [Nat.cast_sub hout, Nat.cast_sub hm.le,hM,hBcount]; dsimp [B,D,z]; ring
  have eA := benchmark_cell_error_bound k A z σ R hσ hR hA hz hsmall hK
  have eB := benchmark_cell_error_bound (d-k) B (-z) σ R hσ hR hB hzn hsmall hBcount
  have eC := benchmark_cell_error_bound (m-k) C (-z) σ R hσ hR hC hzn hsmall hCcount
  have eD := benchmark_cell_error_bound (n-m-(d-k)) D z σ R hσ hR hD' hz hsmall hDcount
  have hbn : |z/B| ≤ 1/2 := by simpa only [neg_div, abs_neg] using eB.1
  have hcn : |z/C| ≤ 1/2 := by simpa only [neg_div, abs_neg] using eC.1
  have hLog := benchmark_central_log_atom n m d k p x z hn hm hd hk hkd hout hp hx hM hD hK
    eA.1 hbn hcn eD.1
  rw [← hV] at hLog
  have hshape :
      -Real.log (2*Real.pi*σ^2)/2 - z^2/(2*σ^2) +
          (1-2*p)*(1-2*x)*z^3/(6*(σ^2)^2) - (1-2*p)*(1-2*x)*z/(2*σ^2) =
      -Real.log (2*Real.pi*σ^2)/2 - y^2/2 + κ*(y^3-3*y) := by
    dsimp [κ,z]
    field_simp
    ring
  rw [hshape] at hLog
  apply hLog.trans
  have hMarg (j : ℕ) (hj : σ^2 ≤ (j : ℝ)) : 1 / (12*(j : ℝ)) ≤ R^4 / σ^2 := by
    calc
      _ ≤ 1 / σ^2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hσ)
        (by linarith only [hj, sq_nonneg σ])
      _ ≤ _ := div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ zero_le_one hR 4)
        (sq_nonneg _)
  have hmA : A ≤ (m : ℝ) := by
    rw [hM]
    dsimp [A]
    rw [mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) hp.2.le
  have hdA : A ≤ (d : ℝ) := by
    rw [hD]
    exact mul_le_of_le_one_right (by positivity) hx.2.le
  have hmB : B ≤ ((n-m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm.le,hM,show (n:ℝ) - n*x = n*(1-x) by ring]
    dsimp [B]
    rw [mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) hp.2.le
  have hdC : C ≤ ((n-d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd.le,hD,show (n:ℝ) - n*p = n*(1-p) by ring]
    dsimp [C]
    exact mul_le_of_le_one_right (by positivity) hx.2.le
  calc
    _ ≤ R^4 / σ^2 + R^4 / σ^2 + R^4 / σ^2 + R^4 / σ^2 + R^4 / σ^2 +
        (6 * R^4 / σ^2) + (6 * R^4 / σ^2) + (6 * R^4 / σ^2) + (6 * R^4 / σ^2) :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add
          (hMarg m (hA.trans hmA)) (hMarg (n-m) (hB.trans hmB)))
          (hMarg d (hA.trans hdA))) (hMarg (n-d) (hC.trans hdC)))
          (hMarg n (hA.trans (hmA.trans (by exact_mod_cast hm.le))))) eA.2)
          eB.2) eC.2) eD.2
    _ = 29 * R^4 / σ^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [pow_nonneg (show 0 ≤ R by linarith) 4]) (sq_nonneg _)


/-- Uniform scaled atom error in the central band. The factor 36 is absolute
and uses no comparability of the four cell means. -/
theorem benchmark_band_scaled_atom (n m d k : ℕ) (p x σ R y : ℝ)
    (hn : 0 < n) (hm : m < n) (hd : d < n) (hk : k ≤ m) (hkd : k ≤ d)
    (hout : d-k ≤ n-m) (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1)
    (hM : (m : ℝ) = n*x) (hD : (d : ℝ) = n*p) (hK : (k : ℝ) = n*p*x + σ*y)
    (hV : σ^2 = (n : ℝ)*p*(1-p)*x*(1-x)) (hσ : 0 < σ)
    (hR : 1 ≤ R) (hsmall : 100*R^3 ≤ σ) (hy : |y| ≤ R) :
    let κ := ((1-2*p)*(1-2*x))/(6*σ)
    |Real.sqrt (2*Real.pi) *
        ((m.choose k : ℝ) * (n-m).choose (d-k) / n.choose d) -
      (1/σ) * benchmarkIntegrand κ y| ≤ 36 * R^6 / σ^3 := by
  intro κ
  let w := (m.choose k : ℝ) * (n-m).choose (d-k) / n.choose d
  let E := 30 * R^4 / σ^2
  let B := R^3 / σ
  let T := κ*(y^3-3*y)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := by
    nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr ((sq_le_sq₀ zero_le_one hR₀).2 hR))]
  have hR₂ : 30 * R ≤ σ := by linarith only [hR₃, hsmall, hR₀]
  have hBand : R ≤ σ/2 := by linarith only [hR₂, hR₀]
  have hB : B ≤ 1/100 := (div_le_iff₀ hσ).2 (by linarith only [hsmall])
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hκ : |κ| ≤ 1/(6*σ) := by
    rw [show κ = (1-2*p)*(1-2*x)/(6*σ) from rfl, abs_div, abs_of_pos (by positivity : 0 < 6*σ), abs_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp' : |1-2*p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hx' : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using mul_le_mul hp' hx' (abs_nonneg _) zero_le_one
  have hT : |T| ≤ B := by
    have hz : |y^3-3*y| ≤ 4*R^3 := by
      have h₁ : |y^3-3*y| ≤ |y|^3+3*|y| := by
        rw [sub_eq_add_neg]
        refine (abs_add_le (y^3) (-(3*y))).trans_eq ?_
        rw [abs_neg, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith only [h₁, pow_le_pow_left₀ (abs_nonneg _) hy 3, hy, hR₃]
    dsimp [T,B]
    rw [abs_mul]
    calc
      _ ≤ (1/(6*σ))*(4*R^3) := mul_le_mul hκ hz (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        apply (le_div_iff₀ hσ).2
        calc
          _ = (2/3 : ℝ)*R^3 := by field_simp; ring
          _ ≤ _ := by linarith only [pow_nonneg hR₀ 3]
  have hE : E ≤ B := by
    dsimp [E,B]
    rw [show σ^2 = σ*σ by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ hσ.le
    apply (div_le_iff₀ hσ).2
    nlinarith only [mul_le_mul_of_nonneg_left hR₂ (pow_nonneg hR₀ 3)]
  have hLog := benchmark_band_log_error n m d k p x σ R y hn hm hd hk hkd hout hp hx
    hM hD hK hV hσ hR hBand hy
  have hw : 0 < w := by
    dsimp [w]
    exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (by exact_mod_cast Nat.choose_pos hout))
      (by exact_mod_cast Nat.choose_pos hd.le)
  have hsmall' : |T|+E ≤ 1 := by linarith only [hT,hE,hB]
  have h := benchmark_scaled_atom_from_log w σ κ y E hw hσ hLog hsmall'
  change |Real.sqrt (2*Real.pi)*w - (1/σ)*benchmarkIntegrand κ y| ≤ _
  apply h.trans
  have hsq : (|T|+E)^2 ≤ (2*B)^2 := (sq_le_sq₀ (by dsimp [E]; positivity) (by positivity)).2
    (by linarith only [hT,hE])
  calc
    _ ≤ ((2*B)^2+E)/σ := div_le_div_of_nonneg_right (add_le_add hsq le_rfl) hσ.le
    _ = (4*R^6 + 30*R^4)/σ^3 := by dsimp [B,E]; field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hσ.le _)
      have hpow : R^4 ≤ R^6 := by
        calc
          _ ≤ R^4 * R^2 := le_mul_of_one_le_right (pow_nonneg hR₀ 4)
            (by simpa using pow_le_pow_left₀ zero_le_one hR 2)
          _ = _ := by ring
      linarith only [hpow, pow_nonneg hR₀ 6]

end Location
