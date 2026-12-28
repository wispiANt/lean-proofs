module

public import Joined.Location.Benchmark
public import Joined.Location.BenchmarkTaylor

@[expose] public section

namespace Location

/-- Continuous part of the logarithmic Stirling expansion. -/
noncomputable def stirlingProfile (t : ℝ) : ℝ :=
  let two : ℝ := 1 + 1
  (t + 1 / two) * Real.log t - t + Real.log (two * Real.pi) / two

/-- The base term of the log hypergeometric mass at the four mean cells of
§19.2. All entropy terms cancel; the half logarithms give the normal factor. -/
theorem benchmark_base_profile (n p x : ℝ) (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    stirlingProfile (n * x) + stirlingProfile (n * (1 - x)) +
        stirlingProfile (n * p) + stirlingProfile (n * (1 - p)) -
        stirlingProfile n -
        (stirlingProfile (n * p * x) + stirlingProfile (n * p * (1 - x)) +
          stirlingProfile (n * (1 - p) * x) +
          stirlingProfile (n * (1 - p) * (1 - x))) =
      -(Real.log (2 * Real.pi * (n * p * (1 - p) * x * (1 - x)))) / 2 := by
  have hp₁ := hp.1
  have hx₁ := hx.1
  have hp₂ := sub_pos.mpr hp.2
  have hx₂ := sub_pos.mpr hx.2
  have hp' := hp₂.ne'
  have hx' := hx₂.ne'
  have hsplit (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :=
    Real.log_mul ha hb
  have hnorm : Real.log (2 * Real.pi * (n * p * (1 - p) * x * (1 - x))) =
      Real.log (2 * Real.pi) + Real.log n + Real.log p + Real.log (1 - p) +
        Real.log x + Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hx', Real.log_mul (by positivity) hx.1.ne',
      Real.log_mul (by positivity) hp', Real.log_mul hn.ne' hp.1.ne']
    ring
  rw [hnorm]
  norm_num [stirlingProfile]
  simp only [hsplit _ _ (mul_ne_zero hn.ne' hp.1.ne') hx.1.ne',
    hsplit _ _ (mul_ne_zero hn.ne' hp.1.ne') hx',
    hsplit _ _ (mul_ne_zero hn.ne' hp') hx.1.ne',
    hsplit _ _ (mul_ne_zero hn.ne' hp') hx', hsplit _ _ hn.ne' hx.1.ne',
    hsplit _ _ hn.ne' hx', hsplit _ _ hn.ne' hp.1.ne', hsplit _ _ hn.ne' hp']
  ring

/-- The quadratic term has coefficient 1/variance and the linear entropy
terms vanish under the signed four-cell displacement. -/
theorem benchmark_cell_cancellations (n p x : ℝ) (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    let A := n * p * x
    let B := n * p * (1 - x)
    let C := n * (1 - p) * x
    let D := n * (1 - p) * (1 - x)
    let variance := n * p * (1 - p) * x * (1 - x)
    Real.log A - Real.log B - Real.log C + Real.log D = 0 ∧
      1 / A + 1 / B + 1 / C + 1 / D = 1 / variance := by
  dsimp
  have hp' := (sub_pos.mpr hp.2).ne'
  have hx' := (sub_pos.mpr hx.2).ne'
  constructor
  · rw [Real.log_mul (mul_ne_zero hn.ne' hp.1.ne') hx.1.ne',
      Real.log_mul (mul_ne_zero hn.ne' hp.1.ne') hx',
      Real.log_mul (mul_ne_zero hn.ne' hp') hx.1.ne',
      Real.log_mul (mul_ne_zero hn.ne' hp') hx']
    ring
  · field_simp [hn.ne', hp.1.ne', hp', hx.1.ne', hx']
    ring


private theorem log_choose_eq {n j : ℕ} (hj : j ≤ n) :
    Real.log (n.choose j : ℝ) =
      Real.log (n.factorial : ℝ) - Real.log (j.factorial : ℝ) -
        Real.log ((n - j).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hj
  have h' : (n.choose j : ℝ) * j.factorial * (n - j).factorial = (n.factorial : ℝ) := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hp (k : ℕ) : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have he := congrArg Real.log h'
  rw [Real.log_mul (mul_pos hpos (hp j)).ne' (hp (n - j)).ne',
    Real.log_mul hpos.ne' (hp j).ne'] at he
  linarith only [he]

/-- Exact log of the hypergeometric rank atom. In addition to the paper's
displayed four cells, this exposes the five fixed marginal factorials. -/
theorem benchmark_log_rank_atom (n m d k : ℕ) (hd : d ≤ n)
    (hk : k ≤ m) (hout : d - k ≤ n - m) :
    Real.log ((m.choose k : ℝ) * (n - m).choose (d - k) / n.choose d) =
      Real.log (m.factorial : ℝ) + Real.log ((n - m).factorial : ℝ) +
        Real.log (d.factorial : ℝ) + Real.log ((n - d).factorial : ℝ) -
        Real.log (n.factorial : ℝ) -
        (Real.log (k.factorial : ℝ) + Real.log ((m - k).factorial : ℝ) +
          Real.log ((d - k).factorial : ℝ) + Real.log ((n - m - (d - k)).factorial : ℝ)) := by
  have hp : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hq : (0 : ℝ) < ((n - m).choose (d - k) : ℝ) := by exact_mod_cast Nat.choose_pos hout
  have hden : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  rw [Real.log_div (mul_pos hp hq).ne' hden.ne', Real.log_mul hp.ne' hq.ne',
    log_choose_eq hk, log_choose_eq hout, log_choose_eq hd]
  ring


/-- The signed displacement terms in the four mean cells, before changing
from count displacement to standard deviations. -/
noncomputable def stirlingCellCorrection (a z : ℝ) : ℝ :=
  let two : ℝ := 1 + 1
  let six := two * (two + 1)
  z * Real.log a + z^2 / (two * a) - z^3 / (six * a^2) + z / (two * a)

/-- The exact quadratic and skew terms of the central log atom. The sum on
the left is subtracted from the base log likelihood from all nine factorials. -/
theorem benchmark_four_cell_correction (n p x z : ℝ) (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    let A := n * p * x
    let B := n * p * (1 - x)
    let C := n * (1 - p) * x
    let D := n * (1 - p) * (1 - x)
    let variance := n * p * (1 - p) * x * (1 - x)
    let skew := (1 - 2 * p) * (1 - 2 * x)
    stirlingCellCorrection A z + stirlingCellCorrection B (-z) +
        stirlingCellCorrection C (-z) + stirlingCellCorrection D z =
      z^2 / (2 * variance) - skew * z^3 / (6 * variance^2) + skew * z / (2 * variance) := by
  intro A B C D V skew
  obtain ⟨hlog, hquad⟩ := benchmark_cell_cancellations n p x hn hp hx
  obtain ⟨hlinear, hcubic⟩ := benchmark_signed_reciprocals n p x hn hp hx
  change Real.log A - Real.log B - Real.log C + Real.log D = 0 at hlog
  change 1 / A + 1 / B + 1 / C + 1 / D = 1 / V at hquad
  change 1 / A - 1 / B - 1 / C + 1 / D = (1 - 2 * x) * (1 - 2 * p) / V at hlinear
  change 1 / A^2 - 1 / B^2 - 1 / C^2 + 1 / D^2 = (1 - 2 * x) * (1 - 2 * p) / V^2 at hcubic
  calc
    _ = z * (Real.log A - Real.log B - Real.log C + Real.log D) +
        (z^2 / 2) * (1 / A + 1 / B + 1 / C + 1 / D) -
        (z^3 / 6) * (1 / A^2 - 1 / B^2 - 1 / C^2 + 1 / D^2) +
        (z / 2) * (1 / A - 1 / B - 1 / C + 1 / D) := by
      norm_num [stirlingCellCorrection]
      simp only [mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hlog, hquad, hlinear, hcubic]
      simp only [skew, mul_inv, div_eq_mul_inv]
      ring


/-- Explicit remainder for one cell in the central log atom. -/
noncomputable def stirlingCellError (k : ℕ) (a z : ℝ) : ℝ :=
  let two : ℝ := 1 + 1
  let four := two * two
  let twelve := four * (two + 1)
  1 / (twelve * k) + four * a * |z / a|^4 + |z / a|^2

private theorem log_factorial_cell_of_displacement (k : ℕ) (hk : 0 < k)
    (a z : ℝ) (ha : 0 < a) (hz : |z / a| ≤ 1 / 2) (hcount : (k : ℝ) = a + z) :
    |Real.log (k.factorial : ℝ) - (stirlingProfile a + stirlingCellCorrection a z)| ≤
      stirlingCellError k a z := by
  have he : (k : ℝ) = a * (1 + z / a) := by rw [hcount]; field_simp
  have ht := benchmark_log_factorial_cell k hk a (z / a) ha hz he
  convert ht using 2
  · norm_num [stirlingProfile, stirlingCellCorrection]
    field_simp
    ring
  · norm_num [stirlingCellError]

/-- Central hypergeometric log expansion with an explicit finite remainder.
The five fixed factorials contribute only their Stirling remainders. Each
moving cell also pays its quadratic half-log error and fourth-order entropy
error. The central-band hypotheses are on relative displacements only. -/
theorem benchmark_central_log_atom (n m d k : ℕ) (p x z : ℝ)
    (hn : 0 < n) (hm : m < n) (hd : d < n) (hk : k ≤ m)
    (hkd : k ≤ d) (hout : d - k ≤ n - m)
    (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1)
    (hM : (m : ℝ) = n * x) (hD : (d : ℝ) = n * p)
    (hK : (k : ℝ) = n * p * x + z) :
    let A := (n : ℝ) * p * x
    let B := (n : ℝ) * p * (1 - x)
    let C := (n : ℝ) * (1 - p) * x
    let D := (n : ℝ) * (1 - p) * (1 - x)
    let V := (n : ℝ) * p * (1 - p) * x * (1 - x)
    let skew := (1 - 2 * p) * (1 - 2 * x)
    |z / A| ≤ 1 / 2 → |z / B| ≤ 1 / 2 → |z / C| ≤ 1 / 2 → |z / D| ≤ 1 / 2 →
    |Real.log ((m.choose k : ℝ) * (n - m).choose (d - k) / n.choose d) -
      (-Real.log (2 * Real.pi * V) / 2 - z^2 / (2 * V) +
        skew * z^3 / (6 * V^2) - skew * z / (2 * V))| ≤
      1 / (12 * (m : ℝ)) + 1 / (12 * ((n - m : ℕ) : ℝ)) +
      1 / (12 * (d : ℝ)) + 1 / (12 * ((n - d : ℕ) : ℝ)) + 1 / (12 * (n : ℝ)) +
      stirlingCellError k A z + stirlingCellError (d - k) B (-z) +
      stirlingCellError (m - k) C (-z) + stirlingCellError (n - m - (d - k)) D z := by
  intro A B C D V skew hA hB hC hDcell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp₁ := hp.1
  have hx₁ := hx.1
  have hp₂ := sub_pos.mpr hp.2
  have hx₂ := sub_pos.mpr hx.2
  have hA' : 0 < A := by dsimp [A]; positivity
  have hB' : 0 < B := by dsimp [B]; positivity
  have hC' : 0 < C := by dsimp [C]; positivity
  have hD' : 0 < D := by dsimp [D]; positivity
  have hM' : ((n - m : ℕ) : ℝ) = n * (1 - x) := by
    rw [Nat.cast_sub hm.le, hM]; ring
  have hD'fix : ((n - d : ℕ) : ℝ) = n * (1 - p) := by
    rw [Nat.cast_sub hd.le, hD]; ring
  have hcountB : ((d - k : ℕ) : ℝ) = B - z := by
    rw [Nat.cast_sub hkd, hD, hK]
    dsimp [B]
    ring
  have hcountC : ((m - k : ℕ) : ℝ) = C - z := by
    rw [Nat.cast_sub hk, hM, hK]
    dsimp [C]
    ring
  have hcountD : ((n - m - (d - k) : ℕ) : ℝ) = D + z := by
    rw [Nat.cast_sub hout, hM', hcountB]
    dsimp [B, D]
    ring
  have cell_pos (j : ℕ) (a t : ℝ) (ha : 0 < a) (ht : |t / a| ≤ 1 / 2)
      (hc : (j : ℝ) = a + t) : 0 < j := by
    have hb := (le_div_iff₀ ha).1 (abs_le.mp ht).1
    have hc' : 0 < (j : ℝ) := by linarith only [hb, hc, ha]
    exact_mod_cast hc'
  have eA := abs_le.mp (log_factorial_cell_of_displacement k
    (cell_pos k A z hA' hA hK) A z hA' hA hK)
  have hBn : |-z / B| ≤ 1 / 2 := by simpa only [neg_div, abs_neg] using hB
  have hCn : |-z / C| ≤ 1 / 2 := by simpa only [neg_div, abs_neg] using hC
  have eB := abs_le.mp (log_factorial_cell_of_displacement (d - k)
    (cell_pos _ B (-z) hB' hBn (by linarith only [hcountB])) B (-z) hB' hBn
    (by linarith only [hcountB]))
  have eC := abs_le.mp (log_factorial_cell_of_displacement (m - k)
    (cell_pos _ C (-z) hC' hCn (by linarith only [hcountC])) C (-z) hC' hCn
    (by linarith only [hcountC]))
  have eD := abs_le.mp (log_factorial_cell_of_displacement (n - m - (d - k))
    (cell_pos _ D z hD' hDcell hcountD) D z hD' hDcell hcountD)
  have fixerr (j : ℕ) (hj : 0 < j) :
      |Real.log (j.factorial : ℝ) - stirlingProfile j| ≤ 1 / (12 * (j : ℝ)) := by
    convert benchmark_log_factorial_remainder j hj using 2
    norm_num [stirlingProfile]
    ring
  have em := abs_le.mp (fixerr m (by
    have : 0 < (m : ℝ) := by rw [hM]; positivity
    exact_mod_cast this))
  have enm := abs_le.mp (fixerr (n - m) (Nat.sub_pos_of_lt hm))
  have ed := abs_le.mp (fixerr d (by
    have : 0 < (d : ℝ) := by rw [hD]; positivity
    exact_mod_cast this))
  have end' := abs_le.mp (fixerr (n - d) (Nat.sub_pos_of_lt hd))
  have en := abs_le.mp (fixerr n hn)
  have hbase := benchmark_base_profile n p x hn' hp hx
  change stirlingProfile ((n : ℝ) * x) + stirlingProfile ((n : ℝ) * (1 - x)) +
    stirlingProfile ((n : ℝ) * p) + stirlingProfile ((n : ℝ) * (1 - p)) -
    stirlingProfile n - (stirlingProfile A + stirlingProfile B + stirlingProfile C +
      stirlingProfile D) = -Real.log (2 * Real.pi * V) / 2 at hbase
  rw [← hM, ← hM', ← hD, ← hD'fix] at hbase
  have hcorr := benchmark_four_cell_correction n p x z hn' hp hx
  change stirlingCellCorrection A z + stirlingCellCorrection B (-z) +
    stirlingCellCorrection C (-z) + stirlingCellCorrection D z =
      z^2 / (2 * V) - skew * z^3 / (6 * V^2) + skew * z / (2 * V) at hcorr
  rw [benchmark_log_rank_atom n m d k hd.le hk hout, abs_le]
  constructor
  · linarith only [em.1, enm.1, ed.1, end'.1, en.2, eA.2, eB.2, eC.2, eD.2, hbase, hcorr]
  · linarith only [em.2, enm.2, ed.2, end'.2, en.1, eA.1, eB.1, eC.1, eD.1, hbase, hcorr]

/-- Convert the central log expansion to a relative atom expansion. The
squared correction is retained because it produces the sixth-order error
after exponentiation. -/
theorem benchmark_relative_atom_remainder {w g skew E : ℝ}
    (hw : 0 < w) (hg : 0 < g)
    (herr : |Real.log w - Real.log g - skew| ≤ E) (hsmall : |skew| + E ≤ 1) :
    |w / g - (1 + skew)| ≤ (|skew| + E)^2 + E := by
  let t := Real.log w - Real.log g
  have ht : |t| ≤ |skew| + E := by
    calc
      _ = |skew + (t - skew)| := by congr 1; ring
      _ ≤ |skew| + |t - skew| := abs_add_le ..
      _ ≤ _ := add_le_add le_rfl herr
  have hexp : Real.exp t = w / g := by
    dsimp [t]
    rw [← Real.log_div hw.ne' hg.ne', Real.exp_log (div_pos hw hg)]
  have htaylor := Real.norm_exp_sub_one_sub_id_le (x := t) (by
    simpa only [Real.norm_eq_abs] using ht.trans hsmall)
  rw [Real.norm_eq_abs] at htaylor
  calc
    _ = |(Real.exp t - 1 - t) + (t - skew)| := by rw [hexp]; congr 1; ring
    _ ≤ |Real.exp t - 1 - t| + |t - skew| := abs_add_le ..
    _ ≤ |t|^2 + E := add_le_add (by simpa only [Real.norm_eq_abs] using htaylor) herr
    _ ≤ _ := add_le_add ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ht)).2 ht) le_rfl

end Location
