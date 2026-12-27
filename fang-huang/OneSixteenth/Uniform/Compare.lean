module
public import OneSixteenth.Uniform.Envelope
public import OneSixteenth.CertFar

@[expose] public section


/-! # The uniform comparison, given a dual certificate

For `n = N+2`, `t = q+1`, the score `∑ lam n t j * w j` is compared with the codimension four
subcube through a linear program (variables `w₁, W₂, τ, W₃, W₄`,
the odd and even masses `Mo, Me` of the levels `5 ≤ j ≤ n-2`, and the two top levels). The level
multipliers are bounded with the envelope (`Envelope.lean`); a dual solution of the program,
`UDual`, then gives `Good n t w`.

The constraints include the parity groups and the overlap row `∑ (-1)^j j W_j ≤ 0`. -/
namespace FangHuang
open Finset

/-- `x = λ₁/λ₂`. -/
noncomputable def xv (N q : ℕ) : ℝ := (lam (N+2) (q+1) 1 : ℝ) / N.choose q

/-- Data of the odd top level (`n` odd: level `n`; `n` even: level `n-1`) and the even one. -/
noncomputable def cTo (n : ℕ) (y : ℝ) : ℝ := if Odd n then 1 else |y|
noncomputable def cTe (n : ℕ) (y : ℝ) : ℝ := if Odd n then |y| else 1
noncomputable def aTo (n : ℕ) : ℝ := if Odd n then n else 0
noncomputable def aTe (n : ℕ) : ℝ := if Odd n then 0 else n
noncomputable def iTo (n : ℕ) : ℝ := if Odd n then n else (n:ℝ) - 1
noncomputable def iTe (n : ℕ) : ℝ := if Odd n then (n:ℝ) - 1 else n

/-- A dual solution of the uniform program: multipliers of the odd and even mass rows (`α, β`),
the sign row `w₁ + 3τ/16 ≤ 4` (`p`), `w₁ ≤ wmax` (`m`), the gap row (`γ`), the top row
`n W_n ≤ w₁` (`θ`), the overlap row (`ω`) and `τ ≤ 1` (`ν`). -/
structure UDual (n : ℕ) (x y z Z g wmax : ℝ) where
  α : ℝ
  β : ℝ
  p : ℝ
  m : ℝ
  γ : ℝ
  θ : ℝ
  ω : ℝ
  ν : ℝ
  hp : 0 ≤ p
  hm : 0 ≤ m
  hγ : 0 ≤ γ
  hθ : 0 ≤ θ
  hω : 0 ≤ ω
  hν : 0 ≤ ν
  c1 : x ≤ α + p + m + γ - θ - ω
  c2 : 1 ≤ β + γ + 2*ω
  cτ : 0 ≤ α/2 - β/2 + 3*p/16 - γ/4 + ν
  c3 : y ≤ α - 3*ω
  c4 : z ≤ β + 4*ω
  cMo : Z ≤ α - ((n:ℝ) - 2)*ω
  cMe : Z ≤ β + 6*ω
  cO : cTo n y ≤ α + aTo n * θ - iTo n * ω
  cE : cTe n y ≤ β + aTe n * θ + iTe n * ω
  bnd : 8*α + 7*β + 4*p + wmax*m + (10-g)*γ + ν ≤ 4*x + 6 + 4*y + z

/-- Weak duality for the uniform program. -/
theorem udual_bound {n : ℕ} {x y z Z g wmax : ℝ} (d : UDual n x y z Z g wmax)
    (w1 W2 τ W3 W4 Mo Me To Te : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ W2) (hτ : 0 ≤ τ) (h3 : 0 ≤ W3)
    (h4 : 0 ≤ W4) (hMo : 0 ≤ Mo) (hMe : 0 ≤ Me) (hTo : 0 ≤ To) (hTe : 0 ≤ Te)
    (E1 : w1 + W3 + Mo + To = 8 - τ/2) (E2 : W2 + W4 + Me + Te = 7 + τ/2)
    (P : w1 + 3*τ/16 ≤ 4) (M : w1 ≤ wmax) (G : w1 + W2 ≤ 10 - g + τ/4)
    (T : aTo n * To + aTe n * Te ≤ w1)
    (O : -w1 + 2*W2 - 3*W3 + 4*W4 - ((n:ℝ) - 2)*Mo + 6*Me - iTo n * To + iTe n * Te ≤ 0)
    (U : τ ≤ 1) :
    x*w1 + W2 + y*W3 + z*W4 + Z*Mo + Z*Me + cTo n y * To + cTe n y * Te ≤ 4*x + 6 + 4*y + z := by
  obtain ⟨α, β, p, m, γ, θ, ω, ν, hp, hm, hγ, hθ, hω, hν, c1, c2, cτ, c3, c4, cMo, cMe, cO, cE,
    bnd⟩ := d
  have key : (4*x + 6 + 4*y + z) - (x*w1 + W2 + y*W3 + z*W4 + Z*Mo + Z*Me + cTo n y * To +
      cTe n y * Te) =
      ((4*x + 6 + 4*y + z) - (8*α + 7*β + 4*p + wmax*m + (10-g)*γ + ν)) +
      (α + p + m + γ - θ - ω - x) * w1 + (β + γ + 2*ω - 1) * W2 +
      (α/2 - β/2 + 3*p/16 - γ/4 + ν) * τ + (α - 3*ω - y) * W3 + (β + 4*ω - z) * W4 +
      (α - ((n:ℝ) - 2)*ω - Z) * Mo + (β + 6*ω - Z) * Me +
      (α + aTo n * θ - iTo n * ω - cTo n y) * To + (β + aTe n * θ + iTe n * ω - cTe n y) * Te +
      p * (4 - (w1 + 3*τ/16)) + m * (wmax - w1) + γ * (10 - g + τ/4 - (w1 + W2)) +
      θ * (w1 - (aTo n * To + aTe n * Te)) +
      ω * (0 - (-w1 + 2*W2 - 3*W3 + 4*W4 - ((n:ℝ) - 2)*Mo + 6*Me - iTo n * To + iTe n * Te)) +
      ν * (1 - τ) + α * ((8 - τ/2) - (w1 + W3 + Mo + To)) + β * ((7 + τ/2) - (W2 + W4 + Me + Te)) := by
    ring
  rw [E1, E2, sub_self, sub_self, mul_zero, mul_zero] at key
  have := mul_nonneg (sub_nonneg.mpr c1) h1
  have := mul_nonneg (sub_nonneg.mpr c2) h2
  have := mul_nonneg cτ hτ
  have := mul_nonneg (sub_nonneg.mpr c3) h3
  have := mul_nonneg (sub_nonneg.mpr c4) h4
  have := mul_nonneg (sub_nonneg.mpr cMo) hMo
  have := mul_nonneg (sub_nonneg.mpr cMe) hMe
  have := mul_nonneg (sub_nonneg.mpr cO) hTo
  have := mul_nonneg (sub_nonneg.mpr cE) hTe
  have := mul_nonneg hp (sub_nonneg.mpr P)
  have := mul_nonneg hm (sub_nonneg.mpr M)
  have := mul_nonneg hγ (sub_nonneg.mpr G)
  have := mul_nonneg hθ (sub_nonneg.mpr T)
  have := mul_nonneg hω (sub_nonneg.mpr O)
  have := mul_nonneg hν (sub_nonneg.mpr U)
  have := sub_nonneg.mpr bnd
  linarith

/-! ### Splitting the level sum -/

theorem split_levels (N : ℕ) (hN : 4 ≤ N) (f : ℕ → ℝ) :
    ∑ j ∈ range (N+2+1), f j = f 0 + f 1 + f 2 + f 3 + f 4 + ∑ j ∈ Ico 5 (N+1), f j +
      f (N+1) + f (N+2) := by
  rw [sum_range_succ, sum_range_succ, ← sum_range_add_sum_Ico _ (show 5 ≤ N+1 by omega)]
  simp [sum_range_succ]

theorem lam_mid (N q j : ℕ) (hN : 32 ≤ N) (hq1 : 2 ≤ q) (hq2 : q + 2 ≤ N) (hj : j ∈ Ico 5 (N+1)) :
    (lam (N+2) (q+1) j : ℝ) ≤ N.choose q * Zv N q := by
  rw [mem_Ico] at hj
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j-2, by omega⟩
  rw [lam_two_add N q l (by omega)]
  have e := envelope N q l hN hq1 hq2 (by omega) (by omega)
  have hC := choose_pos' (show q ≤ N by omega)
  have : (kr l (N-l) q : ℝ) = N.choose q * KK N q l := by
    simp only [KK]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans e) hC.le

theorem lam_eq_KK (N q l : ℕ) (hl : l ≤ N) (hq : q ≤ N) :
    (lam (N+2) (q+1) (l+2) : ℝ) = N.choose q * KK N q l := by
  rw [lam_two_add N q l hl]
  have hC := choose_pos' hq
  simp only [KK]; field_simp

/-- The multipliers of the two top levels. -/
theorem lam_top1 (N q : ℕ) (hN : 2 ≤ N) (hq : q ≤ N) :
    (lam (N+2) (q+1) (N+1) : ℝ) ≤ N.choose q * |yv N q| := by
  rw [show N+1 = (N-1)+2 by omega, lam_eq_KK N q (N-1) (by omega) hq]
  have h := KK_refl_l N q 1 (by omega)
  rw [KK_one N q hq (by omega)] at h
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.le) (choose_pos' hq).le

theorem lam_top2 (N q : ℕ) (hq : q ≤ N) :
    (lam (N+2) (q+1) (N+2) : ℝ) ≤ N.choose q := by
  rw [lam_eq_KK N q N le_rfl hq]
  have h := KK_refl_l N q 0 (by omega)
  rw [Nat.sub_zero, KK_zero N q hq, abs_one] at h
  have := (le_abs_self _).trans h.le
  have hC := (choose_pos' hq).le
  nlinarith

/-- The overlap row `∑ (-1)^j j W_j ≤ 0`, from `Base.mono` at `m = n-1`. -/
theorem overlap_row (n : ℕ) (w : ℕ → ℝ) (hw : Base n w) :
    0 ≤ ∑ j ∈ range (n+1), ((j:ℝ) * (-1)^(j+1)) * w j := by
  have h := hw.mono (n-1)
  refine h.trans_eq (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  rcases j with _ | j
  · simp
  · rw [show j+1-1 = j by omega]
    have := kr_top j (n-(j+1))
    rw [show j + (n-(j+1)) = n-1 by omega] at this
    rw [this]; push_cast; ring

/-! ### The comparison -/

/-- **Comparison.** For `n = N+2 ≥ 60`, `t = q+1` with `3 ≤ t ≤ n-4`, a dual solution of the
uniform program gives `Good n t w`, from `Base`, `0 ≤ τ ≤ 1`, the sign row `w₁ + 3τ/16 ≤ 4`,
`w₁ ≤ wmax`, the gap row `w₁ + w₂ ≤ 10 - g + τ/4` and the top row `n w_n ≤ w₁`. -/
theorem uniform_compare (N q : ℕ) (hN : 58 ≤ N) (hq1 : 2 ≤ q) (hq2 : q + 3 ≤ N) (w : ℕ → ℝ)
    (hw : Base (N+2) w) (g wmax : ℝ)
    (hτ0 : 0 ≤ ∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j)
    (hτ1 : ∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j ≤ 1)
    (hpad : w 1 + 3/16 * ∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j ≤ 4)
    (hmax : w 1 ≤ wmax)
    (hgap : w 1 + w 2 ≤ 10 - g + (∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j)/4)
    (htop : ((N:ℝ)+2) * w (N+2) ≤ w 1)
    (d : UDual (N+2) (xv N q) (yv N q) (KK N q 2) (Zv N q) g wmax) : Good (N+2) (q+1) w := by
  set τ := ∑ j ∈ range (N+2+1), (-1:ℝ)^j * w j with hτdef
  set C : ℝ := ((N.choose q : ℕ) : ℝ) with hCdef
  have hC : 0 < C := choose_pos' (by omega)
  have hqN : q ≤ N := by omega
  set x := xv N q
  set y := yv N q
  set z := KK N q 2
  set Z := Zv N q
  have nn := hw.nonneg
  -- the multipliers of the low levels
  have l1 : (lam (N+2) (q+1) 1 : ℝ) = C * x := by
    have hC' := (choose_pos' hqN).ne'
    simp only [x, xv, hCdef]; field_simp
  have l2 : (lam (N+2) (q+1) 2 : ℝ) = C := by
    rw [show 2 = 0+2 by rfl, lam_eq_KK N q 0 (by omega) hqN, KK_zero N q hqN, mul_one]
  have l3 : (lam (N+2) (q+1) 3 : ℝ) = C * y := by
    rw [show 3 = 1+2 by rfl, lam_eq_KK N q 1 (by omega) hqN, KK_one N q hqN (by omega)]
  have l4 : (lam (N+2) (q+1) 4 : ℝ) = C * z := by
    rw [show 4 = 2+2 by rfl, lam_eq_KK N q 2 (by omega) hqN]
  -- the middle masses
  set Mo := ∑ j ∈ Ico 5 (N+1), (if Odd j then w j else 0)
  set Me := ∑ j ∈ Ico 5 (N+1), (if Odd j then 0 else w j)
  have hMo : 0 ≤ Mo := sum_nonneg fun j _ => by split <;> simp [nn j]
  have hMe : 0 ≤ Me := sum_nonneg fun j _ => by split <;> simp [nn j]
  have hmid : ∑ j ∈ Ico 5 (N+1), w j = Mo + Me := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split <;> simp
  have hmidτ : ∑ j ∈ Ico 5 (N+1), (-1:ℝ)^j * w j = Me - Mo := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split
    · next h => rw [h.neg_one_pow]; ring
    · next h => rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; ring
  have hmidO : ∑ j ∈ Ico 5 (N+1), ((j:ℝ) * (-1)^(j+1)) * w j ≤ ((N:ℝ)+2-2) * Mo - 6 * Me := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [mem_Ico] at hj
    have hj1 : (5:ℝ) ≤ j := by exact_mod_cast hj.1
    have hj2 : (j:ℝ) + 1 ≤ N + 1 := by exact_mod_cast hj.2
    split
    · next h =>
      rw [pow_succ, h.neg_one_pow]
      have := nn j
      nlinarith
    · next h =>
      rw [pow_succ, (Nat.not_odd_iff_even.mp h).neg_one_pow]
      have := nn j
      have h6 : (6:ℝ) ≤ j := by
        have : 6 ≤ j := by obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h; omega
        exact_mod_cast this
      nlinarith
  -- totals
  have tot := hw.total
  rw [split_levels N (by omega), hmid, hw.zero] at tot
  have tau := hτdef
  rw [split_levels N (by omega), hmidτ, hw.zero] at tau
  have ov := overlap_row (N+2) w hw
  rw [split_levels N (by omega)] at ov
  -- the score
  unfold Good
  rw [split_levels N (by omega), l1, l2, l3, l4, hw.zero]
  have hsc : ∑ j ∈ Ico 5 (N+1), (lam (N+2) (q+1) j : ℝ) * w j ≤ C * Z * (Mo + Me) := by
    rw [← hmid, mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (lam_mid N q j (by omega) hq1
      (by omega) hj) (nn j)
  have ht1 := mul_le_mul_of_nonneg_right (lam_top1 N q (by omega) hqN) (nn (N+1))
  have ht2 := mul_le_mul_of_nonneg_right (lam_top2 N q hqN) (nn (N+2))
  -- reduce to the program
  suffices hP : x * w 1 + w 2 + y * w 3 + z * w 4 + Z * Mo + Z * Me + |y| * w (N+1) + w (N+2) ≤
      4*x + 6 + 4*y + z by
    have := mul_le_mul_of_nonneg_left hP hC.le
    nlinarith
  have pN : ((N+2:ℕ):ℝ) = (N:ℝ) + 2 := by push_cast; ring
  have e0 : ((0:ℕ):ℝ) * (-1)^(0+1) * w 0 = 0 := by simp
  have e1 : ((1:ℕ):ℝ) * (-1)^(1+1) * w 1 = w 1 := by norm_num
  have e2 : ((2:ℕ):ℝ) * (-1)^(2+1) * w 2 = -2 * w 2 := by norm_num
  have e3 : ((3:ℕ):ℝ) * (-1)^(3+1) * w 3 = 3 * w 3 := by norm_num
  have e4 : ((4:ℕ):ℝ) * (-1)^(4+1) * w 4 = -4 * w 4 := by norm_num
  have p0 : (-1:ℝ)^0 * w 0 = 1 := by rw [hw.zero]; norm_num
  have p1 : (-1:ℝ)^1 * w 1 = - w 1 := by norm_num
  have p2 : (-1:ℝ)^2 * w 2 = w 2 := by norm_num
  have p3 : (-1:ℝ)^3 * w 3 = - w 3 := by norm_num
  have p4 : (-1:ℝ)^4 * w 4 = w 4 := by norm_num
  have tau' : τ = 1 - w 1 + w 2 - w 3 + w 4 + (Me - Mo) + (-1:ℝ)^(N+1) * w (N+1) +
      (-1:ℝ)^(N+2) * w (N+2) := by
    rw [hτdef, split_levels N (by omega), hmidτ, p0, p1, p2, p3, p4]; ring
  have ov' : 0 ≤ w 1 - 2 * w 2 + 3 * w 3 - 4 * w 4 + ((N:ℝ)+2-2) * Mo - 6 * Me +
      ((N+1:ℕ):ℝ) * (-1)^(N+1+1) * w (N+1) + ((N+2:ℕ):ℝ) * (-1)^(N+2+1) * w (N+2) := by
    rw [e0, e1, e2, e3, e4] at ov; linarith
  rcases Nat.even_or_odd N with hE | hO
  · -- `n` even: the odd top level is `n-1`
    have hn : ¬ Odd (N+2) := by rw [Nat.not_odd_iff_even]; exact hE.add (by decide)
    have s1 : (-1:ℝ)^(N+1) = -1 := by rw [pow_succ, hE.neg_one_pow]; ring
    have s2 : (-1:ℝ)^(N+2) = 1 := by rw [pow_succ, s1]; ring
    have s3 : ((N+1:ℕ):ℝ) * (-1:ℝ)^(N+1+1) * w (N+1) = ((N:ℝ)+1) * w (N+1) := by
      rw [show N+1+1 = N+2 from rfl, s2]; push_cast; ring
    have s4 : ((N+2:ℕ):ℝ) * (-1:ℝ)^(N+2+1) * w (N+2) = -((N:ℝ)+2) * w (N+2) := by
      rw [pow_succ, s2]; push_cast; ring
    have E1 : w 1 + w 3 + Mo + w (N+1) = 8 - τ/2 := by
      linear_combination (1/2)*tot + (1/2)*tau' + (w (N+1)/2)*s1 + (w (N+2)/2)*s2
    have E2 : w 2 + w 4 + Me + w (N+2) = 7 + τ/2 := by
      linear_combination (1/2)*tot - (1/2)*tau' - (w (N+1)/2)*s1 - (w (N+2)/2)*s2
    have := udual_bound d (w 1) (w 2) τ (w 3) (w 4) Mo Me (w (N+1)) (w (N+2)) (nn 1) (nn 2) hτ0
      (nn 3) (nn 4) hMo hMe (nn _) (nn _) E1 E2 (by linarith only [hpad]) hmax hgap
      (by simp only [aTo, aTe, hn, if_false]; rw [pN]; linarith only [htop])
      (by simp only [iTo, iTe, hn, if_false]; rw [pN]; linarith only [ov', s3, s4, hmidO]) hτ1
    simp only [cTo, cTe, hn, if_false] at this
    linarith
  · -- `n` odd: the odd top level is `n`
    have hn : Odd (N+2) := hO.add_even (by decide)
    have s1 : (-1:ℝ)^(N+1) = 1 := by rw [pow_succ, hO.neg_one_pow]; ring
    have s2 : (-1:ℝ)^(N+2) = -1 := by rw [pow_succ, s1]; ring
    have s3 : ((N+1:ℕ):ℝ) * (-1:ℝ)^(N+1+1) * w (N+1) = -((N:ℝ)+1) * w (N+1) := by
      rw [show N+1+1 = N+2 from rfl, s2]; push_cast; ring
    have s4 : ((N+2:ℕ):ℝ) * (-1:ℝ)^(N+2+1) * w (N+2) = ((N:ℝ)+2) * w (N+2) := by
      rw [pow_succ, s2]; push_cast; ring
    have E1 : w 1 + w 3 + Mo + w (N+2) = 8 - τ/2 := by
      linear_combination (1/2)*tot + (1/2)*tau' + (w (N+1)/2)*s1 + (w (N+2)/2)*s2
    have E2 : w 2 + w 4 + Me + w (N+1) = 7 + τ/2 := by
      linear_combination (1/2)*tot - (1/2)*tau' - (w (N+1)/2)*s1 - (w (N+2)/2)*s2
    have := udual_bound d (w 1) (w 2) τ (w 3) (w 4) Mo Me (w (N+2)) (w (N+1)) (nn 1) (nn 2) hτ0
      (nn 3) (nn 4) hMo hMe (nn _) (nn _) E1 E2 (by linarith only [hpad]) hmax hgap
      (by simp only [aTo, aTe, hn, if_true]; rw [pN]; linarith only [htop])
      (by simp only [iTo, iTe, hn, if_true]; rw [pN]; linarith only [ov', s3, s4, hmidO]) hτ1
    simp only [cTo, cTe, hn, if_true] at this
    linarith

end FangHuang
