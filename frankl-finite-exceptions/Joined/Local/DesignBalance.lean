module

public import Joined.Local.Balance
public import Joined.Local.Sequence
public import Joined.Long.StopScore
public import Joined.RoundingLinearMaximal

@[expose] public section

/-! The balance condition of `uniform_local_mass` on the free labels of the designs in the tree. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowLocal

/-- The imbalance for sizes up to `r E` inside and `r E g/K` outside. -/
theorem imbalance_le_scaled {a : Parameters} (b : Split a) {r E : ℝ} (hr : 2 ≤ r) (hE : 0 ≤ E)
    (hK : 0 < b.K) (hg : 0 < b.g) (hm : 9 * b.K ≤ b.m) (hN : 9 * b.g ≤ b.N)
    (h1 : |(b.m : ℝ) - r * b.K| ≤ r * E) (h2 : |(b.N : ℝ) - r * b.g| ≤ r * (E * b.g / b.K)) :
    imbalance b ≤ E / b.K := by
  have hK' : (0:ℝ) < b.K := by exact_mod_cast hK
  have hg' : (0:ℝ) < b.g := by exact_mod_cast hg
  have q1 := fraction_near (by linarith) hK' (by exact_mod_cast hm) h1
  have q2 := fraction_near (by linarith) hg' (by exact_mod_cast hN) h2
  have hr1 : 0 < r - 1 := by linarith
  have e1 : r * E / (8 * b.K * (r - 1)) ≤ E / b.K / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hE hK'.le) (show 0 ≤ 6 * r - 8 by linarith)]
  have e2 : r * (E * b.g / b.K) / (8 * b.g * (r - 1)) = r * E / (8 * b.K * (r - 1)) := by
    field_simp
  rw [e2] at q2
  have h := abs_sub_le ((b.K : ℝ) / ((b.m : ℝ) - b.K)) (1 / (r - 1)) (b.g / ((b.N : ℝ) - b.g))
  rw [abs_sub_comm (1 / (r - 1))] at h
  unfold imbalance
  linarith

/-- The balance condition from the sizes of the tree. -/
theorem balance_of_scales {D : CutoffExperiment} {c₁ C : ℝ} {S R : ℕ → ℝ} (hD : D.Valid c₁)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (hr : ∀ᶠ i in atTop, 2 ≤ (D.a i).r)
    (hfree : ∀ᶠ i in atTop, |((D.b i).m : ℝ) - (D.a i).r * (D.b i).K| ≤ (D.a i).r * (C * (D.b i).P) ∧
      |((D.b i).N : ℝ) - (D.a i).r * (D.b i).g| ≤
        (D.a i).r * (C * (D.b i).P * (D.b i).g / (D.b i).K)) :
    Tendsto (fun i => R i * S i / (D.b i).P * imbalance (D.b i)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => C * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hrate.square.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hrate.one_le] with i h
    have h1 : 0 ≤ R i * S i := mul_nonneg (by linarith [h.1, h.2]) (by linarith [h.1])
    exact mul_nonneg (div_nonneg h1 (Real.sqrt_nonneg _)) (abs_nonneg _)
  filter_upwards [hrate.one_le, hD.size, hr, hfree, hD.central.eventually_ge_atTop 1]
    with i hSR hs hr hf hK
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  have hg0 : (0:ℝ) < (D.b i).g := (mul_pos hc₁ hK0).trans_le hs.2.1
  have hP0 : 0 < (D.b i).P := Real.sqrt_pos.mpr hK0
  have h1 := imbalance_le_scaled (D.b i) (r := (D.a i).r) (by exact_mod_cast hr)
    (mul_nonneg hC hP0.le) (by exact_mod_cast hK0) (by exact_mod_cast hg0) hs.2.2.1 hs.2.2.2 hf.1 hf.2
  have h4 : 0 ≤ R i * S i := mul_nonneg (by linarith [hSR.1, hSR.2]) (by linarith [hSR.1])
  calc _ ≤ R i * S i / (D.b i).P * (C * (D.b i).P / (D.b i).K) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg h4 hP0.le)
    _ = C * (R i * S i / (D.b i).K) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hK0.le) hC
      nlinarith only [hSR.1, hSR.2]

/-- The sizes of the free labels of a chosen pair, in the form of `balance_of_scales` with `C = 32`, and
the sizes asked for in `CutoffExperiment.Valid`. -/
theorem PairData.sizes {a : Parameters} {b : Split a} {B : Family a.n} {p : PrecisionScore a.n}
    {C H₁ ε : ℝ} (E : PairData a b B p C H₁ ε) (hP : 1 ≤ b.P) :
    let s := leafSplit E.D E.z
    |(s.m : ℝ) - a.r * s.K| ≤ a.r * (32 * s.P) ∧
    |(s.N : ℝ) - a.r * s.g| ≤ a.r * (32 * s.P * s.g / s.K) ∧
    16 ≤ a.r ∧ 9 * s.K ≤ s.m ∧ 9 * s.g ≤ s.N ∧ 3 * b.g ≤ 4 * s.g := by
  intro s
  have hN : s.N = (univ.map E.D.label)ᶜ.card := freeSpl_N _ _ _ _ _
  have hg : s.g = b.g - E.z := freeSpl_g _ _ _ _ _
  have hz := E.z_le
  obtain ⟨s1, s2, s3, s4, s5, s6, -, -, -, -, -, -, -, s14, s15, -⟩ := E.good.scales
  have hzW : (E.z : ℝ) ≤ E.t.width := by
    have : ((E.t.recipients {E.i₁}).card : ℝ) ≤ E.t.width := ((E.good.pools _ E.mem).1 E.i₁ E.mem₁).2.1
    rwa [E.size₁] at this
  have hP0 : 0 < b.P := by linarith
  have hPK : b.P^2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK : (0:ℝ) < b.K := by rw [← hPK]; positivity
  have hr : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hpow : b.P^(1/100:ℝ) ≤ b.P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP (show (1/100:ℝ) ≤ 1 by norm_num)
  have hg4 : (3:ℝ) * b.g ≤ 4 * s.g := by
    have : 3 * b.g ≤ 4 * s.g := by omega
    exact_mod_cast this
  have hgr : (s.g : ℝ) = b.g - E.z := by rw [hg, Nat.cast_sub (by omega)]
  have hW : 2 * E.t.width ≤ 32 * b.P * s.g / b.K := by
    unfold WindowMean.Tree.width
    rw [hPK, le_div_iff₀ hK, ← mul_div_assoc, div_mul_cancel₀ _ hK.ne']
    have h1 := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℝ) b.g)
    have h2 := mul_le_mul_of_nonneg_left hg4 hP0.le
    nlinarith only [h1, h2]
  refine ⟨?_, ?_, s1, ?_, ?_, by omega⟩
  · refine s14.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    change _ ≤ 32 * b.P
    linarith
  · change _ ≤ (a.r:ℝ) * (32 * b.P * s.g / b.K)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW hr.le)
    rw [hN, hgr]
    have h1 : (((univ.map E.D.label)ᶜ.card : ℕ) : ℝ) - a.r * (b.g - E.z) =
        (((univ.map E.D.label)ᶜ.card : ℕ) - a.r * b.g) + a.r * E.z := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0:ℝ) ≤ a.r * E.z by positivity)]
    nlinarith only [s15, mul_le_mul_of_nonneg_left hzW hr.le]
  · have q1 : 16 * b.K ≤ E.D.Aᶜ.card := (Nat.mul_le_mul_right _ s1).trans s5
    change 9 * b.K ≤ E.D.Aᶜ.card
    omega
  · have q2 : 16 * b.g ≤ a.r * b.g := Nat.mul_le_mul_right _ s1
    omega

end WindowLocal
