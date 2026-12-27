module
public import OneSixteenth.Integrals.Cot

@[expose] public section

/-! Step 2: periodization. For `g ≥ 0`, measurable, `π`-periodic and symmetric under
`x ↦ π - x`, `∫_{t>0} g t / t² = (1/2) ∫_{(0,π)} g x / sin² x` (as lower integrals). -/

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace FangHuang.SG.Int

lemma Ioi_eq_iUnion : Ioi (0:ℝ) = ⋃ k : ℕ, Ioc (k * π) ((k + 1) * π) := by
  have hpi := Real.pi_pos
  ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht
    set n := ⌈t / π⌉₊
    have hn1 : t / π ≤ n := Nat.le_ceil _
    have hn0 : 0 < n := Nat.ceil_pos.mpr (by positivity)
    have hn2 : (n:ℝ) - 1 < t / π := by
      have := Nat.ceil_lt_add_one (show 0 ≤ t / π by positivity); linarith
    refine ⟨n - 1, ?_, ?_⟩
    · rw [Nat.cast_sub hn0]; push_cast
      rw [lt_div_iff₀ hpi] at hn2; linarith
    · rw [Nat.cast_sub hn0]; push_cast
      rw [div_le_iff₀ hpi] at hn1; linarith
  · rintro ⟨k, hk, -⟩
    have := k.cast_nonneg (α := ℝ); nlinarith

lemma disj_Ioc : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc ((k:ℝ) * π) ((k + 1) * π)) := by
  have hpi := Real.pi_pos
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨a1, a2⟩ ⟨b1, b2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have : ((i:ℝ) + 1) ≤ j := by exact_mod_cast h
    nlinarith
  · have : ((j:ℝ) + 1) ≤ i := by exact_mod_cast h
    nlinarith

lemma shift_Ioc (f : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ t in Ioc c (π + c), f t = ∫⁻ x in Ioc 0 π, f (x + c) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self _ c]
  congr 1; ext x
  simp only [indicator, mem_Ioc]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨by linarith [h1.1], by linarith [h1.2]⟩ h2
  · exact absurd ⟨by linarith [h2.1], by linarith [h2.2]⟩ h1
  · rfl

lemma reflect_Ioc (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioc 0 π, f x = ∫⁻ x in Ioc 0 π, f (π - x) := by
  rw [show ∫⁻ x in Ioc 0 π, f (π - x) = ∫⁻ x in Ico 0 π, f (π - x) from
    setLIntegral_congr Ico_ae_eq_Ioc.symm]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_sub_left_eq_self _ π]
  congr 1; ext x
  simp only [indicator, mem_Ioc, mem_Ico]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨by linarith [h1.2], by linarith [h1.1]⟩ h2
  · exact absurd ⟨by linarith [h2.2], by linarith [h2.1]⟩ h1
  · rfl

variable {g : ℝ → ℝ}

lemma periodic_nat (hper : ∀ x, g (x + π) = g x) (x : ℝ) (k : ℕ) : g (x + k * π) = g x := by
  induction k with
  | zero => simp
  | succ k ih => rw [show x + ((k+1:ℕ):ℝ)*π = (x + k*π) + π by push_cast; ring, hper, ih]

theorem periodize (hm : Measurable g) (hpos : ∀ x, 0 ≤ g x) (hper : ∀ x, g (x + π) = g x)
    (hrefl : ∀ x, g (π - x) = g x) :
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (g t / t ^ 2) =
      ∫⁻ x in Ioo 0 π, ENNReal.ofReal (g x / Real.sin x ^ 2) := by
  have hpi := Real.pi_pos
  rw [Ioi_eq_iUnion, lintegral_iUnion (fun _ => measurableSet_Ioc) disj_Ioc]
  have hk : ∀ k : ℕ, ∫⁻ t in Ioc ((k:ℝ) * π) ((k + 1) * π), ENNReal.ofReal (g t / t ^ 2) =
      ∫⁻ x in Ioc 0 π, ENNReal.ofReal (g x / (x + k * π) ^ 2) := by
    intro k
    rw [show ((k:ℝ) + 1) * π = π + k * π by ring, shift_Ioc]
    simp_rw [periodic_nat hper]
  have hk' : ∀ k : ℕ, ∫⁻ x in Ioc 0 π, ENNReal.ofReal (g x / (x + k * π) ^ 2) =
      ∫⁻ x in Ioc 0 π, ENNReal.ofReal (g x / (x - (k + 1) * π) ^ 2) := by
    intro k
    rw [reflect_Ioc]
    congr 1; ext x
    rw [hrefl]; congr 2; ring
  simp_rw [hk]
  have hadd : ∀ k : ℕ, (∫⁻ x in Ioc 0 π, ENNReal.ofReal (g x / (x + k * π) ^ 2)) +
      ∫⁻ x in Ioc 0 π, ENNReal.ofReal (g x / (x + k * π) ^ 2) =
      ∫⁻ x in Ioc 0 π, (ENNReal.ofReal (g x / (x + k * π) ^ 2) +
        ENNReal.ofReal (g x / (x - (k + 1) * π) ^ 2)) := by
    intro k
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (g x / (x + k * π) ^ 2) :=
      (hm.div ((measurable_id.add_const _).pow_const 2)).ennreal_ofReal
    rw [lintegral_add_left hmeas, hk' k]
  rw [two_mul, ← ENNReal.tsum_add]
  rw [tsum_congr hadd]
  rw [← lintegral_tsum (fun k => by
    apply Measurable.aemeasurable
    exact (hm.div ((measurable_id.add_const _).pow_const 2)).ennreal_ofReal.add
      (hm.div ((measurable_id.sub_const _).pow_const 2)).ennreal_ofReal)]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hs := (hasSum_inv_sin_sq hx.1 hx.2).mul_left (g x)
  have hnn : ∀ k : ℕ, 0 ≤ g x / (x + k * π) ^ 2 := fun k => div_nonneg (hpos x) (sq_nonneg _)
  have hnn' : ∀ k : ℕ, 0 ≤ g x / (x - (k + 1) * π) ^ 2 :=
    fun k => div_nonneg (hpos x) (sq_nonneg _)
  simp_rw [← ENNReal.ofReal_add (hnn _) (hnn' _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => add_nonneg (hnn k) (hnn' k))]
  · congr 1
    convert hs.tsum_eq using 1
    · congr 1; ext k; ring
    · ring
  · convert hs.summable using 1; ext k; ring

end FangHuang.SG.Int
