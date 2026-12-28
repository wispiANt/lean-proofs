module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

/-! Finite steps at the start of Lemma 33.5: estimate (6), the sum of the shifted
threshold differences at the first stop, and the local reciprocal. -/

open Finset

namespace WindowLong

/-- Estimate (6) at one aggregate and rank. `ν` is the ordinary split law, `w` the trial
weight with values in `[0,2]`, and `c` its lower bound where the contrast is small. The
trial uses the weighted law if the total weight is at least one half and `ν` otherwise. -/
theorem ordinary_split_error {Ω : Type*} (s near : Finset Ω) (hnear : near ⊆ s) (ν w : Ω → ℝ)
    (pass : Ω → Prop) [DecidablePred pass] {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hν : ∀ ω ∈ s, 0 ≤ ν ω) (hν₁ : ∑ ω ∈ s, ν ω = 1) (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (hw₁ : ∀ ω ∈ s, w ω ≤ 2) (hlow : ∀ ω ∈ near, c ≤ w ω) :
    let d := ∑ ω ∈ s, ν ω * w ω
    let law : Ω → ℝ := fun ω => if 1 / 2 ≤ d then ν ω * w ω / d else ν ω
    let p := ∑ ω ∈ s, law ω * (if pass ω then 1 else 0)
    ∑ ω ∈ near, ν ω * |p - (if pass ω then 1 else 0)| ≤ 4 / c * (p * (1 - p)) := by
  intro d law p
  have hd1 : d ≤ 2 := by
    calc d ≤ ∑ ω ∈ s, ν ω * 2 :=
          sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hw₁ ω hω) (hν ω hω)
      _ = 2 := by rw [← sum_mul, hν₁, one_mul]
  have hlaw0 : ∀ ω ∈ s, 0 ≤ law ω := by
    intro ω hω
    simp only [law]
    split
    · rename_i h; exact div_nonneg (mul_nonneg (hν ω hω) (hw ω hω)) (by linarith)
    · exact hν ω hω
  have hlaw1 : ∑ ω ∈ s, law ω = 1 := by
    simp only [law]
    split
    · rename_i h; rw [← sum_div]; exact div_self (by change d ≠ 0; linarith)
    · exact hν₁
  have hdom : ∀ ω ∈ near, ν ω ≤ 2 / c * law ω := by
    intro ω hω
    have h0 := hν ω (hnear hω)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    simp only [law]
    split
    · rename_i h
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      calc ν ω * c * d ≤ ν ω * c * 2 := by gcongr
        _ = 2 * (ν ω * c) := mul_comm _ _
        _ ≤ _ := by gcongr; exact hlow ω hω
    · linarith [mul_le_of_le_one_right h0 hc']
  have hp0 : 0 ≤ p := sum_nonneg fun ω hω => mul_nonneg (hlaw0 ω hω) (by split <;> norm_num)
  have hp1 : p ≤ 1 := by
    rw [← hlaw1]
    exact sum_le_sum fun ω hω => mul_le_of_le_one_right (hlaw0 ω hω) (by split <;> norm_num)
  have hid : ∑ ω ∈ s, law ω * |p - (if pass ω then 1 else 0)| = 2 * (p * (1 - p)) := by
    have : ∀ ω ∈ s, law ω * |p - (if pass ω then 1 else 0)| =
        p * law ω + (1 - 2 * p) * (law ω * (if pass ω then 1 else 0)) := by
      intro ω _
      split
      · rw [abs_of_nonpos (by linarith)]; ring
      · rw [sub_zero, abs_of_nonneg hp0]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hlaw1]
    change p * 1 + (1 - 2 * p) * p = _
    ring
  calc _ ≤ ∑ ω ∈ near, 2 / c * (law ω * |p - (if pass ω then 1 else 0)|) := by
        refine sum_le_sum fun ω hω => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom ω hω) (abs_nonneg _)
    _ ≤ ∑ ω ∈ s, 2 / c * (law ω * |p - (if pass ω then 1 else 0)|) :=
        sum_le_sum_of_subset_of_nonneg hnear fun ω hω _ =>
          mul_nonneg (by positivity) (mul_nonneg (hlaw0 ω hω) (abs_nonneg _))
    _ = _ := by rw [← mul_sum, hid]; ring

/-- `I_{z-T} - I_z` summed over a window containing the stop. The terms have equal sign
and number `|T|`, so replacing the weights by a constant costs `|T|` times the error. -/
theorem threshold_shift_sum (R T : ℤ) (hT : |T| ≤ R) (g : ℤ → ℝ) (d ε : ℝ)
    (hg : ∀ z ∈ Icc (-R) R, |g z - d| ≤ ε) :
    |∑ z ∈ Icc (-R) R, ((if z - T ≤ 0 then 1 else 0) - (if z ≤ 0 then 1 else 0)) * g z - T * d| ≤
      |(T : ℝ)| * ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp hT
  rcases le_total 0 T with h | h
  · have e : ∑ z ∈ Icc (-R) R,
        ((if z - T ≤ 0 then (1 : ℝ) else 0) - (if z ≤ 0 then 1 else 0)) * g z =
        ∑ z ∈ Ioc 0 T, g z := by
      rw [← sum_subset (s₁ := Ioc 0 T)]
      · refine sum_congr rfl fun z hz => ?_
        have := mem_Ioc.mp hz
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
      · intro z hz; have := mem_Ioc.mp hz; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro z _ hz
        by_cases h0 : z ≤ 0
        · rw [ite_eq_left (by omega), ite_eq_left h0]; ring
        · have : ¬ z ≤ T := fun h => hz (mem_Ioc.mpr ⟨by omega, h⟩)
          rw [ite_eq_right (by omega), ite_eq_right h0]; ring
    have hcard : ((Ioc 0 T).card : ℝ) = T := by
      rw [Int.card_Ioc]
      have : (((T - 0).toNat : ℤ) : ℝ) = T := by rw [Int.toNat_of_nonneg (by omega)]; simp
      exact_mod_cast this
    have hT' : (0 : ℝ) ≤ T := by exact_mod_cast h
    rw [e, abs_of_nonneg hT', ← hcard, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const,
      ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => hg z (by
      have := mem_Ioc.mp hz; exact mem_Icc.mpr ⟨by omega, by omega⟩))
  · have e : ∑ z ∈ Icc (-R) R,
        ((if z - T ≤ 0 then (1 : ℝ) else 0) - (if z ≤ 0 then 1 else 0)) * g z =
        ∑ z ∈ Ioc T 0, -g z := by
      rw [← sum_subset (s₁ := Ioc T 0)]
      · refine sum_congr rfl fun z hz => ?_
        have := mem_Ioc.mp hz
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      · intro z hz; have := mem_Ioc.mp hz; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro z _ hz
        by_cases h0 : z ≤ 0
        · have : z ≤ T := by by_contra h; exact hz (mem_Ioc.mpr ⟨by omega, h0⟩)
          rw [ite_eq_left (by omega), ite_eq_left h0]; ring
        · rw [ite_eq_right (by omega), ite_eq_right h0]; ring
    have hcard : ((Ioc T 0).card : ℝ) = -T := by
      rw [Int.card_Ioc]
      have : (((0 - T).toNat : ℤ) : ℝ) = -T := by rw [Int.toNat_of_nonneg (by omega)]; simp
      exact_mod_cast this
    have hT' : (T : ℝ) ≤ 0 := by exact_mod_cast h
    rw [e, abs_of_nonpos hT', show (T : ℝ) * d = (-T : ℝ) * (-d) by ring, ← hcard,
      ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [show -g z - -d = -(g z - d) by ring, abs_neg]
    exact hg z (by have := mem_Ioc.mp hz; exact mem_Icc.mpr ⟨by omega, by omega⟩)

/-- The local reciprocal, zero off the support of the cutoff `β`. -/
noncomputable def localReciprocal (β d : ℝ → ℝ) (x : ℝ) : ℝ := if β x = 0 then 0 else β x / d x

/-- Where the cutoff is one and `d ≥ 1/2` it recovers the stop up to twice the error. -/
theorem local_reciprocal_recovers {β d : ℝ → ℝ} {x G T e : ℝ} (hβ : β x = 1)
    (hd : 1 / 2 ≤ d x) (hG : |G - T * d x| ≤ e) : |localReciprocal β d x * G - T| ≤ 2 * e := by
  have h0 : 0 < d x := by linarith
  unfold localReciprocal
  rw [ite_eq_right (by rw [hβ]; norm_num), hβ,
    show 1 / d x * G - T = (G - T * d x) / d x by field_simp, abs_div, abs_of_pos h0,
    div_le_iff₀ h0]
  have : 0 ≤ e := (abs_nonneg _).trans hG
  nlinarith only [hG, hd, this]

end WindowLong
