module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.PartitionLinearRemainder
public import Joined.PartitionProductAssociation

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partitionMean_const {V W : Finset ℕ} {k l : ℕ} (hk : k ≤ V.card) (hl : l ≤ W.card)
    (c : ℝ) : partitionMean V W k l (fun _ _ => c) = c := by
  simp only [partitionMean, avg_const hl, avg_const hk]

theorem partition_abs_mean_bound {V W : Finset ℕ} {k l : ℕ} (hk : k ≤ V.card) (hl : l ≤ W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l (fun A B => |F A B|) ≤
      Real.sqrt (partitionMean V W k l (fun A B => F A B ^ 2)) := by
  let m := partitionMean V W k l (fun A B => |F A B|)
  let q := partitionMean V W k l (fun A B => F A B ^ 2)
  have hq : 0 ≤ q := partitionMean_nonneg (fun _ _ => sq_nonneg _)
  have hm : 0 ≤ m := partitionMean_nonneg (fun _ _ => abs_nonneg _)
  have he (A B : Finset ℕ) : (|F A B|-m)^2 =
      F A B ^ 2 - (2*m)*|F A B| + m^2 := by
    rw [← sq_abs (F A B)] at *
    ring
  have h := partitionMean_nonneg (V := V) (W := W) (k := k) (l := l)
    (fun A B => sq_nonneg (|F A B|-m))
  simp_rw [he, partitionMean_add, partitionMean_sub, partitionMean_mul, partitionMean_const hk hl] at h
  change 0 ≤ q-(2*m)*m+m^2 at h
  change m ≤ Real.sqrt q
  nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]

theorem partition_weighted_pick {V W : Finset ℕ} {k l : ℕ}
    (w d : Finset ℕ → Finset ℕ → ℝ) (hw : ∀ A B, 0 ≤ w A B)
    (hpos : 0 < partitionMean V W k l w) {u : ℝ}
    (h : partitionMean V W k l (fun A B => w A B * d A B) ≤ u * partitionMean V W k l w) :
    ∃ A ⊆ V, A.card = k ∧ ∃ B ⊆ W, B.card = l ∧ 0 < w A B ∧ d A B ≤ u := by
  by_contra! hn
  let e (A B : Finset ℕ) := w A B * (d A B-u)
  have he : partitionMean V W k l e ≤ 0 := by
    have hfun : e = fun A B => w A B*d A B - u*w A B := by funext A B; dsimp only [e]; ring
    rw [hfun, partitionMean_sub, partitionMean_mul]
    linarith
  have hp (A : Finset ℕ) (hA : A ∈ V.powersetCard k)
      (B : Finset ℕ) (hB : B ∈ W.powersetCard l) : 0 ≤ e A B := by
    by_cases hwa : 0 < w A B
    · refine mul_nonneg hwa.le (sub_nonneg.mpr (le_of_lt ?_))
      exact hn A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2 B
        (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2 hwa
    · have hz : w A B = 0 := le_antisymm (le_of_not_gt hwa) (hw A B)
      simp [e,hz]
  obtain ⟨A,hA,hpA⟩ : ∃ A ∈ V.powersetCard k, 0 < avg W l (w A) := by
    by_contra! hh
    have : partitionMean V W k l w ≤ 0 := by
      unfold partitionMean avg
      apply div_nonpos_of_nonpos_of_nonneg
      · exact sum_nonpos fun A ha => by simpa only [avg] using hh A ha
      · positivity
    exact hpos.not_ge this
  obtain ⟨B,hB,hwB⟩ : ∃ B ∈ W.powersetCard l, 0 < w A B := by
    by_contra! hh
    have : avg W l (w A) ≤ 0 := by
      unfold avg
      exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos hh) (by positivity)
    exact hpA.not_ge this
  have hAB : 0 < e A B := mul_pos hwB (sub_pos.mpr
    (hn A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2 B
      (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2 hwB))
  have hs : 0 < partitionMean V W k l e := by
    have hv := (mem_powersetCard.mp hA).1
    have hW := (mem_powersetCard.mp hB).1
    have hk : k ≤ V.card := (mem_powersetCard.mp hA).2 ▸ card_le_card hv
    have hl : l ≤ W.card := (mem_powersetCard.mp hB).2 ▸ card_le_card hW
    refine div_pos (lt_of_lt_of_le ?_ (single_le_sum ?_ hA)) (choose_pos' hk)
    · exact div_pos (hAB.trans_le (single_le_sum (fun B hB => hp A hA B hB) hB)) (choose_pos' hl)
    · exact fun A hA => avg_nonneg fun B hB hc => hp A hA B (mem_powersetCard.mpr ⟨hB,hc⟩)
  exact hs.not_ge he

/-- The numerical selection in the low-link case, after the rare bad
deletions have been bounded. A quadratic inequality pays for the loss of
the score on discarded rows using only their probability. -/
theorem partition_low_selection {V W : Finset ℕ} {k l : ℕ}
    (hk : k ≤ V.card) (hl : l ≤ W.card)
    (F L ρ : Finset ℕ → Finset ℕ → ℝ) (bad : Finset ℕ → Finset ℕ → Prop)
    [∀ A B, Decidable (bad A B)] {b h K T : ℝ}
    (hh : 2 ≤ h) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hb : partitionMean V W k l F = b) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/4) (hb₂ : 1/h ≤ b)
    (hbad : partitionMean V W k l (fun A B => if bad A B then 1 else 0) ≤ K/h^2)
    (hsmall : 3*(K/h^2) ≤ 1/4)
    (hρ : partitionMean V W k l (fun A B => |ρ A B|) ≤ T * Real.sqrt b / h^2)
    (hweight : partitionMean V W k l (fun A B =>
      (1-F A B) * (1+2*(if 0 < L A B then 1 else 0)) * L A B) ≥
      partitionMean V W k l (fun A B => L A B ^ 2)) :
    ∃ A ⊆ V, A.card = k ∧ ∃ B ⊆ W, B.card = l ∧ F A B = 0 ∧ ¬ bad A B ∧
      b - L A B/(h-1) + ρ A B ≤ b + (9*K+6*T)*Real.sqrt b/h^2 := by
  let w (A B : Finset ℕ) := (1-F A B) * (1+2*(if 0 < L A B then 1 else 0))
  let W' (A B : Finset ℕ) := if bad A B then 0 else w A B
  let I (A B : Finset ℕ) : ℝ := if bad A B then 1 else 0
  have hw (A B : Finset ℕ) : 0 ≤ w A B ∧ w A B ≤ 3 ∧ 1-F A B ≤ w A B := by
    rcases hF A B with h | h <;> by_cases hl : 0 < L A B <;> norm_num [w,h,hl]
  have hW (A B : Finset ℕ) : 0 ≤ W' A B ∧ W' A B ≤ 3 := by
    by_cases h : bad A B <;> simp [W',h,(hw A B).1,(hw A B).2.1]
  have hμ : (1/2 : ℝ) ≤ partitionMean V W k l W' := by
    have he (A B : Finset ℕ) : 1-F A B-3*I A B ≤ W' A B := by
      by_cases h : bad A B
      · rcases hF A B with hf | hf <;> norm_num [I,W',h,hf]
      · simpa [I,W',h] using (hw A B).2.2
    have hm := partitionMean_mono (V := V) (W := W) (k := k) (l := l) he
    simp only [partitionMean_sub, partitionMean_mul, partitionMean_const hk hl, hb] at hm
    linarith
  have hscore : -(9/4)*(K/h^2) ≤ partitionMean V W k l (fun A B => W' A B * L A B) := by
    have he (A B : Finset ℕ) :
        w A B * L A B ≤ W' A B * L A B + L A B ^ 2 + (9/4)*I A B := by
      by_cases hx : bad A B
      · simp only [W',I,hx,ite_true,zero_mul,zero_add,mul_one]
        have hh₀ := mul_le_mul_of_nonneg_left (le_abs_self (L A B)) (hw A B).1
        have hh₁ := mul_le_mul_of_nonneg_right (hw A B).2.1 (abs_nonneg (L A B))
        nlinarith [sq_nonneg (|L A B|-3/2), sq_abs (L A B)]
      · simp only [W',I,hx,ite_false,mul_zero,add_zero]
        linarith [sq_nonneg (L A B)]
    have hm := partitionMean_mono (V := V) (W := W) (k := k) (l := l) he
    simp only [partitionMean_add, partitionMean_mul] at hm
    change partitionMean V W k l (fun A B => w A B * L A B) ≥ _ at hweight
    linarith
  have herr : partitionMean V W k l (fun A B => W' A B * ρ A B) ≤ 3*T * Real.sqrt b/h^2 := by
    have he (A B : Finset ℕ) : W' A B * ρ A B ≤ 3*|ρ A B| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hW A B).1).trans
        (mul_le_mul_of_nonneg_right (hW A B).2 (abs_nonneg _))
    have hm := partitionMean_mono (V := V) (W := W) (k := k) (l := l) he
    rw [partitionMean_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring))
  have hsq : 1/h ≤ Real.sqrt b := by
    have hi : 0 ≤ 1/h := by positivity
    have he : 1/h ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [Real.sq_sqrt hb₀, Real.sqrt_nonneg b, mul_nonneg hi (sub_nonneg.mpr he)]
  have hden : (1 : ℝ)/(h-1) ≤ 2*Real.sqrt b := by
    have he : (1 : ℝ)/(h-1) ≤ 2/h := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact he.trans (by rw [show 2 / h = 2*(1/h) by ring]; exact mul_le_mul_of_nonneg_left hsq (by norm_num))
  let d (A B : Finset ℕ) := -L A B/(h-1) + ρ A B
  let u := (9*K+6*T)*Real.sqrt b/h^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have htot : partitionMean V W k l (fun A B => W' A B * d A B) ≤
      u * partitionMean V W k l W' := by
    have he : (fun A B => W' A B * d A B) = fun A B =>
        (-(1/(h-1))) * (W' A B * L A B) + W' A B * ρ A B := by funext A B; dsimp [d]; ring
    rw [he, partitionMean_add, partitionMean_mul]
    have hcoef : 0 ≤ 1/(h-1) := div_nonneg (by norm_num) (by linarith)
    have hscore' := mul_le_mul_of_nonpos_left hscore (neg_nonpos.mpr hcoef)
    have hterm := mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ (9/4 : ℝ)*(K/h^2))
    calc
      _ ≤ -(1/(h-1)) * (-(9/4)*(K/h^2)) + 3*T*Real.sqrt b/h^2 := add_le_add hscore' herr
      _ = (1/(h-1)) * ((9/4)*(K/h^2)) + 3*T*Real.sqrt b/h^2 := by ring
      _ ≤ 2*Real.sqrt b*((9/4)*(K/h^2)) + 3*T*Real.sqrt b/h^2 := add_le_add hterm le_rfl
      _ = u * (1/2) := by dsimp [u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hμ hu
  obtain ⟨A,hA,ha,B,hB,hb',hw',hd⟩ := partition_weighted_pick W' d
    (fun A B => (hW A B).1) (by linarith [hμ]) htot
  have hbad' : ¬ bad A B := by intro h; simp [W',h] at hw'
  have htrue : F A B = 0 := (hF A B).resolve_right (fun h => by simp [W',hbad',w,h] at hw')
  refine ⟨A,hA,ha,B,hB,hb',htrue,hbad',?_⟩
  change -L A B/(h-1) + ρ A B ≤ u at hd
  rw [neg_div] at hd
  change b - L A B/(h-1) + ρ A B ≤ b + u
  rw [sub_eq_add_neg, add_assoc]
  exact add_le_add le_rfl hd

end WindowCompare
