module

public import Unequal.Estimates
public import Many.Ratios
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SetFamily.LYM

@[expose] public section

/-! Scalar facts about one row, and layer densities. -/

open Finset EMC
namespace Unequal
open ThreeWise (bin bin_pos odds count)
variable {n k a s : ℕ} {w x A B h : ℝ}

/-- Layer sizes above rank `k` grow at most by the inverse odds. -/
theorem up (hk : k < n) (hs : k+s ≤ n) : bin n (k+s)*odds n k^s ≤ bin n k := by
  have hp : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have o0 : 0 ≤ odds n k := div_nonneg (Nat.cast_nonneg _) hp.le
  induction s with
  | zero => simp
  | succ s ih =>
    have e : bin n (k+s+1)*((k+s:ℕ)+1:ℝ) = bin n (k+s)*((n:ℝ)-(k+s:ℕ)) := by
      unfold bin
      rw [← Nat.cast_sub (show k+s ≤ n by omega)]
      exact_mod_cast Nat.choose_succ_right_eq n (k+s)
    push_cast at e
    have b0 := (bin_pos (show k+s ≤ n by omega)).le
    have b1 := (bin_pos (show k+s+1 ≤ n by omega)).le
    have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
    have step : bin n (k+s+1)*odds n k ≤ bin n (k+s) := by
      unfold odds
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith [mul_nonneg b1 s0, mul_nonneg b0 s0]
    rw [pow_succ', ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right step (pow_nonneg o0 _)).trans (ih (by omega))

/-- In a downward closed family layer densities do not increase with the rank. -/
theorem density_le {E : EF.Family n} (hd : EF.Downward E) (hs : k+s ≤ n) :
    (count E (k+s):ℝ)/bin n (k+s) ≤ (count E k:ℝ)/bin n k := by
  induction s with
  | zero => simp
  | succ s ih =>
    refine le_trans ?_ (ih (by omega))
    have sz : ((layer (k+(s+1)) univ ∩ E : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized
        (k+(s+1)) := fun X hX => (mem_powersetCard.mp (mem_inter.mp (mem_coe.mp hX)).1).2
    have l := Finset.local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ)
      (show k+(s+1) ≠ 0 by omega) sz
    rw [Fintype.card_fin, show k+(s+1)-1 = k+s by omega] at l
    refine l.trans (div_le_div_of_nonneg_right ?_ (bin_pos (by omega)).le)
    unfold count
    norm_cast
    apply card_le_card
    intro Y hY
    obtain ⟨X,hX,i,hi,rfl⟩ := mem_shadow_iff.mp hY
    obtain ⟨h1,h2⟩ := mem_inter.mp hX
    refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hd X h2 _ (erase_subset _ _)⟩
    rw [card_erase_of_mem hi,(mem_powersetCard.mp h1).2]; omega

theorem odds_nonneg (hk : k < n) : 0 ≤ odds n k :=
  div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hk)).le

theorem odds_mul (hk : k < n) {c : ℝ} (h : (k:ℝ) ≤ c*((n:ℝ)-k)) : odds n k ≤ c :=
  (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hk))).mpr h

/-- Everything needed about the odds `Q` of the cap of a row, before the rank bound. -/
theorem row_numbers {q : ℝ} (hw : 0 < w) (ew : w = q/(1-q)) (x1 : x < 27/250) (A0 : 0 < A)
    (A1 : A < 28/125) (hA : A = x*w*(1-A)) (hh : h = min (A/(27/50)) (3/10))
    (hB : B < 27/100) (row : Row B A q a) (kn : (k:ℝ) < h*n) :
    k < n ∧ odds n k ≤ 10/7*h ∧ odds n k ≤ 6/25*w ∧ w*odds n k^a ≤ 31/100 ∧
      A ≤ 27/100*a/(a+2) := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h3 : h ≤ 3/10 := hh ▸ min_le_right _ _
  have h5 : h ≤ A/(27/50) := hh ▸ min_le_left _ _
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have kn3 := mul_le_mul_of_nonneg_right h3 n0
  have np : (0:ℝ) < n := by
    rcases n0.eq_or_lt with e | e
    · rw [← e] at kn; simp at kn; linarith
    · exact e
  have lt : k < n := by exact_mod_cast (show (k:ℝ) < n by linarith)
  have hp : 0 < h := by
    by_contra! hn
    nlinarith
  have dk : 0 < (n:ℝ)-k := by linarith
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast row.one
  have Q0 := odds_nonneg lt
  have Aa : A ≤ 27/100*a/(a+2) := by
    rw [le_div_iff₀ (by linarith)]
    have := row.high
    nlinarith
  have wA : A < 27/250*(w*(1-A)) := by
    have := mul_lt_mul_of_pos_right x1 (mul_pos hw (show 0 < 1-A by linarith))
    linarith
  have Qw : odds n k ≤ 6/25*w := by
    apply odds_mul lt
    have key : h ≤ 6/25*w*(1-h) := by
      apply le_of_mul_le_mul_left _ (show 0 < 27/250*(1-A) by linarith)
      have m := mul_le_mul_of_nonneg_right wA.le (show 0 ≤ 6/25*(1-h) by linarith)
      have g : 27/250*(1-A)*h ≤ A*(6/25*(1-h)) := by
        rcases min_choice (A/(27/50)) (3/10) with e | e
        · have eA : A = 27/50*h := by rw [hh, e]; ring
          rw [eA]; nlinarith
        · have eh : h = 3/10 := hh.trans e
          rw [eh] at h5 ⊢; linarith
      linarith
    have := mul_le_mul_of_nonneg_right key np.le
    nlinarith
  have Qh : odds n k ≤ 10/7*h := by
    apply odds_mul lt
    nlinarith
  have Q3 : odds n k ≤ 3/7 := by linarith
  have Qa : odds n k ≤ a/(a+4) := by
    apply odds_mul lt
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h6 : h*(2*(a+2)) ≤ a := by
      have := mul_le_mul_of_nonneg_right h5 (show (0:ℝ) ≤ 2*(a+2) by linarith)
      have := (le_div_iff₀ (show (0:ℝ) < a+2 by linarith)).mp Aa
      linarith
    have := mul_le_mul_of_nonneg_right h6 np.le
    have := mul_lt_mul_of_pos_right kn (show (0:ℝ) < 2*(a+2) by linarith)
    nlinarith
  refine ⟨lt, Qh, Qw, ?_, Aa⟩
  have use {L R : ℝ} (l : w ≤ L) (r : odds n k ≤ R) (b : L*R^a ≤ 31/100) :
      w*odds n k^a ≤ 31/100 :=
    (mul_le_mul l (pow_le_pow_left₀ Q0 r _) (by positivity) (hw.le.trans l)).trans b
  by_cases a5 : a ≤ 5
  · have s := row.small a5
    rw [← ew] at s
    have := row.one
    interval_cases a
    · exact use s Qa (by norm_num)
    · exact use s Qa (by norm_num)
    · exact use s Q3 (by norm_num)
    · exact use s Q3 (by norm_num)
    · exact use s Q3 (by norm_num)
  · have l := row.large
    rw [← ew] at l
    refine use l Q3 ?_
    have t : ∀ b : ℕ, 6 ≤ b → 3*((b:ℝ)+2)*(3/7)^b ≤ 31/100 := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => norm_num
      | succ b hb ih =>
        have : (0:ℝ) ≤ b := Nat.cast_nonneg _
        push_cast
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right (show 3*((b:ℝ)+1+2)*(3/7) ≤ 3*(b+2) by linarith)
          (show (0:ℝ) ≤ (3/7)^b by positivity)
        linarith
    exact t a (by omega)

theorem exp_product : Real.exp (155/483) ≤ 69/50 := by
  have := Real.exp_bound' (x := 155/483) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine this.trans ?_
  norm_num [sum_range_succ, Nat.factorial]

end Unequal
