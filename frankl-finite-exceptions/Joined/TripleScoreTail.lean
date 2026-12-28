module

public import Joined.LastTools.Moments
public import Joined.TrialReadMarginal
public import Joined.TripleSplitSum

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_score_tail {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P V b : ℝ) (hP : 1 ≤ P) (hV : 0 ≤ V) (i : ℤ) (f : Finset α → Finset β → Bool) :
    let m := ((A.card:ℤ)+i).toNat
    let n := ((B.card:ℤ)-i).toNat
    m ≤ Fintype.card α → n ≤ Fintype.card β →
    (m:ℝ)/Fintype.card α * (∑ x, c x^2) + (n:ℝ)/Fintype.card β * (∑ y, d y^2) ≤ V*P^2 →
    (∀ (X : Finset α) (U : Finset β), X.card = m → U.card = n → f X U = true → (i:ℝ)/P ≤ trialPartScore c d P X U + b) →
    trialAtRank A B i (fun X U => if f X U then 1 else 0) * Real.exp (2*i/P) ≤
      Real.exp (2*b+4*V*Real.exp (2*L)) := by
  intro m n hm hn hv hpass
  have hp : 0 < P := by linarith
  let a := 2/P
  let F (X : Finset α) := Real.exp (a*∑ x ∈ X, c x)
  let G (U : Finset β) := Real.exp (a*∑ y ∈ U, d y)
  let s := (m:ℝ)/Fintype.card α * (∑ x, c x^2)
  let t := (n:ℝ)/Fintype.card β * (∑ y, d y^2)
  have hF : (𝔼 X ∈ (univ : Finset α).powersetCard m, F X) ≤ Real.exp (a^2*s*Real.exp (|a| *L)) := by
    simpa only [smean,card_univ,s,F] using smean_exp_linear
      (show m ≤ (univ : Finset α).card by simpa using hm) hc (fun x _ => hbc x) a
  have hG : (𝔼 U ∈ (univ : Finset β).powersetCard n, G U) ≤ Real.exp (a^2*t*Real.exp (|a| *L)) := by
    simpa only [smean,card_univ,t,G] using smean_exp_linear
      (show n ≤ (univ : Finset β).card by simpa using hn) hd (fun y _ => hbd y) a
  have hG' : 0 ≤ 𝔼 U ∈ (univ : Finset β).powersetCard n, G U :=
    expect_nonneg fun _ _ => (Real.exp_pos _).le
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hF hG hG' (Real.exp_pos _).le) (Real.exp_pos (2*b)).le) ?_)
  · unfold trialAtRank smean
    rw [expect_mul,expect_mul,mul_expect]
    apply expect_le_expect
    intro X hX
    rw [expect_mul,mul_expect,mul_expect]
    apply expect_le_expect
    intro U hU
    dsimp only
    split
    next h =>
      have he := hpass X U (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hU).2 h
      unfold trialPartScore at he
      rw [add_div] at he
      unfold F G a
      rw [one_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      convert mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring
    next => rw [zero_mul]; unfold F G; positivity
  · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,← add_mul,← mul_add]
    have ha : |a| ≤ 2 := by
      unfold a
      rw [abs_of_pos (by positivity),div_le_iff₀ hp]
      linarith
    have hst : a^2*(s+t) ≤ 4*V := by
      refine (mul_le_mul_of_nonneg_left hv (sq_nonneg a)).trans ?_
      unfold a
      field_simp
      linarith
    gcongr

end Window.Pairs
