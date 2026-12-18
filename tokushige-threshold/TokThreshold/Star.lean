module

public import TokThreshold.Structure
public import TokThreshold.Interpolation
public import EF.Biased
public import EF.Optimizers

@[expose] public section

/-! The two diagonal EF inputs, including small ground sets and the endpoint. -/
open Finset EF
namespace TokThreshold
variable {n t : ℕ} {p : ℝ} {A : Family n}

theorem threshold_three (hp : 0 < p) (hh : p ≤ 1/2) :
    threshold p 3 = 1/p^2 + 1/p - 2 := by
  have hq : 0 < 1-p := by linarith
  unfold threshold odds
  field_simp
  ring

theorem critical_range (ht : 4 ≤ t) : 0 < critical t ∧ critical t ≤ 1/2 := by
  have h : (5 : ℝ) ≤ Real.sqrt (4*(t : ℝ)+9) :=
    Real.le_sqrt_of_sq_le (by have : (4 : ℝ) ≤ t := by exact_mod_cast ht
                              linarith)
  have hp : 0 < Real.sqrt (4*(t : ℝ)+9)-1 := by linarith
  unfold critical
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem critical_eq (ht : 4 ≤ t) : (t : ℝ) = 1/(critical t)^2 + 1/critical t - 2 := by
  have he := Real.sq_sqrt (show 0 ≤ 4*(t : ℝ)+9 by positivity)
  have hn : Real.sqrt (4*(t : ℝ)+9)-1 ≠ 0 := by
    intro h
    have hp := (critical_range ht).1
    simp [critical,h] at hp
  unfold critical
  field_simp
  rw [mul_comm (4:ℝ)] at he
  nlinarith

theorem star_bound (ht : 1 ≤ t) (hp : 0 < p) (hh : p ≤ 1/2)
    (hd : (t : ℝ) ≤ 1/p^2 + 1/p - 2) (h : Triple t A) : μ p A ≤ p^t := by
  by_cases ha : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ha,μ,sum_empty]
    exact pow_nonneg hp.le _
  obtain ⟨X,hX⟩ := ha
  have hn : t ≤ n := (triple_iff.mp h X hX X hX X hX).trans
    (by simpa using card_le_univ (X ∩ X ∩ X))
  let g := single (odds p) 3 n t
  have he : g 0 = best ((n-t)/3) g := by
    by_cases hu : 3 ≤ n-t
    · rw [← threshold_three hp hh] at hd
      exact (mem_filter.mp (((EF.optimizers 3 n t (by decide) ht hn p hp hh).2.2.2 hu).2.1.mpr hd)).2
    rw [show (n-t)/3 = 0 by omega]
    simp [best]
  refine ((EF.biased_theorem 3 n t (by decide) ht hn p hp hh).2 A h).1.trans_eq ?_
  change p^n * best ((n-t)/3) g = _
  rw [← he]
  simp only [g,single,Nat.mul_zero,Nat.sub_zero,Nat.add_zero,Nat.zero_add,S,sum_range_one,
    Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  rw [odds,show 1+(1-p)/p = 1/p by field_simp; ring,div_pow,one_pow]
  conv_lhs =>
    lhs
    rw [← Nat.add_sub_of_le hn, pow_add]
  field_simp

theorem star_two (hp : 0 < p) (hh : p ≤ 1/2) (h : Triple 2 A) : μ p A ≤ p^2 := by
  apply star_bound (by decide) hp hh _ h
  have hv : 2 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  have hw : 4 ≤ 1/p^2 := by rw [← one_pow 2, ← div_pow]; nlinarith
  push_cast
  linarith

theorem strongPair (ht : 4 ≤ t) (hp : 0 < p) (hb : p ≤ critical t)
    (h : Triple t A) (inc : Increasing A) (pair : Pair (t+2) A) :
    μ p A ≤ fMass t p := by
  obtain ⟨hb0,hb1⟩ := critical_range ht
  have hi := interpolation n (t+2) A inc pair p (critical t) hp hb hb1
  have hs := star_bound (by omega : 1 ≤ t) hb0 hb1 (critical_eq ht).le h
  refine hi.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (p/critical t)^(t+2))).trans ?_)
  have he : 1/(critical t)^2 = (t:ℝ)+3-((t:ℝ)+2)*critical t := by
    have ht' := critical_eq ht
    field_simp at ht' ⊢
    nlinarith [congrArg (fun x : ℝ => x * critical t) ht']
  calc
    _ = p^(t+2)*(1/(critical t)^2) := by rw [div_pow,pow_add (critical t)]; field_simp
    _ ≤ _ := by
      rw [he,fMass]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left hb (by positivity)) _) (by positivity)
end TokThreshold
