module

public import Joined.ConditionalVarianceTelescope
public import Joined.FirstStopSampleMoment
public import Joined.LinearPrefixTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem uniform_history_scale {Ω H : Type*} [Fintype Ω]
    (h : Ω → H) (F : Ω → ℝ) (x : Ω) (s : ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun y => s*F y) h x =
      s*finiteHistoryAverage (fun _ => 1) F h x := by
  classical
  simp only [finiteHistoryAverage,one_mul,← mul_sum,mul_div_assoc]

/-- The terminal linear score, normalized to have the original score
as its central conditional mean, changes by the exact finite energy
of the added labels. -/
theorem centered_linear_terminal_growth {n k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : l < n) (c : Fin n → ℝ) (hc : ∑ x, c x = 0) :
    let s : ℝ := ((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ)
    (𝔼 p : Equiv.Perm (Fin n),
      (s*score c (orderedPrefix p l)-score c (orderedPrefix p k))^2) =
      ((n-k : ℕ) : ℝ)*((l-k : ℕ) : ℝ)/
        (((n : ℝ)-1)*((n-l : ℕ) : ℝ))*(∑ x, (c x)^2) := by
  classical
  intro s
  let w (_ : Equiv.Perm (Fin n)) : ℝ := 1
  let h := finiteOrderHistory (n := n) k
  let F (p : Equiv.Perm (Fin n)) := s*score c (orderedPrefix p l)
  let G (p : Equiv.Perm (Fin n)) := score c (orderedPrefix p k)
  let E := ∑ x, (c x)^2
  have hK : 0 < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  have hL : 0 < ((n-l : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-l by omega)
  have hCond (p : Equiv.Perm (Fin n)) : finiteHistoryAverage w F h p = G p := by
    unfold w F h
    rw [uniform_history_scale,centered_score_prefix_tower hkl hl.le p c hc (by omega)]
    change s*(((n-l : ℕ) : ℝ)/((n-k : ℕ) : ℝ)*G p) = G p
    unfold s
    field_simp [hK.ne',hL.ne']
  have H := finite_conditional_variance_difference w F h (fun _ => zero_le_one)
  dsimp only at H
  simp only [w,one_mul,hCond] at H
  have hNorm : (𝔼 p : Equiv.Perm (Fin n), (F p-G p)^2) =
      (𝔼 p : Equiv.Perm (Fin n), (F p)^2)-(𝔼 p : Equiv.Perm (Fin n), (G p)^2) := by
    simp only [expect_eq_sum_div_card,H,sub_div]
  have hOne (j : ℕ) (hj : 2 ≤ j) (hJn : j ≤ n) :
      (𝔼 p : Equiv.Perm (Fin n), (score c (orderedPrefix p j))^2) =
        ((j : ℝ)/n)*(1-((j : ℝ)-1)/((n : ℝ)-1))*E := by
    rw [uniform_order_prefix hJn (fun X => (score c X)^2)]
    exact slice_centered_sum_square_mean hj hJn c hc
  change (𝔼 p : Equiv.Perm (Fin n), (F p-G p)^2) = _
  rw [hNorm]
  dsimp only [F,G]
  rw [show (𝔼 p : Equiv.Perm (Fin n), (s*score c (orderedPrefix p l))^2) =
    s^2*(𝔼 p : Equiv.Perm (Fin n), (score c (orderedPrefix p l))^2) by
      simp only [mul_pow,← mul_expect]]
  rw [hOne l (by omega) hl.le,hOne k hk (by omega)]
  change _ = _*E
  unfold s
  rw [Nat.cast_sub (by omega : k ≤ n),Nat.cast_sub hl.le,Nat.cast_sub hkl]
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN' : (n : ℝ)-1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hL' : (n : ℝ)-l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hl))
  field_simp [hN,hN',hL']
  <;> ring

end WindowRanks
