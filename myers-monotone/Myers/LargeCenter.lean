module

public import Myers.ScalarSteps
public import Myers.LargeTailSum

@[expose] public section

/-! The central square and its two margins, in the original units. -/
namespace Myers.K7
open Finset Rect

theorem R_strict (s : ℕ) (hs : 1 ≤ s) : StrictMono (R s) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  apply strictMono_nat_of_lt_succ
  intro i
  rw [R_sub,w_choose]
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

theorem step_R (s h i : ℕ) (hs : 1 ≤ s) (hi : i ≤ h) :
    Step s h (R s i) (i+1) := by
  refine ⟨by omega,fun p hp => ?_,fun p hp _ => ?_⟩
  · exact_mod_cast R_mono s (show p ≤ i by omega)
  · exact_mod_cast R_strict s hs (show i < p by omega)

theorem central_U (o : Bool) (s h m : ℕ) (hs : 1 ≤ s)
    (hm : 2*m ≤ h) (hm' : h ≤ 2*m+1) :
    2 * U o s h (R s m) = R (2*s+o.toNat) h + Z o s h (R s m) (R s m) := by
  have e := step_R s h m hs (by omega)
  have he := A_tail o s h e e (by omega)
  rw [A,I_top_R] at he
  linarith

private theorem Z_even_center (s h m : ℕ) (hm : 2*m ≤ h) :
    Ze s h (R s m) (R s m) = (R s m : ℚ)^2 := by
  rw [Ze,pow_two]
  calc
    _ = ∑ i ∈ range (h+1), dl s (R s m) i * (R s m : ℚ) := by
      apply sum_congr rfl
      intro i hi
      by_cases hi' : i ≤ m
      · rw [min_eq_left (by exact_mod_cast R_mono s (show m ≤ h-i by omega))]
      cases i with
      | zero => omega
      | succ i =>
        have hi1 : (R s m : ℚ) ≤ R s i := by exact_mod_cast R_mono s (by omega : m ≤ i)
        have hi2 : (R s m : ℚ) ≤ R s (i+1) := by exact_mod_cast R_mono s (by omega : m ≤ i+1)
        rw [dl,min_eq_left hi2,min_eq_left hi1,sub_self,zero_mul,zero_mul]
    _ = _ := by
      rw [← sum_mul,dl_sum,min_eq_left (by exact_mod_cast R_mono s (show m ≤ h by omega))]

private theorem Z_odd_center (s h m : ℕ) (hm : 2*m ≤ h) (hm' : h ≤ 2*m+1) :
    Zo s h (R s m) (R s m) =
      (R s m : ℚ)*(2*(R (s+1) m : ℚ) - (if h=2*m then R s m else 0 : ℚ)) := by
  let f (p : ℕ) := min (R s m : ℚ) (R s p) * min (R s m : ℚ) (R s (h-p))
  have left (p : ℕ) (hp : p ≤ m) : f p = (R s p : ℚ) * R s m := by
    unfold f
    rw [min_eq_right (by exact_mod_cast R_mono s hp),
      min_eq_left (by exact_mod_cast R_mono s (show m ≤ h-p by omega))]
  have right (p : ℕ) (hp : p < h-m) : f (m+1+p) = (R s (h-m-1-p) : ℚ) * R s m := by
    unfold f
    rw [min_eq_left (by exact_mod_cast R_mono s (show m ≤ m+1+p by omega)),
      min_eq_right (by exact_mod_cast R_mono s (show h-(m+1+p) ≤ m by omega)),
      show h-(m+1+p)=h-m-1-p by omega,mul_comm]
  have e : (∑ p ∈ range (m+1), (R s p : ℚ)) = R (s+1) m := by
    change _ = (w ((s+1)+1) m : ℚ)
    rw [w_succ (s+1),P,Nat.cast_sum]
  change (∑ p ∈ range (h+1), f p) = _
  rw [show h+1=(m+1)+(h-m) by omega,sum_range_add,
      sum_congr rfl (fun p hp => left p (Nat.le_of_lt_succ (mem_range.mp hp))),
      sum_congr rfl (fun p hp => right p (mem_range.mp hp)),← sum_mul,← sum_mul,
      sum_range_reflect (fun p => (R s p : ℚ)) (h-m),e]
  split
  next he =>
    rw [show h-m=m by omega]
    rw [sum_range_succ] at e
    linear_combination (R s m : ℚ) * e
  next he => rw [show h-m=m+1 by omega,e]; ring

theorem central_Z (o : Bool) (s h m : ℕ) (hm : 2*m ≤ h) (hm' : h ≤ 2*m+1) :
    Z o s h (R s m) (R s m) = if o then
      (R s m : ℚ)*(2*(R (s+1) m : ℚ) - (if h=2*m then R s m else 0 : ℚ))
      else (R s m : ℚ)^2 := by
  cases o
  · exact Z_even_center s h m hm
  · exact Z_odd_center s h m hm hm'

end Myers.K7
