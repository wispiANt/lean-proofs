module

public import Myers.RectRegion
public import Myers.Kernel

@[expose] public section

namespace Myers.K7
open Finset Rect

theorem I_top_R (o : Bool) (s h : ℕ) : I o s h (h+1) = R (2*s+o.toNat) h := by
  rw [I, R, show 2*s+o.toNat+1=(s+1)+(s+o.toNat) by omega,
      ← Pit_w (s+1) (s+o.toNat), Pit_eq_sum]

theorem w_at_zero (s : ℕ) : w s 0 = 1 := by
  cases s
  · rfl
  · rw [w_choose]; simp

def excess (o : Bool) (s h l : ℕ) := ∑ j ∈ range l, R (s+o.toNat) j * w s (h-j)

theorem I_excess (o : Bool) (s h l : ℕ) (hl : l ≤ h) :
    I o s h (h+1) = I o s h (h-l) + R s (h-l) * R (s+o.toNat) l + excess o s h l := by
  induction l with
  | zero =>
    simp only [I,excess,Nat.sub_zero,Finset.sum_range_succ, Nat.sub_self,
      R,w_at_zero,sum_range_zero,add_zero]
  | succ l ih =>
    specialize ih (by omega)
    rw [ih,show h-l=h-(l+1)+1 by omega]
    simp only [I,excess,Finset.sum_range_succ,show h-(h-(l+1))=l+1 by omega,
      R_sub,show h-l=h-(l+1)+1 by omega]
    ring

theorem excess_mono (o : Bool) (s h k l : ℕ) (hs : 1 ≤ s) (hkh : k ≤ h) :
    excess o s k l ≤ excess o s h l := by
  apply sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  exact w_mono s (by omega)

end Myers.K7
