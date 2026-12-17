module
public import Biclique.Residual
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s n d D : ℕ} {X Y : Family B}

/-- L and P are twice the row charges. The left rounding loss is
bounded by 1/100 of k/s in the undoubled charge since h ≤ 3s. -/
structure Ledger (r s k h u a t L P : ℕ) : Prop where
  cap : L + P ≤ 4*k
  left : (100*r*h + 10*u)*k ≤ 50*r*s*(L + 6*r) + r*k
  right : (8*s*a + t)*k ≤ 4*r*s*(P + 30*r^2)

theorem force_charges {k h u a t L P : ℕ} {Good : Prop}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (big : 50*r*s*(6*r+30*r^2) < k)
    (cost : Ledger r s k h u a t L P)
    (left : (Good ∧ 2*k ≤ L+6*r) ∨ s < h ∨
      (h < s ∧ 500*r*(s-h) ≤ u) ∨ (h = s ∧ r ≤ 2*u))
    (right : a < r → 900*s*(r-a) ≤ t) :
    Good ∧ a = r ∧ t = 0 := by
  have pos : 0 < k := by omega
  have rs : 0 < r*s := Nat.mul_pos hr hs
  have base : 8*s*r ≤ 8*s*a+t := by
    by_cases b : a < r
    · have e := Nat.sub_add_cancel b.le
      linarith only [right b,congrArg (fun i => s*i) e,Nat.zero_le (s*(r-a))]
    linarith only [Nat.mul_le_mul_left (8*s) (le_of_not_gt b)]
  have pay : 2*k ≤ P + 30*r^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*r*s by
      rw [mul_assoc]; exact Nat.mul_pos (by decide) rs)
    linarith only [Nat.mul_le_mul_right k base,cost.right]
  have good : Good ∧ 2*k ≤ L+6*r := by
    rcases left with yes|no
    · exact yes
    have b : 100*r*s + 5*r ≤ 100*r*h + 10*u := by
      rcases no with gt|⟨lt,g⟩|⟨eq,g⟩
      · linarith only [Nat.mul_le_mul_left (100*r) (show s+1 ≤ h from gt),
          Nat.zero_le u,Nat.zero_le r]
      · have e := Nat.sub_add_cancel lt.le
        linarith only [g,congrArg (fun i => r*i) e,
          Nat.mul_le_mul_left r (show 1 ≤ s-h by omega)]
      · subst h; omega
    have c : L+6*r ≤ 2*k+(6*r+30*r^2) := by have := cost.cap; omega
    exfalso
    linarith only [Nat.mul_le_mul_right k b,cost.left,
      Nat.mul_le_mul_left (50*r*s) c,big,Nat.mul_le_mul_right k hr,Nat.zero_le k]
  have limit : 8*s*a+t ≤ 8*s*r := by
    by_contra! bad
    have c : P+30*r^2 ≤ 2*k+(6*r+30*r^2) := by have := cost.cap; omega
    linarith only [Nat.mul_le_mul_right k (show 8*s*r+1 ≤ _ from bad),
      cost.right,Nat.mul_le_mul_left (4*r*s) c,big,Nat.zero_le (r*s*(6*r+30*r^2))]
  have eq : a = r := by
    rcases lt_trichotomy a r with lt|eq|gt
    · have e := Nat.sub_add_cancel lt.le
      linarith only [limit,right lt,congrArg (fun i => s*i) e,
        Nat.mul_pos hs (show 0 < r-a by omega)]
    · exact eq
    linarith only [limit,Nat.mul_lt_mul_of_pos_left gt (show 0 < 8*s by omega),Nat.zero_le t]
  subst a
  exact ⟨good.1,rfl,by omega⟩
end Biclique
