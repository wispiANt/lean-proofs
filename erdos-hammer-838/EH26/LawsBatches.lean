module

public import EH26.LawsPeak

/-! Slot accounting. A batch contains one dense factor, possibly 1,
and all fees scheduled with it. Additional ordinary-only steps are
allowed. The threshold applies before a scheduled batch. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X : Type} {k d : Nat}

inductive Batches (D : Nat → Rat) (v : Rat) :
    List Nat → Rat → Rat → Rat → Prop where
  | done {x : Rat} : Batches D v [] x x 1
  | plain {is : List Nat} {x y z u U : Rat}
      (fee : 0 < u) (small : u ≤ 1) (pay : y*u = x)
      (tail : Batches D v is y z U) : Batches D v is x z (u*U)
  | test {i : Nat} {is : List Nat} {x y z u U : Rat}
      (fee : 0 < u) (small : u ≤ 1) (before : D i = 1 ∨ x ≤ v)
      (pay : y*D i*u = x) (tail : Batches D v is y z U) : Batches D v (i::is) x z (u*U)

namespace Batches
variable {D : Nat → Rat} {v x z U : Rat} {is : List Nat} (b : Batches D v is x z U)
include b

theorem balance : prod is D * z * U = x ∧ 0 < U ∧ U ≤ 1 := by
  induction b with
  | done => simp [prod,Rat.le_refl]; decide
  | plain p s e _ ih | test p s _ e _ ih =>
    obtain ⟨t,h,g⟩ := ih
    have a := mul_le s g (Rat.le_of_lt h) (by decide)
    refine ⟨?_,Rat.mul_pos p h,by simpa using a⟩
    rw [← e,← t]
    try simp only [prod]
    grind

theorem over {w : Rat} (pw : 0 < w)
    (lower : ∀ i ∈ is, w ≤ D i) {r : Rat} (pr : 0 < r) (ur : r ≤ 1)
    (start : x*w*r ≤ v) (px : 0 < x) : z*w*(r*U) ≤ v := by
  induction b generalizing r with
  | done => simpa
  | @plain is x y z u U p s e _ ih =>
    rw [← e] at px start
    have py : 0 < y := by
      apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
      simpa using px
    rw [← Rat.mul_assoc r]
    apply ih lower (Rat.mul_pos pr p) (by simpa using mul_le ur s (Rat.le_of_lt p) (by decide)) _ py
    grind
  | @test i is x y z u U p s before e _ ih =>
    have t := lower i List.mem_cons_self
    have l : 0 < D i := by grind
    rw [← e] at px start before
    have py : 0 < y := by
      apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.mul_pos l p))
      rw [Rat.zero_mul,← Rat.mul_assoc]
      exact px
    rw [← Rat.mul_assoc r]
    apply ih (fun j hj => lower j (List.mem_cons_of_mem _ hj)) (Rat.mul_pos pr p)
      (by simpa using mul_le ur s (Rat.le_of_lt p) (by decide)) _ py
    rcases before with b|b
    · rw [b] at start
      grind
    · have h := mul_le t ur (Rat.le_of_lt pr) (Rat.le_of_lt l)
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.mul_pos py p))
      grind

end Batches
end EH26.Laws
