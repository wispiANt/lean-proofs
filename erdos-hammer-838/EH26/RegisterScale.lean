module

public import EH26.RegisterMatch

/-! Transfer a log enclosure through an empirical denominator change. -/

@[expose] public section
namespace EH26.Registers
open EH25.Geo EH25.Opt EH25.Opt.Log

theorem Box.root {x a e : Rat} {r : Nat} (hr : 0 < r) (px : 0 < x) (ux : x ≤ 1)
    (b : Box (x^r) ((r:Rat)*a) ((r:Rat)*e)) : Box x a e := by
  obtain ⟨f,h,N,t⟩ := b
  have p := Rat.natCast_pos.mpr hr
  have w := h.relation
  simp only [Rat.one_mul] at w
  have v := ((power_same px ux r).symm.trans w).scale _ (Rat.le_of_lt (Rat.inv_pos.mpr p))
  refine ⟨fun n => (r:Rat)⁻¹ * f n,⟨px,ux,by decide,?_⟩,N,?_⟩
  · simp only [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul] at v
    simpa only [Rat.one_mul] using v
  · intro n hn
    have := t n hn
    have c := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
    constructor <;> apply Rat.le_of_mul_le_mul_left _ p <;>
      rw [← Rat.mul_assoc (r:Rat) (r:Rat)⁻¹,c,Rat.one_mul] <;> grind

theorem prob_unit {X A B : Type} [DecidableEq A] [DecidableEq B] (xs : List X)
    (a : X → A) (b : X → B) (x : X) (hx : x ∈ xs) :
    prob xs a b x (b x) ≤ 1 := by
  have e := freq_p xs a x hx
  apply Rat.le_of_mul_le_mul_right _ e
  unfold prob
  rw [Rat.div_mul_cancel (Rat.ne_of_gt e),Rat.one_mul]
  apply Erdos838.Core.total_le
  intro y _
  unfold pair
  split <;> split <;> grind

theorem prod_range {X : Type} (xs : List X) (f : X → Rat)
    (h : ∀ x ∈ xs, 0 < f x ∧ f x ≤ 1) :
    0 < prod xs f ∧ prod xs f ≤ 1 := by
  refine ⟨prod_pos _ _ (fun x hx => (h x hx).1),?_⟩
  have t := prod_le xs f (fun _ => 1) (fun x hx => ⟨Rat.le_of_lt (h x hx).1,(h x hx).2⟩)
  rwa [prod_const,one_pow] at t

namespace Account
variable {X I : Type} [DecidableEq I] (a : Account X I)

theorem fresh_range (i : I) (s : Nat) :
    0 < a.grouped a.fresh i s ∧ a.grouped a.fresh i s ≤ 1 := by
  apply prod_range
  intro x hx
  have h := (List.mem_filter.mp hx).1
  apply prod_range
  intro e _
  exact ⟨prob_p _ _ _ x h,prob_unit _ _ _ x h⟩

end Account

end EH26.Registers
