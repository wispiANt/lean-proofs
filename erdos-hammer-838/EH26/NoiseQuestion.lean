module

public import EH26.ObserveFlag

/-! Charge each binary threshold fee to its affirmative arm and a small
tail. Suppress the charge altogether if everyone passes. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Side
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {k d : Nat} {F : Frame k d} {P : Posterior F}

theorem at_most_one {X : Type} {xs : List X} (nd : xs.Nodup) (p : X → Prop)
    (uniq : ∀ x ∈ xs, ∀ y ∈ xs, p x → p y → x = y) :
    total xs (fun i => bit (p i)) ≤ 1 := by
  by_cases e : ∃ x ∈ xs, p x
  · obtain ⟨x,hx,h⟩ := e
    rw [← single nd hx]
    apply total_le
    intro y hy
    by_cases v : p y
    · rw [bit_yes (uniq x hx y hy h v)]; exact bit_le _
    rw [bit_no v]; exact bit_nn _
  have z : total xs (fun i => bit (p i)) = total xs (fun _ => 0) :=
    total_eq _ _ _ fun i hi => bit_no fun h => e ⟨i,hi,h⟩
  rw [z,total_const,Rat.mul_zero]
  decide

def tiny (h : Nat) := (1/2:Rat)^h
theorem tiny_nn (h : Nat) : 0 ≤ tiny h := Rat.pow_nonneg (by decide +kernel)

theorem binary (P : Posterior F) (f : Point → Bool) (h : Nat) :
    fee (Stage.plain P f) ≤
      ((h:Rat)+2)*P.avg (fun x => bit (f x)) + 2*tiny h := by
  let C := ask P f
  have n : C.options.Nodup := (Cutting.dedup (P.xs.map f)).choose_spec.2.1
  have b : C.options.length ≤ 2 := Geo.cover (ys:=[true,false]) n
    (by intro x _; cases x <;> simp)
  have p := at_most_one n (fun a => a = false) (fun x _ y _ hx hy => hx.trans hy.symm)
  have e : total C.options (fun a => C.mass a * bit (a = true)) =
      P.avg (fun x => bit (f x)) := by
    rw [← response P f (fun a => bit (a = true)),Channel.publicLaw,mean_law]
    simp only [C,ask,Rat.one_mul]
  have u : total C.options C.mass = 1 := by simpa only [C,ask,Rat.one_mul] using C.sum
  have t := total_le C.options (fun a => Potential.cost (C.mass a))
    (fun a => ((h:Rat)+2)*(C.mass a * bit (a = true)) + 2*bit (a = false) - 2*C.mass a +
      tiny h) (by
      intro a ha
      have lower := C.mass_nn a
      have upper := C.thin a ha
      cases a with
      | true =>
        have m := tail_zero lower upper h
        rw [bit_yes rfl,bit_no (by decide)]
        unfold tiny; grind
      | false =>
        have m := free_zero lower upper
        have := tiny_nn h
        rw [bit_yes rfl,bit_no (by decide)]
        grind)
  rw [total_add,total_sub,total_add,total_mul,e,total_mul,total_mul,u,total_const] at t
  have j := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b) (tiny_nn h)
  rw [Rat.natCast_ofNat] at j
  rw [charge_as_cost]
  change total C.options (fun a => 1*Potential.cost (C.mass a)) ≤ _
  simp only [Rat.one_mul]
  grind

def Pass (P : Posterior F) (t : Rat) (x : Point) :=
  (∃ y ∈ P.xs, P.μ y < t) ∧ t ≤ P.μ x
def bill (P : Posterior F) (t : Rat) (h : Nat) (x : Point) :=
  ((h:Rat)+2)*bit (Pass P t x) + 2*tiny h

theorem threshold (P : Posterior F) (t : Rat) (h : Nat) :
    fee (Stage.plain P (question P t)) ≤ P.avg (bill P t h) := by
  unfold bill
  by_cases e : ∃ y ∈ P.xs, P.μ y < t
  · simp only [Pass,e,true_and,Posterior.add,Posterior.scale,Posterior.const]
    simpa only [question,decide_eq_true_eq] using binary P (question P t) h
  have q (x) (hx : x ∈ P.xs) : question P t x = true :=
    decide_eq_true (Rat.not_lt.mp (fun a => e ⟨_,hx,a⟩))
  rw [no_fee P _ (fun x hx y hy => (q x hx).trans (q y hy).symm)]
  simp only [Pass,e,false_and,bit_no (show ¬False from id),Rat.mul_zero,Rat.zero_add,Posterior.const]
  exact Rat.mul_nonneg (by decide) (tiny_nn _)

end EH26.Noise.Side
