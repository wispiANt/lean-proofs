module

public import EH25.OptCompleteness
public import EH26.AssembleCuts

/-! Uniform continuity at a fixed menu size lets exact strict witnesses
survive compression even though the compressed law depends on the
truncation used for choosing it. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core

theorem uniform {B η : Rat} (pos : 0 < η) {u : Menu} (r : u.Regular B)
    {p : Point} (hp : u.Domain p) {m t : Nat} (hm : terms B η ≤ m) (ht : m ≤ t) :
    let f := fun n => u.d.sample (atom n) p
    (f m).S ≤ (f t).S + η ∧ (f t).N ≤ (f m).N + η := by
  let n := terms B η
  let E := volumeError B n
  have one := r.pos
  have hb : 0 ≤ B := by grind
  have e : 0 ≤ E := Rat.mul_nonneg (by grind) (Rat.le_of_lt (radius_pos n))
  have small : 4*B*E < η := by
    have t := terms_ok B η pos
    change B*(8+32*(2*B))*E + 16*B*(2*B)*0 < η at t
    have a := Rat.mul_nonneg hb e
    have b := Rat.mul_nonneg hb a
    grind
  have pn := terms_pos B η
  have hm' := Nat.lt_of_lt_of_le pn hm
  have cost (j : Nat) : u.d.charge (atom t) p j ≤ u.d.charge (atom m) p j + 2*E := by
    have a := (Menu.charge_cauchy r hp pn (Nat.le_trans hm ht) j).1
    have b := (Menu.charge_cauchy r hp pn hm j).2
    unfold E n
    grind
  constructor
  · have a := (Menu.charge_cauchy r hp pn (Nat.le_trans hm ht) 0).2
    have b := (Menu.charge_cauchy r hp pn hm 0).1
    have d := Rat.mul_le_mul_of_nonneg_right one e
    change u.d.charge (atom m) p 0 ≤ u.d.charge (atom t) p 0 + η
    unfold E n at *
    grind
  · have zero : TV u.d.entries p.w p.w ≤ 2*0 := by
      unfold TV
      apply Rat.le_trans (b:=total u.d.entries (fun _ => 0))
      · apply total_le
        intro i _
        unfold Erdos838.Core.pos
        split <;> grind
      · rw [total_const]; grind
    have q := numerator_change u.d.entries p.w p.w u.d.chains _ _ B (2*B) (2*E) 0
      hb (by grind) (by grind) r.lengths cost (Menu.charge_upper r hp hm') hp.1.1 hp.1.2.1 zero
    exact Rat.le_trans q (by simp only [Design.sample]; grind)

end EH26.Cofinal
