module

public import EH26.RegisterAccount

/-! First-register variation at one finite precision. The
old path error can be charged directly at the level. -/

@[expose] public section
namespace EH26.Registers.Account
open Erdos838.Core Erdos838.Extraction EH25.Geo EH26.Extract
variable {X I : Type} [DecidableEq I] (a : Account X I)

def law : Law I := empirical (a.xs.map a.cls) (by rw [List.length_map]; exact a.pos)

def weight (i : I) := freq a.xs a.cls i
def sum (f : I → Nat → Rat) := total a.ids fun i => total a.slots (f i)

theorem average (f : I → Rat) :
    (a.xs.length:Rat) * a.law.mean f = total a.ids (fun i => a.weight i * f i) := by
  rw [law,empirical_mean,mapped,List.length_map,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr a.pos)),Rat.one_mul,
    EH25.Opt.Log.group a.xs a.ids a.cls a.unique a.cover]
  rfl

theorem box_sum (f : Nat → X → Rat) (c e : I → Nat → Rat)
    (h : ∀ i ∈ a.ids, ∀ s ∈ a.slots, Box (a.grouped f i s) (c i s) (e i s)) :
    Box (a.joint f) (a.sum c) (a.sum e) :=
  Box.product a.ids _ _ _ (fun i hi => Box.product a.slots _ _ _ (h i hi))

private theorem single {p x y u v e g : Rat} (old : Box x (p*u) e)
    (new : Box y (p*v) g) (le : x ≤ y) :
    p*deviation v u ≤ p*u - p*v + 2*(e+g) := by
  have t := old.compare new le
  have := old.compare old Rat.le_refl
  have := new.compare new Rat.le_refl
  unfold deviation
  split
  · grind
  · grind

theorem variation {r bits : Nat} (c : a.Selection r bits)
    (d : Nat) (length load e g : I → Nat → Rat)
    (old : ∀ i ∈ a.ids, ∀ s ∈ a.slots,
      Box (a.grouped a.old i s) (d*a.weight i*length i s) (e i s))
    (fresh : ∀ i ∈ a.ids, ∀ s ∈ a.slots,
      Box (a.grouped a.fresh i s) (d*a.weight i*load i s) (g i s)) :
    (r:Rat)*d*a.xs.length*a.law.mean (fun i => total a.slots
      (fun s => deviation (load i s) (length i s))) ≤
    (bits:Rat) + 3*r*(a.sum e+a.sum g) := by
  let u := fun i s => d*a.weight i*length i s
  let v := fun i s => d*a.weight i*load i s
  let D := fun i s => deviation (load i s) (length i s)
  have cap := (a.box_sum a.old u e old).loss (a.box_sum a.fresh v g fresh) (a.loss c)
  have row (i : I) (hi : i ∈ a.ids) :
      (d:Rat)*(a.weight i*total a.slots (D i)) ≤
      total a.slots (u i) - total a.slots (v i) + 2*(total a.slots (e i)+total a.slots (g i)) := by
    rw [← Rat.mul_assoc,← total_mul,← total_sub,← total_add,← total_mul,← total_add]
    apply total_le
    intro s hs
    exact single (old i hi s hs)
      (fresh i hi s hs) (a.order i hs)
  have both := total_le a.ids _ _ row
  rw [total_mul,total_add,total_sub,total_mul,total_add,← a.average] at both
  have t := Rat.mul_le_mul_of_nonneg_left both (Rat.natCast_nonneg (a:=r))
  unfold sum at *
  change (r:Rat)*d*a.xs.length*a.law.mean (fun i => total a.slots (D i)) ≤ _
  grind

/-- At each trajectory, enclose its old product over the bands by the
clipped length in bits, allowing its actual absolute error. -/
theorem old_box (d : Nat) (length : I → Nat → Rat) (δ : X → Nat → Rat)
    (path : ∀ x ∈ a.xs, ∀ s ∈ a.slots,
      Box (a.old s x) (d*length (a.cls x) s) (δ x s))
    (i : I) (s : Nat) (hs : s ∈ a.slots) :
    Box (a.grouped a.old i s) (d*a.weight i*length i s)
      (total (part a.xs a.cls i) (fun x => δ x s)) := by
  have h := Box.product (part a.xs a.cls i) (a.old s)
    (fun _ => d*length i s) (fun x => δ x s) (by
      intro x hx
      obtain ⟨h,k⟩ := List.mem_filter.mp hx
      have p := path x h s hs
      rw [of_decide_eq_true k] at p
      exact p)
  rw [total_const] at h
  rw [weight,freq_len,show (d:Rat)*(part a.xs a.cls i).length*length i s =
    (part a.xs a.cls i).length*(d*length i s) by grind]
  exact h

theorem path_error (δ : X → Nat → Rat) :
    a.sum (fun i s => total (part a.xs a.cls i) (fun x => δ x s)) =
      total a.xs (fun x => total a.slots (δ x)) := by
  unfold sum
  rw [total_swap]
  simp only [total_part a.xs a.ids a.cls a.unique a.cover]
  rw [total_swap]

end EH26.Registers.Account
