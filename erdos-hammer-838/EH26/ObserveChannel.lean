module

public import EH26.ObserveLaw

/-! A finite observation consists of allowed answers for each label.
The base mass of its allowed answers is its charge. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

theorem div_pos {x y : Rat} (h : 0 < x) (g : 0 < y) : 0 < x/y := by
  rw [Rat.div_def]; exact Rat.mul_pos h (Rat.inv_pos.mpr g)

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

structure Channel (P : Posterior F) (A : Type) where
  options : List A
  base : A → Rat
  nonneg : ∀ a ∈ options, 0 ≤ base a
  sees : Point → A → Prop
  width : Point → Rat
  pos : ∀ x ∈ P.xs, 0 < width x
  unit : ∀ x ∈ P.xs, width x ≤ 1
  covers : ∀ x ∈ P.xs, total options (fun a => base a * bit (sees x a)) = width x
  thin : ∀ a ∈ options, total P.xs (fun x => if sees x a then P.μ x/width x else 0) ≤ 1

namespace Channel
variable (C : Channel P X)

def rate (x : Point) (a : X) := if C.sees x a then P.μ x/C.width x else 0
def mass (a : X) := total P.xs (fun x => C.rate x a)

theorem row (x : Point) (hx : x ∈ P.xs) :
    total C.options (fun a => C.base a * C.rate x a) = P.μ x := by
  have h : total C.options (fun a => C.base a * C.rate x a) =
      total C.options (fun a => C.base a * bit (C.sees x a) * (P.μ x/C.width x)) := by
    apply total_eq
    intro a _
    unfold rate bit
    split <;> grind
  rw [h,total_right,C.covers x hx,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (C.pos x hx))]

theorem rate_nn (x : Point) (hx : x ∈ P.xs) (a : X) : 0 ≤ C.rate x a := by
  unfold rate
  split
  · exact Rat.le_of_lt (div_pos (P.pos _ hx) (C.pos _ hx))
  · exact Rat.le_refl

theorem mass_nn (a : X) : 0 ≤ C.mass a := total_nonneg _ _ (fun x hx => C.rate_nn x hx a)

theorem joint (f : Point → Rat) :
    total C.options (fun a => C.base a * total P.xs (fun x => C.rate x a * f x)) =
      P.avg f := by
  simp only [← total_mul,← Rat.mul_assoc]
  rw [total_swap]
  apply total_eq
  intro x hx
  rw [total_right,C.row x hx]

theorem sum : total C.options (fun a => C.base a * C.mass a) = 1 := by
  simpa only [mass,P.const,Rat.mul_one] using C.joint (fun _ => 1)

def publicLaw : Law X :=
  law C.options (fun a => C.base a * C.mass a)
    (fun a ha => Rat.mul_nonneg (C.nonneg a ha) (C.mass_nn _)) C.sum

theorem valid {a : X} (h : Occurs C.publicLaw a) :
    a ∈ C.options ∧ 0 < C.mass a ∧ C.mass a ≤ 1 := by
  obtain ⟨ha,hp⟩ := in_law.mp h
  refine ⟨ha,?_,C.thin _ ha⟩
  have := C.mass_nn a
  change 0 < C.base a * C.mass a at hp
  by_cases e : C.mass a = 0
  · rw [e,Rat.mul_zero] at hp; contradiction
  grind

def keep (a : X) := P.xs.filter fun x => decide (C.sees x a)

theorem retained (a : X) (f : Point → Rat) :
    total (C.keep a) (fun x => C.rate x a * f x) =
      total P.xs (fun x => C.rate x a * f x) := by
  unfold keep
  induction P.xs with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,total]
    split
    · rw [total,ih]
    · rename_i h
      simp only [decide_eq_true_eq] at h
      rw [ih,rate,if_neg h,Rat.zero_mul,Rat.zero_add]

def update (a : X) : Posterior F :=
  if h : 0 < C.mass a then
    { xs := C.keep a
      sub := List.Sublist.trans List.filter_sublist P.sub
      μ := fun x => (C.mass a)⁻¹ * C.rate x a
      pos := by
        intro x hx
        obtain ⟨t,v⟩ := List.mem_filter.mp hx
        rw [rate,if_pos (of_decide_eq_true v)]
        exact Rat.mul_pos (Rat.inv_pos.mpr h) (div_pos (P.pos _ t) (C.pos _ t))
      normal := by
        have e : total (C.keep a) (fun x => C.rate x a) = C.mass a := by
          simpa only [Rat.mul_one] using! C.retained a (fun _ => 1)
        rw [total_mul,e,Rat.inv_mul_cancel _ (Rat.ne_of_gt h)] }
  else P

theorem mem {a : X} (h : Occurs C.publicLaw a) {x : Point} :
    x ∈ (C.update a).xs ↔ x ∈ P.xs ∧ C.sees x a := by
  simp only [update,dif_pos (C.valid h).2.1,keep,List.mem_filter,decide_eq_true_eq]

theorem sub {a : X} (h : Occurs C.publicLaw a) : (C.update a).xs.Sublist P.xs := by
  rw [update,dif_pos (C.valid h).2.1]
  exact List.filter_sublist

theorem ratio {a : X} (h : Occurs C.publicLaw a) {x : Point} (hx : x ∈ (C.update a).xs) :
    (C.update a).μ x * C.mass a * C.width x = P.μ x := by
  obtain ⟨u,v⟩ := (C.mem h).mp hx
  have t := (C.valid h).2.1
  simp only [update,dif_pos t,rate,if_pos v]
  rw [Rat.mul_comm _ (C.mass a),← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt t),
    Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt (C.pos x u))]

theorem marginal (f : Point → Rat) :
    C.publicLaw.mean (fun a => (C.update a).avg f) = P.avg f := by
  rw [publicLaw,mean_law,← C.joint f]
  apply total_eq
  intro a ha
  by_cases h : 0 < C.mass a
  · simp only [update,dif_pos h,Posterior.avg,Rat.mul_assoc]
    rw [total_mul,C.retained,← Rat.mul_assoc (C.mass a),Rat.mul_inv_cancel _ (Rat.ne_of_gt h),
      Rat.one_mul]
  have e : C.mass a = 0 := Rat.le_antisymm (Rat.not_lt.mp h) (C.mass_nn _)
  have z : total P.xs (fun x => C.rate x a * f x) = 0 := by
    have eq := total_eq P.xs (fun x => C.rate x a * f x) (fun _ => 0) (by
      intro x hx
      have le : C.rate x a ≤ C.mass a :=
        Cutting.item_le (w:=fun y => C.rate y a) (fun y hy => C.rate_nn y hy a) hx
      have := C.rate_nn x hx a
      rw [show C.rate x a = 0 by grind,Rat.zero_mul])
    rw [eq,total_const,Rat.mul_zero]
  rw [e,z,Rat.mul_zero,Rat.zero_mul]

end Channel
end EH26.Observe
