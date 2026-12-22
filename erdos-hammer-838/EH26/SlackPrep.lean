module

public import EH26.SlackRare

/-! A finite channel that implements the change of law. The omitted
point always identifies itself. Other labels can also be revealed,
with arbitrarily small total probability beyond the omitted mass. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


structure Prep (P Q : Posterior F) (z : Point) (a b : Rat) : Prop where
  member : z ∈ P.xs
  support : Q.xs = P.xs.filter (fun x => decide (x ≠ z))
  vanishes : ∀ x, x ∉ Q.xs → Q.μ x = 0
  positive : 0 < a
  unit : b ≤ 1
  range : ∀ x ∈ Q.xs, a * Q.μ x ≤ P.μ x ∧ P.μ x ≤ b * Q.μ x

namespace Prep
variable {z x : Point} {a b : Rat} (H : Prep P Q z a b)

def width (P Q : Posterior F) (x : Point) := if x ∈ Q.xs then P.μ x / Q.μ x else 1
def base (P Q : Posterior F) (a : Rat) : Option Point → Rat
  | none => a
  | some x => if x ∈ Q.xs then width P Q x - a else 1

def sees (Q : Posterior F) (x : Point) : Option Point → Prop
  | none => x ∈ Q.xs
  | some y => x = y

include H

theorem retained (hx : x ∈ P.xs) : x ∈ Q.xs ↔ x ≠ z := by
  rw [H.support]; simp [hx]

theorem bound (hx : x ∈ Q.xs) : a ≤ width P Q x ∧ width P Q x ≤ b := by
  rw [width,if_pos hx]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Q.pos x hx) <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Q.pos x hx))]
  · exact (H.range x hx).1
  exact (H.range x hx).2

theorem pos (x : Point) : 0 < width P Q x := by
  by_cases e : x ∈ Q.xs
  · have := H.positive; have := H.bound e; grind
  rw [width,if_neg e]; decide

theorem rate (hx : x ∈ Q.xs) : P.μ x / width P Q x = Q.μ x := by
  apply mul_cancel_p _ (H.pos x)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (H.pos x)),width,if_pos hx,Rat.mul_comm,
    Rat.div_mul_cancel (Rat.ne_of_gt (Q.pos x hx))]

theorem bound_rate (hx : x ∈ P.xs) : P.μ x / width P Q x ≤ 1 := by
  by_cases e : x ∈ Q.xs
  · rw [H.rate e]; exact unit_atom _ e
  rw [width,if_neg e]
  have h := Rat.div_mul_cancel (a:=P.μ x) (show (1:Rat) ≠ 0 by decide)
  rw [Rat.mul_one] at h
  rw [h]; exact unit_atom _ hx

omit H in
theorem covers (hx : x ∈ P.xs) :
    total (none :: P.xs.map some) (fun y => base P Q a y * bit (sees Q x y)) = width P Q x := by
  rw [total,mapped]
  have h : total P.xs (fun y => base P Q a (some y) * bit (sees Q x (some y))) =
      base P Q a (some x) := by
    rw [← delta (F.valid.sub P.sub).order.nd hx (fun y => base P Q a (some y))]
    apply total_eq
    intro y _
    exact Rat.mul_comm _ _
  rw [h]
  by_cases e : x ∈ Q.xs
  · rw [base,sees,bit_yes e,base,if_pos e]; grind
  rw [base,sees,bit_no e,base,if_neg e,width,if_neg e]; grind

theorem sum_none :
    total P.xs (fun x => if sees Q x none then P.μ x/width P Q x else 0) = 1 := by
  have e : ∀ ys : List Point, ys ⊆ P.xs →
      total ys (fun x => if sees Q x none then P.μ x/width P Q x else 0) =
      total (ys.filter fun x => decide (x ≠ z)) Q.μ := by
    intro ys
    induction ys with
    | nil => intro; rfl
    | cons x l ih =>
      intro sub
      have p := H.retained (sub List.mem_cons_self)
      rw [total,List.filter_cons,ih fun _ m => sub (List.mem_cons_of_mem _ m)]
      by_cases u : x ≠ z
      · rw [if_pos (decide_eq_true u),total,sees,if_pos (p.mpr u),H.rate (p.mpr u)]
      rw [if_neg (fun v => u (of_decide_eq_true v)),sees,if_neg (mt p.mp u),Rat.zero_add]
  rw [e _ (fun _ h => h),← H.support,Q.normal]

omit H in
theorem sum_some (hx : x ∈ P.xs) :
    total P.xs (fun y => if sees Q y (some x) then P.μ y/width P Q y else 0) =
      P.μ x/width P Q x := by
  rw [← delta (F.valid.sub P.sub).order.nd hx (fun y => P.μ y/width P Q y)]
  apply total_eq
  intro y _
  unfold sees bit
  grind

def channel (H : Prep P Q z a b) : Channel P (Option Point) where
  options := none :: P.xs.map some
  base := base P Q a
  nonneg := by
    intro y _
    cases y with
    | none => exact Rat.le_of_lt H.positive
    | some x =>
      rw [base]; split
      · rename_i m; have := H.bound m; grind
      decide
  sees := sees Q
  width := width P Q
  pos x _ := H.pos x
  unit x _ := by
    by_cases e : x ∈ Q.xs
    · exact Rat.le_trans (H.bound e).2 H.unit
    rw [width,if_neg e]; exact Rat.le_refl
  covers _ hx := covers hx
  thin := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · rw [H.sum_none]; exact Rat.le_refl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [sum_some hx]
    exact H.bound_rate hx

theorem mass : H.channel.mass none = 1 := H.sum_none

theorem success : Occurs H.channel.publicLaw none := by
  apply in_law.mpr
  refine ⟨List.mem_cons_self,?_⟩
  change 0 < a * H.channel.mass none
  rw [H.mass,Rat.mul_one]
  exact H.positive

theorem update : H.channel.update none = Q := by
  have e : H.channel.keep none = Q.xs := by
    rw [Channel.keep]
    calc
      _ = P.xs.filter (fun x => decide (x ≠ z)) := by
        apply List.filter_congr
        intro y hy
        rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
        exact H.retained hy
      _ = Q.xs := H.support.symm
  have u : (fun x => (H.channel.mass none)⁻¹ * H.channel.rate x none) = Q.μ := by
    funext x
    rw [H.mass,show (1:Rat)⁻¹ = 1 by decide +kernel,Rat.one_mul]
    rw [Channel.rate]
    by_cases h : x ∈ Q.xs
    · rw [if_pos (show H.channel.sees x none from h)]
      exact H.rate h
    rw [if_neg (show ¬ H.channel.sees x none from h)]
    exact (H.vanishes x h).symm
  rw [Channel.update,dif_pos (H.channel.valid H.success).2.1]
  have ext {R S : Posterior F} (h : R.xs = S.xs) (g : R.μ = S.μ) : R = S := by
    cases R; cases S; simp only at h g; subst_vars; rfl
  exact ext e u

end Prep
end EH26.Slack
