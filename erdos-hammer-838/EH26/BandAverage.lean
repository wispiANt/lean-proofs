module

public import EH26.BandOrder
public import EH26.BandTransfer

/-! Rational posterior on any surviving sublist, and elementary
averaging identities used by the one-step observation estimates. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d}

structure Posterior (F : Frame k d) where
  xs : List Point
  sub : xs.Sublist F.pts
  μ : Point → Rat
  pos : ∀ x ∈ xs, 0 < μ x
  normal : total xs μ = 1

open Classical in
noncomputable def bit (p : Prop) : Rat := if p then 1 else 0

theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> decide
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> decide
theorem bit_yes {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := if_neg h

namespace Posterior
variable (P : Posterior F)

def avg (f : Point → Rat) := total P.xs (fun x => P.μ x * f x)
def double (f : Point → Point → Rat) := P.avg (fun x => P.avg (f x))

theorem mono {f g : Point → Rat} (h : ∀ x ∈ P.xs, f x ≤ g x) :
    P.avg f ≤ P.avg g := total_le _ _ _ (fun x hx =>
  Rat.mul_le_mul_of_nonneg_left (h x hx) (Rat.le_of_lt (P.pos x hx)))

theorem nn {f : Point → Rat} (h : ∀ x ∈ P.xs, 0 ≤ f x) : 0 ≤ P.avg f :=
  EH25.Geo.total_nonneg _ _ (fun x hx =>
    Rat.mul_nonneg (Rat.le_of_lt (P.pos x hx)) (h x hx))

theorem strict {f g : Point → Rat} (h : ∀ x ∈ P.xs, f x ≤ g x)
    {x : Point} (hx : x ∈ P.xs) (lt : f x < g x) : P.avg f < P.avg g := by
  have e := EH25.Geo.Cutting.item_le (w:=fun y => P.μ y * g y - P.μ y * f y) (by
    intro y hy
    have := Rat.mul_le_mul_of_nonneg_left (h y hy) (Rat.le_of_lt (P.pos y hy))
    grind) hx
  rw [total_sub] at e
  have a := Rat.mul_lt_mul_of_pos_left lt (P.pos x hx)
  unfold avg
  grind

theorem const (a : Rat) : P.avg (fun _ => a) = a := by
  rw [avg,EH25.Geo.total_right,P.normal,Rat.one_mul]

theorem add (f g : Point → Rat) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg,Rat.mul_add,total_add]

theorem scale (c : Rat) (f : Point → Rat) : P.avg (fun x => c*f x) = c*P.avg f := by
  unfold avg
  rw [← total_mul]
  exact Compress.total_eq (fun _ _ => by grind)

theorem scaleR (f : Point → Rat) (c : Rat) : P.avg (fun x => f x*c) = P.avg f*c := by
  simp only [avg,← Rat.mul_assoc,EH25.Geo.total_right]

theorem swap (f : Point → Point → Rat) : P.double f = P.double (fun x y => f y x) := by
  simp only [double,avg,← total_mul]
  rw [EH25.Geo.total_swap]
  exact Compress.total_eq (fun _ _ => Compress.total_eq (fun _ _ => by grind))

theorem sum {α : Type} (l : List α) (f : Point → α → Rat) :
    P.avg (fun x => total l (f x)) = total l (fun i => P.avg (fun x => f x i)) := by
  simp only [avg,← total_mul]
  exact EH25.Geo.total_swap ..

theorem double_sum {α : Type} (l : List α) (f : Point → Point → α → Rat) :
    P.double (fun x y => total l (f x y)) =
      total l (fun i => P.double (fun x y => f x y i)) := by
  simp only [double,P.sum]

theorem double_add (f g : Point → Point → Rat) :
    P.double (fun x y => f x y + g x y) = P.double f + P.double g := by
  simp only [double,P.add]

theorem double_const (a : Rat) : P.double (fun _ _ => a) = a := by simp only [double,P.const]

theorem double_scale (a : Rat) (f : Point → Point → Rat) :
    P.double (fun x y => a*f x y) = a*P.double f := by simp only [double,P.scale]

theorem double_mono {f g : Point → Point → Rat}
    (h : ∀ x ∈ P.xs, ∀ y ∈ P.xs, f x y ≤ g x y) : P.double f ≤ P.double g :=
  P.mono (fun x hx => P.mono (h x hx))

theorem bound {f : Point → Rat} {c : Rat} (h : ∀ x ∈ P.xs, f x ≤ c) : P.avg f ≤ c :=
  Rat.le_trans (P.mono (g:=fun _ => c) h) (by rw [P.const]; exact Rat.le_refl)

theorem diagonal {x : Point} (hx : x ∈ P.xs) : P.avg (fun y => bit (x = y)) = P.μ x := by
  classical
  have nd := (F.valid.sub P.sub).order.nd
  unfold avg
  -- Work on an arbitrary duplicate-free list.
  suffices ∀ us : List Point, us.Nodup → x ∈ us →
      total us (fun y => P.μ y * bit (x = y)) = P.μ x from
    this P.xs nd hx
  intro us nu u
  induction us with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    obtain ⟨no,ny⟩ := List.nodup_cons.mp nu
    rcases List.mem_cons.mp u with rfl|h
    · have e : total ys (fun z => P.μ z * bit (x = z)) = total ys (fun _ => 0) :=
        Compress.total_eq fun z hz => by
          rw [bit_no (show x ≠ z from fun e => no (e.symm ▸ hz)),Rat.mul_zero]
      rw [e,total_const,bit_yes rfl,Rat.mul_zero,Rat.mul_one,Rat.add_zero]
    · rw [bit_no (show x ≠ y from fun e => no (e ▸ h)),Rat.mul_zero,Rat.zero_add,ih ny h]

end Posterior
end EH26.Band
