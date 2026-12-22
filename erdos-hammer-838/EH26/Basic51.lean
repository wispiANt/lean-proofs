module

public import EH26.Bind51

/-! Arithmetic in the scalar context. Inversion is total at zero. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Trajectory Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K} {E : X → Env K}
  {G : Y → Env K} {p q : X → Prop} {f g : X → K}

theorem Fn.eq (hf : Fn A E f) (hg : Fn A E g) : Def A E (fun x => f x = g x) :=
  hf.bind (fun x z => z = g x) hg

theorem Fn.lt (hf : Fn A E f) (hg : Fn A E g) : Def A E (fun x => f x < g x) :=
  hf.bind (fun x z => z < g x)
    (hg.up.bind (fun x z => x.2 < z)
      (atom (.pure (.less (.var 2 0 0) (.var 0 0 0))) (fun _ => 0) (fun _ => Iff.rfl)))

theorem Fn.add (hf : Fn A E f) (hg : Fn A E g) : Fn A E (fun x => f x + g x) :=
  hf.up.bind (fun x z => x.2 = z + g x.1)
    (hg.up.up.bind (fun x z => x.1.2 = x.2 + z)
      (atom (.pure (.equal (.var 4 0 0) (.add (.var 2 0 0) (.var 0 0 0))))
        (fun _ => 0) (fun _ => Iff.rfl)))

theorem Fn.mul (hf : Fn A E f) (hg : Fn A E g) : Fn A E (fun x => f x * g x) :=
  hf.up.bind (fun x z => x.2 = z * g x.1)
    (hg.up.up.bind (fun x z => x.1.2 = x.2 * z)
      (atom (.pure (.equal (.var 4 0 0) (.mul (.var 2 0 0) (.var 0 0 0))))
        (fun _ => 0) (fun _ => Iff.rfl)))

theorem Fn.sub (hf : Fn A E f) (hg : Fn A E g) : Fn A E (fun x => f x - g x) := by
  apply Def.congr ((Fn.top.add hg.up).eq hf.up)
  intro x
  dsimp only
  grind

theorem Fn.one : Fn A E (fun _ => 1) := by
  simpa only [ops,Lean.Grind.Ring.intCast_one] using Fn.int (A:=A) (E:=E) 1

theorem Fn.inv (hf : Fn A E f) : Fn A E (fun x => (f x)⁻¹) := by
  have h := hf.up.eq Fn.zero
  apply Def.congr ((h.both (Fn.top.eq Fn.zero)).or ((hf.up.mul Fn.top).eq Fn.one))
  intro x
  dsimp only
  by_cases e : f x.1 = 0
  · simp [e,Lean.Grind.Field.inv_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Field.zero_ne_one]
  have m := Lean.Grind.Field.mul_inv_cancel e
  grind
end EH26.Frame.Local51
