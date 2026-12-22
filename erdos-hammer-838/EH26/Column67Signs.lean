module

public import EH26.Column67

/-! A single list of columns represents arbitrary mixed observations
for every increasing interior embedding. Each column retains its own
positive denominator. Clear them recursively on each integer test. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Column67
open Std Lean.Grind Linear Group54 Basis66 Describe60 Trajectory Joint55 MixedForms66
open Sweep.Scalar.Field.Uni
open scoped Classical
variable {G A B J : Type} [IntModule G]

abbrev Frac (J : Type) := Nat × (J → Row)

def clear : Row → List (Frac J) → Frac J
  | m::p, (k,c)::cs =>
    let (l,t) := clear p cs
    (k*l,fun j => sum (times (m*l) (c j)) (times k (t j)))
  | _, _ => (1,fun _ => [])

def Reads (js : List J) (V : J → List G) (cs : List (Frac J)) (X : List G) :=
  cs.length = X.length ∧ ∀ p : Row, 0 < (clear p cs).1 ∧
    eval js V (clear p cs).2 = (clear p cs).1 • dot p X

theorem Reads.nil (js : List J) (V : J → List G) : Reads js V [] [] := by
  refine ⟨rfl,fun p => ?_⟩
  cases p <;> simp [clear,eval_zero,Linear.empty,NatModule.nsmul_zero]

theorem Reads.cons {js : List J} {V : J → List G} {cs : List (Frac J)}
    {X : List G} {x : G} {k : Nat} {c : J → Row}
    (r : Reads js V cs X) (hk : 0 < k) (e : eval js V c = k • x) :
    Reads js V ((k,c)::cs) (x::X) := by
  refine ⟨by simp [r.1],?_⟩
  intro p
  cases p with
  | nil => simp [clear,eval_zero,dot,NatModule.nsmul_zero]
  | cons m p =>
    obtain ⟨l,h⟩ := r.2 p
    simp only [clear]
    refine ⟨Nat.mul_pos hk l,?_⟩
    rw [eval_sum,eval_scale,eval_scale,e,h,dot,NatModule.nsmul_add,
      ← IntModule.zsmul_natCast_eq_nsmul,← IntModule.mul_zsmul,
      IntModule.zsmul_natCast_eq_nsmul,← NatModule.mul_nsmul]
    simp only [← IntModule.zsmul_natCast_eq_nsmul,← IntModule.mul_zsmul,Int.natCast_mul]
    rw [show m * ((clear p cs).1:Int) * k = (k:Int) * (clear p cs).1 * m by grind]

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {C : List G} {w : Index → List G} (hom : Group54.Homogeneous C w)
  {p : B → Row} {q : A → Row} (H : Anchors (fun b => inc w (p b)))
  {P Q : Row → List Row} {ps qs : List Row}

theorem polarity_scale {m : Nat} (pos : 0 < m) (x : G) :
    polarity (m • x) = polarity x := by
  cases m with
  | zero => contradiction
  | succ n =>
    have h := scale_lt n (x:=x) (y:=0)
    have t := scale_lt n (x:=0) (y:=x)
    rw [NatModule.nsmul_zero] at h t
    unfold polarity
    split <;> split <;> grind

end EH26.Frame.Column67
