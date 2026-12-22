module

public import EH26.TrajectoryPattern
public import EH26.ValuedMenu

/-! The natural value of any graph-definable field entry, with zero
normalized separately. Every integer linear expression in these values
is the difference of values of two nonvanishing graph functions. -/

@[expose] public section
noncomputable section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory
variable {X : Type} {e : X → Env F}

def HasGraph (e : X → Env F) (g : X → Natural.Group F) :=
  ∃ a b : X → F, Graph e a ∧ Graph e b ∧ (∀ x, a x ≠ 0) ∧ (∀ x, b x ≠ 0) ∧
    ∀ x, g x = Natural.val (a x) - Natural.val (b x)

namespace HasGraph
variable {g h : X → Natural.Group F}

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem one : Graph e (fun _ => (1:F)) := by
  simpa only [Term.eval,ops,Lean.Grind.Ring.intCast_one] using Graph.term e (.int 1)

theorem zero : HasGraph e (fun _ => 0) := by
  exact ⟨_,_,one,one,fun _ => Lean.Grind.Field.zero_ne_one.symm,
    fun _ => Lean.Grind.Field.zero_ne_one.symm,fun _ => by grind⟩

theorem of_ne {f : X → F} (a : Graph e f) (nz : ∀ x, f x ≠ 0) :
    HasGraph e (fun x => Natural.val (f x)) := by
  have h : Natural.val (1:F) = 0 := (Natural.value F).one
  exact ⟨_,_,a,one,nz,fun _ => Lean.Grind.Field.zero_ne_one.symm,fun x => by rw [h];grind⟩

theorem of_graph (k : Uniform e) {f : X → F} (a : Graph e f) :
    HasGraph e (fun x => value (Natural.value F) (f x)) := by
  by_cases h : ∃ x, f x = 0
  · obtain ⟨x,hx⟩ := h
    have z (y : X) : f y = 0 := by
      have r := a.preserve k x y (.equal (Graph.var 0) (.int 0))
      simp only [Sentence.holds,Graph.var,Term.eval,adj_eval,Subst.zero] at r
      exact r.mp hx
    simp only [value,z,if_true]
    exact zero
  have nz : ∀ x, f x ≠ 0 := fun x t => h ⟨x,t⟩
  simp only [value,if_neg (nz _)]
  exact of_ne a nz

theorem add (a : HasGraph e g) (b : HasGraph e h) :
    HasGraph e (fun x => g x + h x) := by
  obtain ⟨a,b,ga,gb,na,nb,q⟩ := a
  rename_i k
  obtain ⟨c,d,gc,gd,nc,nd,r⟩ := k
  refine ⟨_,_,ga.mul gc,gb.mul gd,fun x z =>
    nc x ((Lean.Grind.Field.of_mul_eq_zero z).resolve_left (na x)),
    fun x z => nd x ((Lean.Grind.Field.of_mul_eq_zero z).resolve_left (nb x)),?_⟩
  intro x
  dsimp only
  rw [Natural.mul (na x) (nc x),Natural.mul (nb x) (nd x),q,r]
  grind

theorem neg (a : HasGraph e g) : HasGraph e (fun x => -g x) := by
  obtain ⟨a,b,ga,gb,na,nb,q⟩ := a
  exact ⟨_,_,gb,ga,nb,na,fun x => by dsimp only; rw [q]; grind⟩

theorem nat (a : HasGraph e g) (n : Nat) : HasGraph e (fun x => n • g x) := by
  induction n with
  | zero => simp only [NatModule.zero_nsmul]; exact zero
  | succ n ih => simp only [NatModule.add_one_nsmul]; exact ih.add a

theorem scale (a : HasGraph e g) (n : Int) : HasGraph e (fun x => n • g x) := by
  cases n with
  | ofNat n =>
    change HasGraph e (fun x => (n:Int) • g x)
    simp only [IntModule.zsmul_natCast_eq_nsmul]; exact a.nat n
  | negSucc n =>
    change HasGraph e (fun x => -((n+1:Nat):Int) • g x)
    simp only [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    exact (a.nat _).neg

theorem stable (k : Uniform e) (a : HasGraph e g) (x y : X) :
    g x < 0 ↔ g y < 0 := by
  obtain ⟨a,b,ga,gb,na,nb,q⟩ := a
  have := k.values gb ga nb na x y
  rw [q,q]
  grind

theorem total (l : List (X → Natural.Group F)) (t : ∀ f ∈ l, HasGraph e f)
    (p : Row) : HasGraph e (fun x => dot p (l.map (· x))) := by
  induction p generalizing l with
  | nil => exact zero
  | cons i p ih =>
    cases l with
    | nil => exact zero
    | cons f l =>
      exact ((t f (.head _)).scale i).add (ih l fun a m => t a (.tail _ m))

theorem cone_eq (k : Uniform e) (l : List (X → Natural.Group F))
    (t : ∀ f ∈ l, HasGraph e f) (x y : X) :
    cone (l.map (· x)) = cone (l.map (· y)) :=
  funext fun p => propext ((total l t p).stable k x y)

end HasGraph
end EH26.Valued
