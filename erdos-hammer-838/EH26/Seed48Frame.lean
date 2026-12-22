module

public import EH26.Cell48
public import EH26.Seed48Pack

/-! From determinant samples to a minimal program with transportable cells. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 Field47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] {n : Nat}
variable {d : Data C F} {J : Window} {terms : Fin n → Term} {b : C}

namespace Samples
variable (s : Samples d J terms b)
def D := Det48.read s.rows s.sgn s.left s.right s.dim

def Named (e : Env F) :=
  Defined e s.sgn ∧ (∀ v ∈ s.left, ∀ i, Defined e (v i)) ∧
    (∀ v ∈ s.right, ∀ i, Defined e (v i))

theorem make {e : Env F} (h : s.Named e) :
    (∀ i j, Defined e (s.D i j)) ∧ ∃ B : Rect F n s.dim,
      compose s.D B = delta F ∧ (∀ i j, Defined e (B i j)) ∧
      ∀ i : Slice d J b, applyMat B (applyMat s.D (col d terms i.val)) = col d terms i.val := by
  have c := defined_closed e
  have kd : ∀ i j, Defined e (s.D i j) := read_closed c _ h.1 h.2.1 h.2.2
  have len := s.data.left
  let V := fun i : Fin s.dim => s.left.get ⟨i.val,by omega⟩
  have m (i) : V i ∈ s.left := List.get_mem _ _
  have nz (i : Fin s.dim) : Det48.coord s.rows s.sgn s.left s.right (V i) i.val ≠ 0 :=
    Lean.Grind.Preorder.ne_of_gt (s.data.diag i)
  obtain ⟨B,inv,recov⟩ := Det48.inverse s.rows s.sgn s.left s.right s.dim len nz
  refine ⟨kd,B,inv,?_,fun i => recov _ (s.span i)⟩
  apply inverse_closed c s.D B V kd (fun i => h.2.1 _ (m i))
  · intro i j lt
    have mem : V i ∈ s.left.take j.val := by
      have hi : i.val < (s.left.take j.val).length := by simp; omega
      simpa [V] using List.getElem_mem hi
    rw [D,Det48.apply_read,Det48.coord,Det48.col_repeat_left _ _ _ _ mem,
      Lean.Grind.Semiring.mul_zero]
  · intro i
    rw [D,Det48.apply_read]
    exact nz i
  · exact fun i => recov _ (.sample (m i))

end Samples

variable (d : Data C F) (J : Window) (terms : Fin n → Term) (l r : List Index)
variable (h : Profile d l r J) (s : ∀ b, Samples d J terms b)
  (names : ∀ b, (s b).Named (raw d (l++r)))
include h names

theorem table :
    ∃ m, ∃ L : Layout C n m, ∃ a : Fin m → F, L.terms = terms ∧
      (∀ j, Defined (raw d (l++r)) (a j)) ∧ Works d L a J := by
  have k := fun b => (s b).make (names b)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice (fun b => (k b).2)
  obtain ⟨m,a,u,v,ha,hd,hc⟩ := pack d.colors h.full terms (fun b => (s b).dim)
    (fun b => (s b).D) B _ (fun b => (k b).1) (fun b => (hB b).2.1)
  let L := Layout.mk (fun b => (s b).dim) u v terms
  refine ⟨m,L,a,rfl,ha,?_,?_,?_⟩
  · intro b
    rw [hd,hc]
    exact (hB b).1
  · intro i hi
    let x : Slice d J (d.color i) := ⟨i,hi,rfl⟩
    dsimp only
    rw [hd,hc]
    exact ⟨(hB _).2.2 x,(s _).data.pos x⟩
  · intro i j hi hj lt eq
    rw [hd]
    let x : Slice d J (d.color i) := ⟨i,hi,rfl⟩
    let y : Slice d J (d.color i) := ⟨j,hj,eq.symm⟩
    intro a b ab
    have g := (s _).data.tiny (dense d J h.paint _) x y lt a b ab 2
    rw [show (2:Nat) = 1+1 from rfl,Lean.Grind.NatModule.add_nsmul,Lean.Grind.NatModule.one_nsmul] at g
    exact g

attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable [DecidableEq C]

theorem from_samples (iv : P.IVT F) :
    ∃ m, ∃ L : Layout C n m, ∃ a : Fin m → F, L.terms = terms ∧ Works d L a J ∧
    ∃ t, (∀ ys, Increasing ys → J.On (ys.map (copy t))) ∧
      ∃ g N, Reach (model d L a iv t g) N ∧ Minimal N ∧ N.vs.length ≤ m ∧
        ∀ cuts : Nat → Index → Prop, (∀ u i, cuts u i → cuts (u+1) i) →
          (∀ i, i < N.vs.length → Room (cuts i) (cuts (i+1))) →
          (∃ z, ∀ i, i < z → cuts 0 i) → Cell48.Reserved N cuts := by
  obtain ⟨m,L,a,e,defs,w⟩ := table d J terms l r h s names
  obtain ⟨t,on',g,N,reach,min,len,force⟩ := minimize d L a J iv l r h defs w
  exact ⟨m,L,a,e,w,t,on',g,N,reach,min,len,fun cuts inc room start =>
    Cell48.reserve N cuts (force cuts inc room) start⟩

end EH26.Frame.Seed48
