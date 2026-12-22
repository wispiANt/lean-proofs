module

public import EH26.Det48Growth
public import EH26.Seed48Entries

/-! A finite common table for the two rectangular matrices of every
color. Its entries are uniquely definable over exterior samples. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {n k : Nat}

def entries (D : Rect F k n) :=
  (List.finRange k).flatMap (fun i => List.ofFn (D i))

omit [Lean.Grind.Field F] [LT F] in
theorem mem_entries (D : Rect F k n) (x : F) :
    x ∈ entries D ↔ ∃ i j, D i j = x := by
  simp only [entries,List.mem_flatMap,List.mem_ofFn]
  constructor
  · rintro ⟨i,_,j,e⟩; exact ⟨i,j,e⟩
  · rintro ⟨i,j,e⟩; exact ⟨i,by simp [List.finRange],j,e⟩

omit [Lean.Grind.Field F] [LT F] in
theorem pack (cs : List C) (full : ∀ b, b ∈ cs) (terms : Fin n → Term)
    (dim : C → Nat) (D : ∀ b, Rect F (dim b) n) (B : ∀ b, Rect F n (dim b))
    (K : F → Prop) (kd : ∀ b i j, K (D b i j)) (kb : ∀ b i j, K (B b i j)) :
    ∃ m, ∃ a : Fin m → F, ∃ u : ∀ b, Fin (dim b) → Fin n → Fin m,
      ∃ v : ∀ b, Fin n → Fin (dim b) → Fin m,
        (∀ i, K (a i)) ∧
        (∀ b, (Layout.mk dim u v terms).readD b a = D b) ∧
        (∀ b, (Layout.mk dim u v terms).readB b a = B b) := by
  let vs := cs.flatMap fun b => entries (D b) ++ entries (B b)
  have name (x : F) (h : x ∈ vs) : ∃ i, vs.get i = x := by
    obtain ⟨i,k,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,k⟩,e⟩
  have d (b : C) (i : Fin (dim b)) (j : Fin n) := name (D b i j)
    (List.mem_flatMap.mpr ⟨b,full b,List.mem_append_left _
      ((mem_entries _ _).mpr ⟨i,j,rfl⟩)⟩)
  have e (b : C) (i : Fin n) (j : Fin (dim b)) := name (B b i j)
    (List.mem_flatMap.mpr ⟨b,full b,List.mem_append_right _
      ((mem_entries _ _).mpr ⟨i,j,rfl⟩)⟩)
  refine ⟨vs.length,vs.get,fun b i j => (d b i j).choose,fun b i j => (e b i j).choose,
    ?_,fun b => funext fun i => funext fun j => (d b i j).choose_spec,
    fun b => funext fun i => funext fun j => (e b i j).choose_spec⟩
  intro i
  have h : vs.get i ∈ vs := List.get_mem _ _
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp m with u|u
  · obtain ⟨j,l,t⟩ := (mem_entries _ _).mp u
    rw [← t]; exact kd _ _ _
  obtain ⟨j,l,t⟩ := (mem_entries _ _).mp u
  rw [← t]; exact kb _ _ _

def col (d : Data C F) (terms : Fin n → Term) (x : Index) : Col F n :=
  fun j => (terms j).eval (ops F) (fun l _ k => if l = 0 then d.X x k else d.Z x k)

abbrev Slice (d : Data C F) (J : Window) (b : C) :=
  {i : Index // J.In i ∧ d.color i = b}

variable (d : Data C F) (J : Window) (terms : Fin n → Term)
variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] [LT F] in
theorem dense (paint : Index.painted d.color) (b : C) : Dense (Slice d J b) := by
  intro x y xy
  obtain ⟨z,l,r,e⟩ := paint.1 x.val y.val xy b
  exact ⟨⟨z,⟨Lean.Grind.Preorder.lt_trans x.property.1.1 l,
    Lean.Grind.Preorder.lt_trans r y.property.1.2⟩,e⟩,l,r⟩

structure Samples (b : C) where
  dim : Nat
  rows : List (Fin n)
  sgn : F
  left : List (Col F n)
  right : List (Col F n)
  data : Det48.Data rows sgn left right dim (fun i : Slice d J b => col d terms i.val)
  span : ∀ i : Slice d J b, Det48.Span left (col d terms i.val)

end EH26.Frame.Seed48
