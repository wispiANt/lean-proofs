module

public import EH26.CellsTransport

/-! A finite list of discrete signatures determined before sampling.
Only answer comparisons are recorded. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker EH25.Opt
open scoped Classical

def Limited {X Y : Type} (f : X → Y) := ∃ l : List Y, ∀ x, f x ∈ l

namespace Limited
variable {X Y Z : Type} {f : X → Y} {g : X → Z}
theorem pair (h : Limited f) (k : Limited g) : Limited (fun x => (f x,g x)) := by
  obtain ⟨l,p⟩ := h
  obtain ⟨m,q⟩ := k
  exact ⟨pairs Prod.mk l m,fun x => pair_mem.mpr ⟨_,p x,_,q x,rfl⟩⟩

theorem map (h : Limited f) (u : Y → Z) : Limited (fun x => u (f x)) := by
  obtain ⟨l,p⟩ := h
  exact ⟨l.map u,fun x => List.mem_map.mpr ⟨_,p x,rfl⟩⟩

theorem boolean (f : X → Bool) : Limited f :=
  ⟨[true,false],fun x => by cases f x <;> simp⟩

theorem list {I : Type} (l : List I) {u : X → I → Y}
    (h : ∀ i, Limited (fun x => u x i)) : Limited (fun x => l.map (u x)) := by
  induction l with
  | nil => exact ⟨[[]],fun _ => List.mem_cons_self⟩
  | cons i l ih => exact ((h i).pair ih).map (fun p => p.1 :: p.2)

theorem bound {u : X → Nat} {n : Nat} (h : ∀ x, u x < n) : Limited u :=
  ⟨List.range n,fun x => List.mem_range.mpr (h x)⟩

theorem representatives (h : Limited f) :
    ∃ l : List X, ∀ x, ∃ y ∈ l, f x = f y := by
  obtain ⟨l,m⟩ := h
  let pick (b : Y) : List X := if e : ∃ x, f x = b then [e.choose] else []
  refine ⟨l.flatMap pick,fun x => ?_⟩
  have e : ∃ y, f y = f x := ⟨_,rfl⟩
  have a : e.choose ∈ pick (f x) := by
    rw [show pick (f x) = [e.choose] from dif_pos e]
    exact List.mem_cons_self
  exact ⟨e.choose,List.mem_flatMap.mpr ⟨_,m x,a⟩,e.choose_spec.symm⟩

end Limited

theorem map_index {X : Type} {f g : Nat → X} {n : Nat}
    (e : (List.range n).map f = (List.range n).map g) (i : Nat) (hi : i < n) :
    f i = g i := by
  have h := congrArg (fun l : List X => l[i]?) e
  simpa only [List.getElem?_map,List.getElem?_eq_getElem (show i < (List.range n).length by
    simpa using hi),List.getElem_range,Option.map_some,Option.some.injEq] using h

structure Address (C : Calendar) (k G : Nat) where
  copy : Copy
  leaf : Nat
  valid : Refinement k C.stop C.level copy.code copy.tree
  listed : copy.code ∈ Code.codes k (cap k)
  group : copy.group < G
  small : copy.leaves leaf

variable {k G : Nat} {C : Calendar}

def labels (q : Tree) (n m : Nat) :=
  (List.range m).map fun t => (List.range n).map fun i =>
    (decide (0 < q t i),(List.range n).map fun j => decide (q t i < q t j))

namespace Address

def signature (a : Address C k G) :=
  (a.copy.code,a.copy.group,a.leaf,labels a.copy.tree (cap k) C.stop)

theorem limited : Limited (signature (C:=C) (k:=k) (G:=G)) := by
  have codes : Limited (fun a : Address C k G => a.copy.code) :=
    ⟨Code.codes k (cap k),fun a => a.listed⟩
  have groups : Limited (fun a : Address C k G => a.copy.group) :=
    Limited.bound (n:=G) (fun a => a.group)
  have leafs : Limited (fun a : Address C k G => a.leaf) :=
    Limited.bound (n:=cap k) (fun a => Nat.lt_of_le_of_lt a.small a.valid.legal.1)
  refine codes.pair (groups.pair (leafs.pair ?_))
  unfold labels
  apply Limited.list
  intro t
  apply Limited.list
  intro i
  exact (Limited.boolean _).pair (Limited.list _ (fun j => Limited.boolean _))

theorem same {a b : Address C k G} (e : a.signature = b.signature) :
    Same a.copy b.copy ∧ a.leaf = b.leaf := by
  simp only [signature,Prod.mk.injEq] at e
  have u : a.copy.code.last = b.copy.code.last := by rw [e.1]
  have cmp (t i : Nat) (hi : i ≤ a.copy.code.last) :
      (0 < a.copy.tree t i ↔ 0 < b.copy.tree t i) ∧
      ∀ j ≤ a.copy.code.last, (a.copy.tree t i < a.copy.tree t j ↔ b.copy.tree t i < b.copy.tree t j) := by
    by_cases ht : t < C.stop
    · have n := a.valid.legal.1
      have k := map_index (map_index e.2.2.2 t ht) i (Nat.lt_of_le_of_lt hi n)
      rw [Prod.mk.injEq] at k
      refine ⟨by simpa using k.1,fun j hj => ?_⟩
      simpa using map_index k.2 j (Nat.lt_of_le_of_lt hj n)
    · have x (l) (hl : l ≤ a.copy.code.last) : a.copy.tree t l = 0 :=
        Nat.eq_zero_of_not_pos fun p => ht (a.valid.finite _ _ hl p).1
      have y (l) (hl : l ≤ a.copy.code.last) : b.copy.tree t l = 0 :=
        Nat.eq_zero_of_not_pos fun p => ht (b.valid.finite _ _ (by omega) p).1
      exact ⟨by rw [x _ hi,y _ hi],fun j hj => by rw [x _ hi,y _ hi,x _ hj,y _ hj]⟩
  exact ⟨⟨e.1,e.2.1,fun t i h => (cmp t i h).1,fun t i j h => (cmp t i h).2 j⟩,e.2.2.1⟩

end Address

end EH26.Cells
