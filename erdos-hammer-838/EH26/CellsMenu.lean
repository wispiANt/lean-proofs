module

public import EH26.CellsTrim

/-! A finite list of ways of reading a bounded pool of earlier
triangles. The list of rules is independent of the pool itself,
all original answer names and the law used to sample a reading. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker EH25.Opt
open scoped Classical

variable {C : Calendar} {k G m : Nat}

abbrev Pool := List Triangle

def available (l : Pool) (U : Triangle) := U = blank 0 0 ∨ U ∈ l

def Covered (a : Copy) (M : Moves) (l : Pool) :=
  ∀ t i, a.leaves i → 0 < a.tree t i → available l (M t (a.tree t i))

theorem cover_change {a b : Copy} {M N : Moves} {l : Pool} (e : Same a b)
    (h : Covered a M l) (v : Aligned a.code.last a.tree b.tree M N) :
    Covered b N l := by
  intro t i hi p
  have u := (e.leaf i).mpr hi
  rw [← v _ _ u]
  exact h _ _ u ((e.pattern.pos _ _ u).mpr p)

def readIndex (l : Pool) (U : Triangle) := l.idxOf U

theorem recover {l : Pool} {U : Triangle} (h : available l U) :
    l.getD (readIndex l U) (blank 0 0) = U := by
  rw [readIndex,List.getD_eq_getElem?_getD]
  by_cases e : U ∈ l
  · rw [lookup e]; rfl
  · rw [List.idxOf_eq_length e,List.getElem?_eq_none (Nat.le_refl _)]
    exact (h.resolve_right e).symm

structure Table (m : Nat) where
  index : Nat → Nat → Nat
  bound : ∀ t i, index t i ≤ m

def Table.rows (C : Calendar) (k : Nat) (u : Table m) :=
  (List.range C.stop).map fun t => (List.range (cap k)).map (u.index t)

theorem tables (C : Calendar) (k m : Nat) :
    ∃ l : List (Table m), ∀ v : Table m, ∃ u ∈ l,
      ∀ t < C.stop, ∀ i < cap k, v.index t i = u.index t i := by
  have h : Limited (Table.rows (m:=m) C k) := by
    unfold Table.rows
    apply Limited.list
    intro t
    apply Limited.list
    intro i
    exact Limited.bound (n:=m+1) (fun x => Nat.lt_succ_of_le (x.bound t i))
  obtain ⟨l,p⟩ := h.representatives
  refine ⟨l,fun v => ?_⟩
  obtain ⟨u,hu,e⟩ := p v
  exact ⟨u,hu,fun t ht i hi => map_index (map_index e t ht) i hi⟩

def indexed (a : Copy) (u : Table m) (l : Pool) : Moves :=
  fun t b => if h : ∃ i, a.leaves i ∧ a.tree t i = b then
    l.getD (u.index t h.choose) (blank 0 0) else blank 0 0

theorem index_match (a : Address C k G) (M : Moves) (l : Pool) (h : Covered a.copy M l)
    (v : Table m) (e : ∀ t < C.stop, ∀ i < cap k,
      readIndex l (M t (a.copy.tree t i)) = v.index t i) :
    Matches a.copy (indexed a.copy v l) M := by
  intro t i hi p
  have ok : ∃ j, a.copy.leaves j ∧ a.copy.tree t j = a.copy.tree t i := ⟨_,hi,rfl⟩
  have ht := (a.valid.finite _ _ hi p).1
  have hj := Nat.lt_of_le_of_lt ok.choose_spec.1 a.valid.legal.1
  unfold indexed
  rw [dif_pos ok,← e t ht _ hj,ok.choose_spec.2]
  exact recover (h _ _ hi p)

abbrev Rule (C : Calendar) (k G : Nat) := Pool → Packet C k G

def recipe (a : Address C k G) (u : Table m) : Rule C k G :=
  fun l => (some a,indexed a.copy u l)

structure Menu (C : Calendar) (k G m : Nat) where
  rules : List (Rule C k G)
  dummy : (fun _ => (none,blank)) ∈ rules
  covers : ∀ l : Pool, l.length ≤ m → ∀ a : Address C k G, ∀ M, Covered a.copy M l →
    ∃ r ∈ rules, ∀ T s, test T s (r l) = test T s (some a,M)

theorem menu_exists (C : Calendar) (k G m : Nat) : Nonempty (Menu C k G m) := by
  obtain ⟨as,h⟩ := (Address.limited (C:=C) (k:=k) (G:=G)).representatives
  obtain ⟨us,j⟩ := tables C k m
  refine ⟨⟨(fun _ => (none,blank)) :: pairs recipe as us,List.mem_cons_self,?_⟩⟩
  intro l len a M cov
  obtain ⟨b,hb,eq⟩ := h a
  obtain ⟨same,leaf⟩ := Address.same eq
  obtain ⟨N,align⟩ := same.pattern.align M
  let v : Table m := ⟨fun t i => readIndex l (N t (b.copy.tree t i)),
    fun _ _ => Nat.le_trans List.idxOf_le_length len⟩
  obtain ⟨u,hu,e⟩ := j v
  have mat := index_match b N l (cover_change same cov align) u e
  refine ⟨recipe b u,List.mem_cons_of_mem _ (pair_mem.mpr ⟨_,hb,_,hu,rfl⟩),fun T s => ?_⟩
  funext d
  apply propext
  simp only [recipe,test]
  have r : Matches b.copy N (indexed b.copy u l) := fun _ _ hi p => (mat _ _ hi p).symm
  apply Iff.trans (b:=Q C (T.system G) b.copy (C.slots-(s+1)) (s+1)
    (b.copy.addr C s b.leaf) N d)
  · exact ⟨mat.take (fun _ x => x.1),r.take (fun _ x => x.1)⟩
  rw [← leaf,← same.addr C s _ a.small]
  exact (same.q _ _ _ _ _ (fun _ t => t.1) align).symm

end EH26.Cells
