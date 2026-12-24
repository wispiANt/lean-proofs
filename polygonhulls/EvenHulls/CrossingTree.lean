module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls
open Relation Finset
open scoped Classical

/-- One of two rooted cuts contains the other, or the two are disjoint. -/
def Laminar {α : Type*} (f g : α → Prop) : Prop :=
  (∀ x, f x → g x) ∨ (∀ x, g x → f x) ∨ (∀ x, f x → ¬ g x)

namespace CrossingTree
variable {α : Type*} [DecidableEq α] {S : Finset α}
  {adj : α → α → Prop} {a b : α} {f : α → Prop}

def step (adj : α → α → Prop) (S : Finset α) (f : α → Prop) (r : Prop) (x y : α) : Prop :=
  adj x y ∧ x ∈ S ∧ y ∈ S ∧ (f x ↔ r) ∧ (f y ↔ r)

def connected (adj : α → α → Prop) (S : Finset α) (f : α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (f x ↔ f y) → ReflTransGen (step adj S f (f x)) x y

/-- Collapse a newly added leaf b onto its parent a. -/
def back (a b x : α) : α := if x = b then a else x

theorem old (a : α) (hb : b ∉ S) {x : α} (hx : x ∈ S) : back a b x = x :=
  ite_eq_right (show x ≠ b by rintro rfl; exact hb hx)

theorem mem_back (ha : a ∈ S) {x : α} (hx : x ∈ insert b S) : back a b x ∈ S := by
  unfold back
  split
  · exact ha
  · exact (mem_insert.mp hx).resolve_left (by assumption)

theorem extend (ha : a ∈ S) (hb : b ∉ S) (hab : adj a b) (hba : adj b a)
    (hf : connected adj S f) : connected adj (insert b S) (f ∘ back a b) := by
  intro x hx y hy hxy
  let R := step adj (insert b S) (f ∘ back a b) (f (back a b x))
  have h₁ : ReflTransGen R x (back a b x) := by
    rcases mem_insert.mp hx with rfl | h
    · have h : back a x x = a := by simp [back]
      rw [h]
      exact .single ⟨hba,hx,mem_insert_of_mem ha,Iff.rfl,by simp [old a hb ha,h]⟩
    · rw [old a hb h]
  have h₂ : ReflTransGen R (back a b y) y := by
    rcases mem_insert.mp hy with rfl | h
    · have h : back a y y = a := by simp [back]
      rw [h]
      refine .single ⟨hab,mem_insert_of_mem ha,hy,?_,hxy.symm⟩
      change f (back a y a) ↔ f (back a y x)
      rw [old a hb ha]
      simpa only [Function.comp_apply,h] using hxy.symm
    · rw [old a hb h]
  refine h₁.trans (ReflTransGen.trans ?_ h₂)
  refine ReflTransGen.mono ?_ _ _ (hf _ (mem_back ha hx) _ (mem_back ha hy) hxy)
  rintro i j ⟨hij,hi,hj,hi',hj'⟩
  exact ⟨hij,mem_insert_of_mem hi,mem_insert_of_mem hj,by simpa [old a hb hi] using hi',
    by simpa [old a hb hj] using hj'⟩

theorem singleton (hb : b ∉ S) (hS : connected adj S (fun _ => False)) :
    connected adj (insert b S) (fun x => x = b) := by
  intro x hx y hy hxy
  change x = b ↔ y = b at hxy
  by_cases hx' : x = b
  · rw [hx', hxy.mp hx']
  have hy' := mt hxy.mpr hx'
  refine ReflTransGen.mono ?_ _ _ (hS _ ((mem_insert.mp hx).resolve_left hx')
    _ ((mem_insert.mp hy).resolve_left hy') Iff.rfl)
  rintro i j ⟨hij,hi,hj,_⟩
  exact ⟨hij,mem_insert_of_mem hi,mem_insert_of_mem hj,
    iff_of_false (by rintro rfl; exact hb hi) hx',
    iff_of_false (by rintro rfl; exact hb hj) hx'⟩

theorem leave (ha : a ∈ S) (hb : b ∉ S) (hab : ReflTransGen adj a b) :
    ∃ x ∈ S, ∃ y ∉ S, adj x y := by
  induction hab with
  | refl => exact (hb ha).elim
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ S
    · exact ⟨x,hx,y,hb,hxy⟩
    · exact ih hx


variable {k : ℕ} {p : α → Point} {root : α} {v : Fin k → Point} {F : Fin k → α → Prop}

structure Data (adj : α → α → Prop) (p : α → Point) (root : α)
    (S : Finset α) (v : Fin k → Point) (F : Fin k → α → Prop) : Prop where
  mem : root ∈ S
  size : S.card = k + 1
  all : connected adj S (fun _ => False)
  sides : ∀ e, connected adj S (F e)
  root_off : ∀ e, ¬F e root
  nested : ∀ e t, Laminar (F e) (F t)
  edge : ∀ e, ∃ i ∈ S, ∃ j ∈ S, adj i j ∧ ¬F e i ∧ F e j ∧ v e = p j - p i
  sum : ∀ i ∈ S, p i = p root + ∑ e, if F e i then v e else 0

def newV (p : α → Point) (a b : α) (v : Fin k → Point) : Fin (k+1) → Point :=
  Fin.cases (p b - p a) v

def newF (a b : α) (F : Fin k → α → Prop) : Fin (k+1) → α → Prop :=
  Fin.cases (fun x => x = b) (fun e => F e ∘ back a b)

theorem add_leaf (d : Data adj p root S v F) (ha : a ∈ S) (hb : b ∉ S)
    (hab : adj a b) (hba : adj b a) :
    Data adj p root (insert b S) (newV p a b v) (newF a b F) := by
  have hba' : a ≠ b := by rintro rfl; exact hb ha
  have hbr : root ≠ b := by rintro rfl; exact hb d.mem
  refine ⟨mem_insert_of_mem d.mem, by rw [card_insert_of_notMem hb,d.size],
    extend ha hb hab hba d.all, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    exact ⟨singleton hb d.all, fun e => extend ha hb hab hba (d.sides e)⟩
  · rw [Fin.forall_fin_succ]
    refine ⟨hbr, fun e => ?_⟩
    change ¬F e (back a b root)
    rw [old a hb d.mem]
    exact d.root_off e
  · simp only [Fin.forall_fin_succ, newF, Fin.cases_succ, Fin.cases_zero]
    refine ⟨⟨.inl (fun _ h => h),?_⟩,?_⟩
    · intro t
      by_cases ht : F t (back a b b)
      · exact .inl (by rintro x rfl; exact ht)
      · exact .inr (.inr (by rintro x rfl; exact ht))
    intro e
    constructor
    · by_cases he : F e (back a b b)
      · exact .inr (.inl (by rintro x rfl; exact he))
      · exact .inr (.inr (by rintro x hx rfl; exact he hx))
    intro t
    rcases d.nested e t with h|h|h
    · exact .inl (fun x => h (back a b x))
    · exact .inr (.inl (fun x => h (back a b x)))
    · exact .inr (.inr (fun x => h (back a b x)))
  · rw [Fin.forall_fin_succ]
    refine ⟨⟨a,mem_insert_of_mem ha,b,mem_insert_self ..,hab,hba',rfl,rfl⟩,?_⟩
    intro e
    obtain ⟨i,hi,j,hj,hij,hi',hj',hv⟩ := d.edge e
    refine ⟨i,mem_insert_of_mem hi,j,mem_insert_of_mem hj,hij,?_,?_,hv⟩
    · change ¬F e (back a b i)
      rwa [old a hb hi]
    · change F e (back a b j)
      rwa [old a hb hj]
  · intro i hi
    rw [Fin.sum_univ_succ]
    simp only [newF,newV,Fin.cases_succ,Fin.cases_zero,Function.comp_apply]
    rcases mem_insert.mp hi with rfl | hi
    · simp only [back,ite_true]
      rw [add_left_comm, ← d.sum a ha, sub_add_cancel]
    · have hne : i ≠ b := by intro h; exact hb (h ▸ hi)
      simp only [hne,ite_false, zero_add]
      simp only [old a hb hi]
      exact d.sum i hi


/-- Build the tree one leaf at a time. No choice of a traversal order
or labels for the vertices is needed. -/
theorem grow [Fintype α] (p : α → Point) (root : α)
    (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ i j, ReflTransGen adj i j)
    (k : ℕ) (hk : k < Fintype.card α) :
    ∃ (S : Finset α) (v : Fin k → Point) (F : Fin k → α → Prop), Data adj p root S v F := by
  induction k with
  | zero =>
    refine ⟨{root},Fin.elim0,Fin.elim0,mem_singleton_self _,card_singleton _,?_,
      fun e => Fin.elim0 e,fun e => Fin.elim0 e,fun e => Fin.elim0 e,
      fun e => Fin.elim0 e,?_⟩
    · intro x hx y hy _
      rw [mem_singleton.mp hx,mem_singleton.mp hy]
    · intro i hi
      simp [mem_singleton.mp hi]
  | succ k ih =>
    obtain ⟨S,v,F,d⟩ := ih (by omega)
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset α).card by rw [card_univ,d.size]; exact hk)
    obtain ⟨a,ha,b,hb,hab⟩ := leave d.mem hy (hconn root y)
    exact ⟨_,_,_,add_leaf d ha hb hab (hsym _ _ hab)⟩

end CrossingTree

/-- Tree edge vectors and the corresponding laminar cuts, rooted at root.
Both shores of each cut are connected using only edges of the given graph. -/
theorem spanning_tree_cuts {n : ℕ} (p : Fin n → Point) (root : Fin n)
    (adj : Fin n → Fin n → Prop) (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ i j, ReflTransGen adj i j) :
    ∃ (v : Fin (n-1) → Point) (f : Fin (n-1) → Fin n → Prop),
      (∀ e, ∃ i j, adj i j ∧ ¬f e i ∧ f e j ∧ v e = p j - p i) ∧
      (∀ e, ¬ f e root) ∧
      (∀ e t, Laminar (f e) (f t)) ∧
      (∀ e a b, (f e a ↔ f e b) → ReflTransGen
        (fun x y => adj x y ∧ (f e x ↔ f e a) ∧ (f e y ↔ f e a)) a b) ∧
      ∀ i, p i = p root + ∑ e, if f e i then v e else 0 := by
  have hn := root.isLt
  obtain ⟨S,v,f,d⟩ := CrossingTree.grow p root hsym hconn (n-1) (by rw [Fintype.card_fin]; omega)
  have hS := eq_univ_of_card S (by rw [d.size,Fintype.card_fin]; omega)
  have hmem (i : Fin n) : i ∈ S := hS.symm ▸ mem_univ i
  refine ⟨v,f,?_,d.root_off,d.nested,?_,fun i => d.sum i (hmem i)⟩
  · intro e
    obtain ⟨i,_,j,_,h⟩ := d.edge e
    exact ⟨i,j,h⟩
  · intro e a b h
    refine ReflTransGen.mono ?_ _ _ (d.sides e a (hmem a) b (hmem b) h)
    exact fun _ _ hxy => ⟨hxy.1,hxy.2.2.2⟩

end EvenHulls
