module

public import Shen.Structure.Staircase.Constants
public import Shen.Matching

@[expose] public section
namespace BrualdiShen.Staircase
open Finset

abbrev Row := Option Bool
abbrev Col := Bool × Bool

def bit (b : Bool) : ℤ := if b then -1 else 1

def word (a : Row) (b : Col) : ℤ :=
  match a with
  | none => 1
  | some false => bit b.1
  | some true => bit b.2

def corrected (u : Row) (v : Col) (a : Row) (b : Col) : ℤ :=
  if a = u ∧ b = v then -word a b else word a b

def rowFlip (v : Col) (a : Row) : ℤ :=
  if a = none then -word a v else word a v

def colFlip (u : Row) (v b : Col) : ℤ :=
  rowFlip v (some false) * corrected u v (some false) b

def finalWord (u : Row) (v : Col) (a : Row) (b : Col) : ℤ :=
  rowFlip v a * corrected u v a b * colFlip u v b

theorem core_chain : ∀ (u : Row) (v x y : Col),
    (∀ a : Row, finalWord u v a x = -1 → finalWord u v a y = -1) ∨
    (∀ a : Row, finalWord u v a y = -1 → finalWord u v a x = -1) := by
  decide

theorem core_signs : ∀ (u : Row) (v : Col) (a : Row) (b : Col),
    IsSign (rowFlip v a) ∧ IsSign (colFlip u v b) ∧ IsSign (corrected u v a b) := by
  unfold IsSign
  decide

variable {m n : ℕ} {B : Board m n}

structure Pattern (B : Board m n) where
  r : Fin m → ℤ
  c : Fin n → ℤ
  rs : ∀ i, IsSign (r i)
  cs : ∀ x, IsSign (c x)
  row : Fin m → Row
  col : Fin n → Col
  repr : ∀ i x, B i x = r i * word (row i) (col x) * c x

theorem Exceptional.pattern (h : Exceptional B) (hs : ∀ i x, IsSign (B i x)) :
    Nonempty (Pattern B) := by
  classical
  obtain ⟨r,c,hr,hc,root,x,y,z,f⟩ := h
  let s := cuts (fun i w => r i * B i w * c w)
  let a := fun i => if i ∈ s x then some false else if i ∈ s y then some true else none
  have words (w) : ∃ b : Col, ∀ i, (i ∈ s w ↔ word (a i) b = -1) := by
    have aux (i) : i ∈ s x → i ∈ s y → False := fun p q => f.apart ⟨i,p,q⟩
    have classes : s w = ∅ ∨ s w = s x ∨ s w = s y ∨ s w = s x ∪ s y := by
      rw [← show s z = s x ∪ s y from root.cover f]
      exact root.fork_classes f w
    rcases classes with e | e | e | e
    · refine ⟨(false,false),fun i => ?_⟩
      rw [e]
      cases a i with
      | none => simp [word]
      | some b => cases b <;> simp [word,bit]
    · refine ⟨(true,false),fun i => ?_⟩
      rw [e]
      by_cases p : i ∈ s x <;> by_cases q : i ∈ s y <;> simp [a,p,q,word,bit]
    · refine ⟨(false,true),fun i => ?_⟩
      rw [e]
      by_cases p : i ∈ s x <;> by_cases q : i ∈ s y <;> simp [a,p,q,word,bit]
      exact aux i p q
    refine ⟨(true,true),fun i => ?_⟩
    rw [e]
    by_cases p : i ∈ s x <;> by_cases q : i ∈ s y <;> simp [a,p,q,word,bit]
  choose b hb using words
  refine ⟨r,c,hr,hc,a,b,?_⟩
  intro i w
  have he : r i * B i w * c w = -1 ↔ word (a i) (b w) = -1 := hb w i
  have hw : ∀ a b, IsSign (word a b) := by unfold IsSign; decide
  have hh := hw (a i) (b w)
  have hB := hs i w
  unfold IsSign at hh hB
  rcases hr i with d | d <;> rcases hc w with e | e <;> simp [d,e] at he ⊢ <;> omega

namespace Pattern
variable (P : Pattern B)

def rows (u : Row) := univ.filter fun i => P.row i = u
def cols (v : Col) := univ.filter fun x => P.col x = v

/-- Flip any one rectangular class. After normalizing by the original
column word, only the three singleton classes up to sign remain. -/
theorem repair (u : Row) (v : Col) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ SignedStaircase T ∧
      edits B T ≤ (P.rows u).card * (P.cols v).card := by
  let T : Board m n := fun i x => P.r i * corrected u v (P.row i) (P.col x) * P.c x
  let r := fun i => P.r i * rowFlip v (P.row i)
  let c := fun x => P.c x * colFlip u v (P.col x)
  have eq (i x) : r i * T i x * c x = finalWord u v (P.row i) (P.col x) := by
    calc
      _ = (P.r i * P.r i) * (P.c x * P.c x) * finalWord u v (P.row i) (P.col x) := by
        unfold r T c finalWord
        ac_rfl
      _ = _ := by rw [sqSign (P.rs i),sqSign (P.cs x),one_mul,one_mul]
  refine ⟨T,fun i x => mulSign (mulSign (P.rs i)
    (core_signs u v (P.row i) (P.col x)).2.2) (P.cs x),?_,?_⟩
  · refine ⟨r,c,fun i => mulSign (P.rs i) (core_signs u v (P.row i) v).1,
      fun x => mulSign (P.cs x) (core_signs u v u (P.col x)).2.1,?_⟩
    intro x y
    simp only [eq,Set.subset_def,Set.mem_ofPred_eq]
    rcases core_chain u v (P.col x) (P.col y) with h | h
    · exact .inl (fun i => h (P.row i))
    exact .inr (fun i => h (P.row i))
  rw [← card_product]
  unfold edits
  apply card_le_card
  intro p hp
  have ne := (mem_filter.mp hp).2
  by_contra h
  apply ne
  rw [P.repr]
  simp only [rows,cols,mem_product,mem_filter,mem_univ,true_and] at h
  simp only [T,corrected,ite_eq_right h]

end Pattern

theorem edits_triangle (A B T : Board m n) : edits A T ≤ edits A B + edits B T := by
  unfold edits
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  simp only [mem_filter,mem_univ,true_and,mem_union] at hp ⊢
  by_cases h : A p.1 p.2 = B p.1 p.2
  · exact .inr (fun e => hp (h.trans e))
  exact .inl h

end BrualdiShen.Staircase
