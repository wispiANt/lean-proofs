module

public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Reln (n : ℕ) := V n → V n → Prop

structure Graph (n : ℕ) where
  adj : Reln n
  sym : ∀ {u v}, adj u v → adj v u
  loop : ∀ u, ¬ adj u u

variable (G : Graph n) (S : Finset (V n)) (u v : V n)
def nb := S.filter (G.adj u)
def miss := S.filter fun v => v ≠ u ∧ ¬ G.adj u v
/-- Twice the number of missing edges induced by S. -/
def cost := ∑ a ∈ S, (miss G S a).card
/-- The number of undirected edges, counted by summing degrees and halving. -/
def size := (∑ a, (nb G univ a).card) / 2

/-- Every nontrivial cut has at least two edges (connected and bridgeless). -/
def Sturdy : Prop := ∀ P : V n → Prop, ∀ a b, P a → ¬ P b →
  ∀ c d, ∃ i j, P i ∧ ¬ P j ∧ G.adj i j ∧ (i ≠ c ∨ j ≠ d)

def Orients (D : Reln n) := (∀ a b, G.adj a b ↔ D a b ∨ D b a) ∧
  ∀ a b, D a b → ¬ D b a

def Two (D : Reln n) (a b : V n) := a = b ∨ D a b ∨ ∃ c, D a c ∧ D c b
def Three (D : Reln n) (a b : V n) := Two D a b ∨ ∃ c, D a c ∧ Two D c b
def Wins := ∃ D, Orients G D ∧ ∀ a b, Three D a b
/-- The diameter-three forcing property at edge threshold m on the labelled vertex set Fin n. -/
def SizeForces (n m : ℕ) := ∀ G : Graph n, Sturdy G → m ≤ size G → Wins G

variable {G S u v}
@[simp] lemma mem_nb : v ∈ nb G S u ↔ v ∈ S ∧ G.adj u v := mem_filter
@[simp] lemma mem_miss : v ∈ miss G S u ↔ v ∈ S ∧ v ≠ u ∧ ¬ G.adj u v := mem_filter

lemma deg (h : u ∈ S) : (nb G S u).card + (miss G S u).card + 1 = S.card := by
  have he : nb G S u ∪ miss G S u = S.erase u := by
    ext z
    simp
    grind [Graph.loop]
  have hd : Disjoint (nb G S u) (miss G S u) := by
    simp [disjoint_left]
    grind
  rw [← card_union_of_disjoint hd, he, card_erase_add_one h]


lemma loss (G : Graph n) (S : Finset (V n)) (u v : V n) :
    (miss G S v).card ≤ (miss G (S.erase u) v).card + 1 := by
  have h : miss G (S.erase u) v = (miss G S v).erase u := by ext; simp; grind
  rw [h, card_erase_eq_ite]
  split <;> omega

/-- Removing u eliminates both incidences of each missing edge at u. -/
lemma del (G : Graph n) (h : u ∈ S) :
    cost G S = cost G (S.erase u) + 2 * (miss G S u).card := by
  unfold cost
  rw [← sum_erase_add _ _ h]
  have eq : ∀ a ∈ S.erase u, (miss G S a).card =
      (miss G (S.erase u) a).card + if a ∈ miss G S u then 1 else 0 := by
    intro a ha
    have e : miss G (S.erase u) a = (miss G S a).erase u := by ext; simp; grind
    rw [e]
    by_cases k : a ∈ miss G S u
    · rw [if_pos k, card_erase_add_one]
      simp at *
      grind [Graph.sym]
    · rw [if_neg k, erase_eq_of_notMem, add_zero]
      simp at *
      grind [Graph.sym]
  rw [sum_congr rfl eq, sum_add_distrib, sum_boole,Nat.cast_id]
  have e : ((S.erase u).filter fun a => a ∈ miss G S u) = miss G S u := by
    ext; simp; grind
  rw [e]
  omega

lemma one (G : Graph n) (hu : u ∈ S) : 2 * (miss G S u).card ≤ cost G S := by
  rw [del G hu]; omega

lemma two (G : Graph n) (hu : u ∈ S) (hv : v ∈ S) (hne : v ≠ u) :
    2 * ((miss G S u).card + (miss G S v).card) ≤ cost G S + 2 := by
  have := one G (mem_erase.mpr ⟨hne,hv⟩ : v ∈ S.erase u)
  have := loss G S u v
  rw [del G hu]; omega

lemma total (G : Graph n) : (∑ a, (nb G univ a).card) + cost G univ + n = n*n := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun a ha => deg (G := G) (u := a) ha)
  simp [sum_add_distrib, V] at h
  exact h

lemma minTwo (h : Sturdy G) (hn : 2 ≤ n) (a : V n) : 2 ≤ (nb G univ a).card := by
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (V n)).card < (univ : Finset (V n)).card by simp [V]; omega)
  simp at hb
  obtain ⟨i,c,hi,hc,hac,_⟩ := h (· = a) a b rfl hb a a
  obtain ⟨j,d,hj,hd,had,hne⟩ := h (· = a) a b rfl hb a c
  change i = a at hi
  change j = a at hj
  subst i j
  have e : ({c,d} : Finset (V n)) ⊆ nb G univ a := by simp [insert_subset_iff,hac,had]
  have := card_le_card e
  simpa [show c ≠ d by grind] using this

lemma pick {α : Type} [DecidableEq α] {A B : Finset α} (h : B.card < A.card) :
    ∃ a ∈ A, a ∉ B := exists_mem_notMem_of_card_lt_card h

lemma cap {α : Type} [DecidableEq α] (a : α) (s : Finset α) :
    (insert a s).card ≤ s.card + 1 := card_insert_le _ _

lemma appendTwo {D : Reln n} {a b c : V n} (h : Two D a b) (e : D b c) : Three D a c := by
  rcases h with rfl|h|⟨d,i,j⟩
  · exact .inl (.inr (.inl e))
  · exact .inr ⟨_,h,.inr (.inl e)⟩
  · exact .inr ⟨_,i,.inr (.inr ⟨_,j,e⟩)⟩

lemma formula (G : Graph n) (hn : 3 ≤ n) :
    (∑ a, (nb G univ a).card) + cost G univ + 6 =
    (n-2).choose 2 * 2 + 4*n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3+m-2 = m+1 by omega]
  have a := Nat.add_one_mul_choose_eq m 1
  rw [Nat.choose_one_right] at a
  have eq : (3+m)*(3+m)+6 = (m+1)*m + 4*(3+m)+(3+m) := by ring
  change (m+1)*m = (m+1).choose 2 * 2 at a
  have := total G
  omega

lemma threshold (G : Graph n) (hn : 3 ≤ n) :
    (n-2).choose 2 + 4 ≤ size G ↔ cost G univ + 14 ≤ 4*n := by
  have := formula G hn
  unfold size
  omega
