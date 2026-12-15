module

public import MatchingDiameter.Slots

@[expose] public section
open Equiv Equiv.Perm Finset
namespace MatchingDiameter
variable {α : Type} [DecidableEq α] {s : Perm α} {u : Finset α}

def turn (s : Perm α) (u : Finset α) : α ⊕ α → α ⊕ α
  | .inl x => if x ∈ u then .inr (s x) else .inl x
  | .inr y => if s.symm y ∈ u then .inl (s.symm y) else .inr y

lemma turn_twice (s : Perm α) (u : Finset α) : Function.Involutive (turn s u) := by
  rintro (x|y)
  · by_cases h : x ∈ u <;> simp [turn,h]
  · by_cases h : s.symm y ∈ u <;> simp [turn,h]

def flipEdges (s : Perm α) (u : Finset α) : Perm (α ⊕ α) :=
  ⟨turn s u,turn s u,turn_twice s u,turn_twice s u⟩

@[simp] lemma flip_apply (s : Perm α) (u : Finset α) (x) : flipEdges s u x = turn s u x := rfl
lemma flip_fixed (s : Perm α) (u : Finset α) :
    (cross s).relabel (flipEdges s u) = cross s := by
  apply relabel_eq
  rintro (x|y)
  · by_cases h : x ∈ u <;> simp [turn,h]
  · by_cases h : s.symm y ∈ u <;> simp [turn,h]

def step (s : Perm α) (u : Finset α) (x : α) :=
  if x ∈ u then s x else if s.symm x ∈ u then s.symm x else x

lemma Slots.twice (h : Slots s u) : Function.Involutive (step s u) := by
  intro x
  by_cases hx : x ∈ u
  · simp [step,hx,h x hx]
  by_cases hy : s.symm x ∈ u <;> simp [step,hx,hy]

def Slots.batch (h : Slots s u) : Perm α := ⟨step s u, step s u,h.twice,h.twice⟩

@[simp] lemma batch_apply (h : Slots s u) (x) : h.batch x = step s u x := rfl
@[simp] lemma batch_inv (h : Slots s u) (x) : h.batch.symm x = step s u x := rfl
lemma Slots.template (h : Slots s u) :
    (cross (1 : Perm α)).relabel ((flipEdges s u).trans (flipEdges 1 u)) =
      cross h.batch := by
  apply relabel_eq
  have pre (x) (hx : x ∈ u) : s.symm x ∉ u := fun k =>
    h _ k (by simpa using hx)
  have one (a : α) : (1 : Perm α).symm a = a := rfl
  rintro (x|x) <;> by_cases hx : x ∈ u
  all_goals
    first
    | simp [turn,one,hx,pre x hx,h x hx,step]
    | by_cases hy : s.symm x ∈ u <;> simp [turn,one,hx,hy,step]

variable [Fintype α]
lemma Slots.batch_type (h : Slots s u) :
    h.batch.cycleType = Multiset.replicate u.card 2 := by
  have hs : h.batch.support = u ∪ u.image s := by
    ext x
    rw [mem_support, mem_union, mem_image]
    change step s u x ≠ x ↔ _
    by_cases hx : x ∈ u
    · simp [step,hx,h.moves hx]
    by_cases hy : s.symm x ∈ u
    · have ne : s.symm x ≠ x := fun e => hx (e ▸ hy)
      exact iff_of_true (by simp [step,hx,hy,ne]) (.inr ⟨_,hy,s.apply_symm_apply _⟩)
    · simp [step,hx,hy]
      intro a ha he
      exact hy (by rw [← he, symm_apply_apply]; exact ha)
  have d : _root_.Disjoint u (u.image s) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact h a ha hx
  have e : h.batch ^ 2 = 1 := by ext x; rw [sq]; exact h.twice x
  have ht := cycleType_of_pow_prime_eq_one e
  have hc := sum_cycleType h.batch
  rw [hs,card_union_of_disjoint d,card_image_of_injective _ s.injective,ht,
    Multiset.sum_replicate,smul_eq_mul] at hc
  rw [ht,show h.batch.cycleType.card = u.card by omega]
end MatchingDiameter
