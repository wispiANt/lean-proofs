module
public import Loom.Defs
public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}

private theorem branch (H : Set (Finset V)) (size : ∀ e ∈ H, e.card = r)
    (large : ∀ s : Finset V, s.card < r → ∃ e ∈ H, Disjoint e s)
    (k : ℕ) (s : Finset V) (hs : s.card + k = r) :
    ∃ P : Finset V, P.card ≤ r^k*r ∧
      ∀ f : Finset V, f.card = r → s ⊆ f → (∀ e ∈ H, (e ∩ f).Nonempty) → f ⊆ P := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.add_zero] at hs
    refine ⟨s, by simp [hs], fun f hf sub _ => ?_⟩
    exact (eq_of_subset_of_card_le sub (by omega)).symm.subset
  | succ k ih =>
    obtain ⟨e, he, hd⟩ := large s (by omega)
    have step (x : V) (hx : x ∈ e) := ih (insert x s) (by
      rw [card_insert_of_notMem (disjoint_left.mp hd hx)]
      omega)
    choose! P hP hsub using step
    refine ⟨e.biUnion P, ?_, ?_⟩
    · calc
        _ ≤ ∑ x ∈ e, (P x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ e, r^k*r := sum_le_sum hP
        _ = _ := by rw [sum_const, smul_eq_mul, size e he, pow_succ]; ring
    · intro f hf sub meet
      obtain ⟨x,hx⟩ := meet e he
      obtain ⟨xe,xf⟩ := mem_inter.mp hx
      exact (hsub x xe f hf (insert_subset xf sub) meet).trans (subset_biUnion_of_mem P xe)

theorem reduction (_hr : 1 ≤ r) (hm : 2 ≤ m) (H : Fin m → Set (Finset V))
    (size : ∀ i, ∀ e ∈ H i, e.card = r)
    (cross : ∀ i j, i ≠ j → ∀ e ∈ H i, ∀ f ∈ H j, (e ∩ f).Nonempty)
    (large : ∀ i (s : Finset V), s.card < r → ∃ e ∈ H i, Disjoint e s) :
    ∃ P : Finset V, P.card ≤ 2*r^(r+1) ∧ ∀ i, ∀ e ∈ H i, e ⊆ P := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have aux (i : Fin m) := branch (H i) (size i) (large i) r ∅ (by simp)
  obtain ⟨P,hP,p⟩ := aux a
  obtain ⟨Q,hQ,q⟩ := aux b
  refine ⟨P ∪ Q, ?_, ?_⟩
  · rw [pow_succ]
    have := card_union_le P Q
    omega
  · intro i f hf
    by_cases h : a = i
    · subst i
      exact (q f (size a f hf) (empty_subset _) (fun e he => cross b a ab.symm e he f hf)).trans
        subset_union_right
    · exact (p f (size i f hf) (empty_subset _) (fun e he => cross a i h e he f hf)).trans
        subset_union_left
end Loom
