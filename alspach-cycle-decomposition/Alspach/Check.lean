module

public import Alspach.Bridge

@[expose] public section

/-!
# A kernel certificate checker for decompositions

`check n E cs : Bool` tests that every entry of `cs` is a cycle and that the edge multiset of `cs`
equals `E`, comparing edges as natural-number keys (`Nat.pair` of the sorted endpoints), so
`decide +kernel` compares numbers, not `Sym2` quotients.
`isDecomp_of_check` proves the checker's soundness.
-/

namespace Alspach

/-- A natural-number key of an edge of `K_n`: `Nat.pair` of its smaller and larger endpoint. -/
def ekey (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => Nat.pair (min a.val b.val) (max a.val b.val), fun a b => by
    dsimp only
    rw [Nat.min_comm, Nat.max_comm]⟩

theorem ekey_injective (n : ℕ) : Function.Injective (ekey n) := by
  intro e f h
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h c d =>
      simp only [ekey, Sym2.lift_mk, Nat.pair_eq_pair] at h
      obtain ⟨hm, hM⟩ := h
      apply Sym2.eq_iff.2
      rw [Nat.min_def, Nat.min_def] at hm
      rw [Nat.max_def, Nat.max_def] at hM
      split_ifs at hm hM <;>
        first
        | exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        | exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- The certificate check: all entries are cycles, and their edges (with multiplicity) are
exactly `E`. -/
def check (n : ℕ) (E : Finset (Sym2 (Fin n))) (cs : List (List (Fin n))) : Bool :=
  cs.all (fun c => decide (IsCycleList c)) &&
    decide ((((edgesOf cs).map (ekey n) : List ℕ) : Multiset ℕ) = E.val.map (ekey n))

/-- Soundness: `check n E cs = true` gives a decomposition of `E` with lengths `cs.map length`. -/
theorem isDecomp_of_check {n : ℕ} {E : Finset (Sym2 (Fin n))} {cs : List (List (Fin n))}
    (h : check n E cs = true) : IsDecomp E cs := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, hm⟩ := h
  have hm' : ((edgesOf cs : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) = E.val := by
    apply Multiset.map_injective (ekey_injective n)
    rw [Multiset.map_coe]
    exact hm
  refine ⟨⟨hc, ?_, ?_⟩, ?_⟩
  · have hnd := E.nodup
    rw [← hm'] at hnd
    exact Multiset.coe_nodup.1 hnd
  · intro e he
    have he' : e ∈ ((edgesOf cs : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      Multiset.mem_coe.2 he
    rw [hm'] at he'
    exact Finset.mem_def.2 he'
  · intro e he
    have he' : e ∈ E.val := Finset.mem_def.1 he
    rw [← hm'] at he'
    exact Multiset.mem_coe.1 he'

end Alspach
