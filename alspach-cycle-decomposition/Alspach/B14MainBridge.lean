module

public import Alspach.IndHyp
public import Alspach.B14Even

@[expose] public section

/-!
# B14 in the main-tree form: the conversion

b14 (`B14N<n>.exists_decomp`) gives, for an `n`-ancestor list `M`, cycles `cs` with
`(cs.map length).Perm M` decomposing
* `K_n` (`IsCycleDecomp (completeGraph (Fin n))`) at odd `n`;
* `evenEdges n` (`K_n` minus the fixed matching `{2i, 2i+1}`) at even `n`.

The main tree (`IndHyp.lean`) uses `MDecomp (Fin n) M`: a 1-factor `F` (empty at odd order) and
cycles decomposing `completeEdges \ F` with lengths exactly `M`. Here:
* `pairs n`: the matching `{2i, 2i+1}`; `evenEdges_eq`: `evenEdges n = completeEdges \ pairs n`;
* `isOneFactor_pairs`: `pairs n` is a 1-factor when `n` is even;
* `mdecomp_of_odd`, `mdecomp_of_even`: b14's two output forms give `MDecomp (Fin n) M`.
-/

namespace Alspach.B14Main

open Alspach Alspach.B14

/-- The fixed matching `{2i, 2i+1}` of `K_n` (the edges b14's `evenEdges` removes). -/
def pairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (completeEdges (Fin n)).filter (fun e => differentPair n e = false)

theorem mk_mem_pairs {n : ℕ} (a b : Fin n) :
    s(a, b) ∈ pairs n ↔ a ≠ b ∧ a.val / 2 = b.val / 2 := by
  rw [pairs, Finset.mem_filter, mem_completeEdges, Sym2.mk_isDiag_iff]
  change a ≠ b ∧ decide (a.val / 2 ≠ b.val / 2) = false ↔ _
  rw [decide_eq_false_iff_not, not_not]

theorem evenEdges_eq (n : ℕ) : evenEdges n = completeEdges (Fin n) \ pairs n := by
  ext e
  simp only [evenEdges, pairs, Finset.mem_sdiff, Finset.mem_filter]
  by_cases h : differentPair n e = true
  · simp [h]
  · simp [h]

/-- At even order the matching `{2i, 2i+1}` is a 1-factor. -/
theorem isOneFactor_pairs {n : ℕ} (hn : n % 2 = 0) : IsOneFactor (pairs n) := by
  refine ⟨fun e he => mem_completeEdges.1 (Finset.mem_filter.1 he).1, fun v => ?_⟩
  have hv := v.isLt
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w.val = if v.val % 2 = 0 then v.val + 1 else v.val - 1 :=
    ⟨⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by split_ifs <;> omega⟩, rfl⟩
  have key : ∀ u : Fin n, (v ≠ u ∧ v.val / 2 = u.val / 2) → u = w := by
    rintro u ⟨hne, hd⟩
    have hne' : v.val ≠ u.val := fun h => hne (Fin.ext h)
    apply Fin.ext
    rw [hw]
    split_ifs <;> omega
  have hvw : v ≠ w ∧ v.val / 2 = w.val / 2 := by
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrArg Fin.val h
      rw [hw] at h'
      split_ifs at h' <;> omega
    · rw [hw]
      split_ifs <;> omega
  refine ⟨s(v, w), ⟨(mk_mem_pairs v w).2 hvw, Sym2.mem_mk_left _ _⟩, ?_⟩
  rintro e ⟨he, hve⟩
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
  rw [key u ((mk_mem_pairs v u).1 he)]

/-- Odd order: b14's `IsCycleDecomp` output is an `(M)`-decomposition. -/
theorem mdecomp_of_odd {n : ℕ} (hn : n % 2 = 1) {M : List ℕ}
    (h : ∃ cs : List (List (Fin n)),
      IsCycleDecomp (SimpleGraph.completeGraph (Fin n)) cs ∧ (cs.map List.length).Perm M) :
    MDecomp (Fin n) M := by
  obtain ⟨cs, hc, hp⟩ := h
  have ho : Odd (Fintype.card (Fin n)) := by
    rw [Fintype.card_fin]; exact Nat.odd_iff.2 hn
  exact (MDecomp.of_odd ho ((isCycleDecomp_complete_iff cs).1 hc) rfl).of_perm hp

/-- Even order: b14's `evenEdges` output is an `(M)`-decomposition with 1-factor `pairs n`. -/
theorem mdecomp_of_even {n : ℕ} (hn : n % 2 = 0) {M : List ℕ}
    (h : ∃ cs : List (List (Fin n)), IsDecomp (evenEdges n) cs ∧ (cs.map List.length).Perm M) :
    MDecomp (Fin n) M := by
  obtain ⟨cs, hc, hp⟩ := h
  rw [evenEdges_eq] at hc
  have he : Even (Fintype.card (Fin n)) := by
    rw [Fintype.card_fin]; exact Nat.even_iff.2 hn
  exact (MDecomp.of_even he (isOneFactor_pairs hn) hc rfl).of_perm hp

/-- Order 0: the only `0`-ancestor list is empty, and `K_0` has the empty decomposition. -/
theorem mdecomp_zero {M : List ℕ} (hA : IsAncestor 0 M) : MDecomp (Fin 0) M := by
  have hM : M = [] := by
    cases M with
    | nil => rfl
    | cons m _ =>
      have := hA.1.1 m (by simp)
      omega
  subst hM
  have hE : completeEdges (Fin 0) \ ∅ = ∅ := by
    ext e
    induction e using Sym2.ind with
    | h a b => exact a.elim0
  have he : Even (Fintype.card (Fin 0)) := by simp
  exact MDecomp.of_even (F := ∅) he ⟨fun e he => by simp at he, fun v => v.elim0⟩
    (by rw [hE]; exact isDecomp_nil) rfl

end Alspach.B14Main
