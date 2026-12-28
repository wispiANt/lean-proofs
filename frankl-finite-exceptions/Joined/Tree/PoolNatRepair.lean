module

public import Joined.PartitionCore
public import Joined.PartitionParameters
public import Joined.Tree.PoolHighLink

@[expose] public section

open Finset LastStretch WindowCompare
open scoped BigOperators

namespace WindowTree

structure NatPoolPartition (V : Finset ℕ) (b k : ℕ) where
  row : Fin b → Finset ℕ
  subset : ∀ i, row i ⊆ V
  card : ∀ i, (row i).card = k
  disjoint : ∀ i j, i ≠ j → Disjoint (row i) (row j)
  union_rows : univ.biUnion row = V

def natPoolRepairable (V W : Finset ℕ) (b k l budget : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) : Prop :=
  ∃ X : NatPoolPartition V b k, ∃ Y : NatPoolPartition W b l,
    ∃ P Q : Fin b → Finset ℕ,
      (∀ i, P i ⊆ V ∧ (P i).card = k ∧ Q i ⊆ W ∧ (Q i).card = l ∧ F (P i) (Q i) = 0) ∧
      (∑ i, ((X.row i \ P i).card + (Y.row i \ Q i).card)) ≤ budget

theorem natPoolRepairable_of_solved {V W : Finset ℕ} {b k l budget : ℕ}
    {F : Finset ℕ → Finset ℕ → ℝ} (h : PartitionSolved V W b k l F) :
    natPoolRepairable V W b k l budget F := by
  obtain ⟨P,Q,hP,hd,hU,hV⟩ := h
  exact ⟨⟨P, fun i => (hP i).1, fun i => (hP i).2.1, fun i j h => (hd i j h).1, hU⟩,
    ⟨Q, fun i => (hP i).2.2.1, fun i => (hP i).2.2.2.1, fun i j h => (hd i j h).2, hV⟩,
    P,Q,hP,by simp⟩

private def NatPoolPartition.cons {V X : Finset ℕ} {b k : ℕ}
    (hX : X ⊆ V) (hcard : X.card = k) (P : NatPoolPartition (V \ X) b k) :
    NatPoolPartition V (b+1) k := by
  have hd (i : Fin b) : Disjoint X (P.row i) :=
    disjoint_of_subset_right (P.subset i) disjoint_sdiff_self_right
  refine ⟨Fin.cons X P.row, Fin.cases hX (fun i => (P.subset i).trans sdiff_subset),
    Fin.cases hcard P.card, ?_, ?_⟩
  · intro i j hij
    revert hij
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
    · refine Fin.cases ?_ (fun q => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        exact hd q
    · refine Fin.cases ?_ (fun q => ?_) j
      · intro _
        exact (hd i).symm
      · intro h
        exact P.disjoint i q (fun h' => h (congrArg Fin.succ h'))
  · have ht : univ.biUnion (Fin.cons X P.row) = X ∪ univ.biUnion P.row := by
      ext t
      simp only [mem_biUnion, mem_union, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
      · rintro (h | ⟨j,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨j.succ,h⟩
    rw [ht, P.union_rows, union_sdiff_of_subset hX]

theorem natPoolRepairable_cons {V W X Y P Q : Finset ℕ} {b k l budget d : ℕ}
    {F : Finset ℕ → Finset ℕ → ℝ}
    (hX : X ⊆ V) (hY : Y ⊆ W) (hXc : X.card = k) (hYc : Y.card = l)
    (hP : P ⊆ V) (hQ : Q ⊆ W) (hPc : P.card = k) (hQc : Q.card = l)
    (hacc : F P Q = 0) (hd : (X \ P).card + (Y \ Q).card ≤ d)
    (hrest : natPoolRepairable (V \ X) (W \ Y) b k l budget F) :
    natPoolRepairable V W (b+1) k l (d+budget) F := by
  obtain ⟨U, Z, T, R, hT, hcost⟩ := hrest
  refine ⟨U.cons hX hXc, Z.cons hY hYc, Fin.cons P T, Fin.cons Q R, ?_, ?_⟩
  · refine Fin.cases ⟨hP,hPc,hQ,hQc,hacc⟩ (fun i => ?_)
    obtain ⟨hi, hc, hj, hd, hf⟩ := hT i
    exact ⟨hi.trans sdiff_subset, hc, hj.trans sdiff_subset, hd, hf⟩
  · rw [Fin.sum_univ_succ]
    exact Nat.add_le_add hd hcost

end WindowTree
