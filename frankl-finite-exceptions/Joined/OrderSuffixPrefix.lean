module

public import Mathlib.Data.Fin.Rev
public import Joined.GroupOrderStationarity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Reversing the whole order and moving its fixed terminal block
to the front reads every suffix of the original initial block as a
prefix. The map on uniform orders is a permutation. -/
theorem order_suffix_to_prefix {m n : ℕ} (e : Fin m ↪ Fin n) (k : ℕ) (hk : k ≤ m) :
    ∃ T : Equiv.Perm (Equiv.Perm (Fin m)), ∀ (o : Equiv.Perm (Fin m)) (v : ℕ), v ≤ k →
      orderedSegment e o (k-v) v = orderedSegment e (T o) 0 v := by
  have hRev (o : Equiv.Perm (Fin m)) (s v : ℕ) (h : s+v ≤ m) :
      orderedSegment e o s v =
        orderedSegment e ((Fin.revPerm).trans o) (m-(s+v)) v := by
    unfold orderedSegment
    simp only [Equiv.trans_toEmbedding]
    rw [Function.Embedding.trans_assoc,← map_map (Fin.revPerm.toEmbedding) (o.toEmbedding.trans e)]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map_equiv,Fin.revPerm_symm,Fin.revPerm_apply,Fin.val_rev]
    have hx := x.isLt
    omega
  obtain ⟨T,hT⟩ := order_shift_segment e (m-k) (by omega)
  let E : Equiv.Perm (Equiv.Perm (Fin m)) :=
    { toFun := fun o => (Fin.revPerm).trans o
      invFun := fun o => (Fin.revPerm).trans o
      left_inv := by intro o; ext x; simp
      right_inv := by intro o; ext x; simp }
  refine ⟨E.trans T,?_⟩
  intro o v hv
  change orderedSegment e o (k-v) v = orderedSegment e (T (E o)) 0 v
  rw [hRev o _ _ (by omega),show m-(k-v+v) = m-k by omega]
  exact hT (E o) v (by omega)

end WindowRanks
