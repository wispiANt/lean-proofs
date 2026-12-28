module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- Expand the first coordinate of a sum over ordered samples without
replacement. The remaining choices avoid the range of the remaining tuple. -/
theorem sum_embedding_fin_succ {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (F : (Fin (n+1) → α) → ℝ) :
    (∑ e : Fin (n+1) ↪ α, F e) =
      ∑ e : Fin n ↪ α, ∑ i ∈ Finset.univ \ Finset.univ.image e, F (Fin.cons i e) := by
  classical
  let E := Equiv.embeddingFinSucc n α
  let G (z : Σ e : Fin n ↪ α, {i // i ∉ Set.range e}) : ℝ := F (Fin.cons z.2.1 z.1)
  have he : (∑ e : Fin (n+1) ↪ α, F e) = ∑ z, G z := by
    apply Fintype.sum_equiv E _ _
    intro e
    have h := Equiv.coe_embeddingFinSucc_symm (E e)
    change (E.symm (E e) : Fin (n+1) → α) = _ at h
    rw [E.symm_apply_apply] at h
    exact congrArg F h
  rw [he, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ i : { i // i ∉ Set.range e }, F (Fin.cons (i : α) e)) = _
  symm
  apply Finset.sum_subtype
  intro i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Set.mem_range]

end WindowMerge
