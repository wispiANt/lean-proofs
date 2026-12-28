module

public import Joined.SwapNorm
public import Joined.Window.Defs

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Ordered distinct pairs represent every transposition twice. Their
uniform average therefore gives the uniform transposition average. -/
abbrev DistinctLabelPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

abbrev SlicePoint (n k : ℕ) := {X : Row n // X ∈ slice n k}

def relabelSlice {n k : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (SlicePoint n k) where
  toFun X := ⟨X.val.map e.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, (card_map e.toEmbedding).trans (mem_powersetCard.mp X.property).2⟩⟩
  invFun X := ⟨X.val.map e.symm.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, (card_map e.symm.toEmbedding).trans (mem_powersetCard.mp X.property).2⟩⟩
  left_inv X := by
    apply Subtype.ext
    ext x
    simp [mem_map_equiv]
  right_inv X := by
    apply Subtype.ext
    ext x
    simp [mem_map_equiv]

def relabelPair {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (DistinctLabelPair n) where
  toFun p := ⟨(e p.val.1, e p.val.2), fun h => p.property (e.injective h)⟩
  invFun p := ⟨(e.symm p.val.1, e.symm p.val.2), fun h => p.property (e.symm.injective h)⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

def sliceTranspositions {n k : ℕ} (p : DistinctLabelPair n) : Equiv.Perm (SlicePoint n k) :=
  relabelSlice (Equiv.swap p.val.1 p.val.2)

private theorem slice_transpositions_involutive {n k : ℕ} (p : DistinctLabelPair n) :
    Function.Involutive (@sliceTranspositions n k p) := by
  intro X
  apply Subtype.ext
  ext x
  simp [sliceTranspositions, relabelSlice, mem_map_equiv]

private theorem slice_transpositions_conjugate {n k : ℕ} (p q : DistinctLabelPair n)
    (X : SlicePoint n k) :
    sliceTranspositions (relabelPair (Equiv.swap p.val.1 p.val.2) q) (sliceTranspositions p X) =
      sliceTranspositions p (sliceTranspositions q X) := by
  let e := Equiv.swap p.val.1 p.val.2
  let f := Equiv.swap q.val.1 q.val.2
  let s := Equiv.swap (e q.val.1) (e q.val.2)
  have hs : e.trans s = f.trans e := by
    apply Equiv.ext
    intro x
    have he := congrArg (fun u : Equiv.Perm (Fin n) => u (e x))
      (Equiv.symm_trans_swap_trans q.val.1 q.val.2 e)
    simpa only [s, f, Equiv.trans_apply, Equiv.symm_apply_apply] using he.symm
  apply Subtype.ext
  change (X.val.map e.toEmbedding).map s.toEmbedding = (X.val.map f.toEmbedding).map e.toEmbedding
  rw [map_map, map_map]
  exact congrArg (fun f : Equiv.Perm (Fin n) => X.val.map f.toEmbedding) hs

/-- Section 24.4(1) for the uniform transpositions of a slice of Fin n.
Both the vertex and the transposition normalizations cancel. -/
theorem slice_exchange_gamma_norm_bound {n k : ℕ} (g : SlicePoint n k → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ X, |g X| ≤ B) :
    Real.sqrt (∑ X, exchangeGamma sliceTranspositions g X ^ 2) ≤
      6 * B * Real.sqrt (∑ X, exchangeLaplacian sliceTranspositions g X ^ 2) :=
  exchange_gamma_norm_bound sliceTranspositions
    (fun p => relabelPair (Equiv.swap p.val.1 p.val.2))
    slice_transpositions_involutive slice_transpositions_conjugate g B hB hg

end WindowRanks
