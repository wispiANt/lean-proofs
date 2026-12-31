module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The finite erasure argument. No independence between vertex erasures is required.
A trial can erase whole slots, and can always erase the padding vertices. -/

namespace AlonThree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A weighted finite family of erasure patterns. Equal patterns can be combined.
The proof only needs the two mass bounds, so normalization is unnecessary. -/
structure ErasureBound (G : SimpleGraph V) (p a : ℝ) where
  weight : Finset V → ℝ
  nonneg : ∀ E, 0 ≤ weight E
  failure : Finset (Finset V)
  survive : ∀ E, E ∉ failure → ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ Disjoint E I
  cover : ∀ P : Finset V, p ^ P.card ≤ ∑ E ∈ Finset.univ.filter (P ⊆ ·), weight E
  small : (∑ E ∈ failure, weight E) ≤ Real.exp (-a * Fintype.card V)

/-- The transversal bound, with a measured failure exponent per vertex. -/
theorem ErasureBound.hit {G : SimpleGraph V} {p a : ℝ}
    (e : ErasureBound G p a) (hp : 0 < p) (hp' : p < 1)
    (P : Finset V) (hP : ∀ I : Finset V, G.IsNIndepSet G.indepNum I → (P ∩ I).Nonempty) :
    a / (-Real.log p) * Fintype.card V ≤ (P.card : ℝ) := by
  have hs : Finset.univ.filter (P ⊆ ·) ⊆ e.failure := by
    intro E hE
    by_contra h
    obtain ⟨I, hi, hd⟩ := e.survive E h
    obtain ⟨v, hv⟩ := hP I hi
    obtain ⟨hvP, hvI⟩ := Finset.mem_inter.mp hv
    exact Finset.disjoint_left.mp hd ((Finset.mem_filter.mp hE).2 hvP) hvI
  have hb := (e.cover P).trans <| (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun E _ _ => e.nonneg E)).trans e.small
  have hl := Real.log_le_log (pow_pos hp _) hb
  rw [Real.log_pow, Real.log_exp] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (neg_pos.mpr (Real.log_neg hp hp'))]
  linarith

end AlonThree
