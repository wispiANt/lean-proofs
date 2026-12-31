module

public import AlonThree.Bipartite
public import AlonThree.Erasure

@[expose] public section

/-! The final quantifier order and the obstruction to a two-coloring. -/

namespace AlonThree

/-- The remaining construction goal. One pair of rates must work at every
sufficiently large order. Padding vertices may be erased in every trial. -/
def Construction (c : ℝ) : Prop :=
  ∃ p a : ℝ, 0 < p ∧ p < 1 ∧ 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), G.Colorable 3 ∧ c * n < (G.indepNum : ℝ) ∧
      Nonempty (ErasureBound G p a)

/-- A bound on transversal size exceeding two forces the third color. -/
theorem exact_three {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (hg : G.Colorable 3)
    {b : ℝ} (hb : 2 < b)
    (hit : ∀ P : Finset (Fin n),
      (∀ I : Finset (Fin n), G.IsNIndepSet G.indepNum I → (P ∩ I).Nonempty) →
      b ≤ (P.card : ℝ)) : G.chromaticNumber = 3 := by
  have hn : ¬ G.Colorable 2 := by
    intro h
    obtain ⟨P, hP, hall⟩ := bipartite_hits G h
    have hl := hit P fun I hi => hall I hi.isIndepSet hi.card_eq
    have hu : (P.card : ℝ) ≤ 2 := by exact_mod_cast hP
    exact hb.not_ge (hl.trans hu)
  apply Eq.trans ((SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := G) (n := 2)).mpr ⟨hg, hn⟩)
  norm_num

theorem of_construction (c : ℝ) (h : Construction c) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G.chromaticNumber = 3 ∧
        c * n < (G.indepNum : ℝ) ∧
        ∀ P : Finset (Fin n),
          (∀ I : Finset (Fin n), G.IsNIndepSet G.indepNum I → (P ∩ I).Nonempty) →
          β * n ≤ (P.card : ℝ) := by
  obtain ⟨p, a, hp, hp', ha, N, hN⟩ := h
  let β := a / (-Real.log p)
  have hβ : 0 < β := div_pos ha (neg_pos.mpr (Real.log_neg hp hp'))
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / β)
  refine ⟨β, hβ, max N (m + 1), fun n hn => ?_⟩
  obtain ⟨hnN, hnm⟩ := max_le_iff.mp hn
  have : NeZero n := ⟨by omega⟩
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hb : 2 < β * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hβ).mp (hm.trans_le hmn)
  obtain ⟨G, hg, hi, ⟨e⟩⟩ := hN n hnN
  have hit := e.hit hp hp'
  rw [Fintype.card_fin] at hit
  exact ⟨G, exact_three G hg hb hit, hi, hit⟩

end AlonThree
