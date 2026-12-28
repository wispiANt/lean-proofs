module

public import Joined.PointwiseRankTail
public import Joined.RankPairEncoding
public import Joined.Tree.ActualPoolFailure

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The rejection probability at the actual bad-pool rank is the
rank density appearing in the proved §22.4 bounds. -/
theorem bad_pool_rank_rejection {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (D : Family a.n) (L : ℕ)
    (hL : L ≤ b.K) :
    density (productSlice b.m b.N (b.K-L) (b.g+L))
      (· ∉ acceptedProductSlice (rankPairInside b hm) (rankPairOutside b hm) D
        (b.K-L) (b.g+L)) = b.reject D L := by
  let S := productSlice b.m b.N (b.K-L) (b.g+L)
  let P (X : RowPair b.m b.N) := rankPairRow b hm X ∈ D
  have hr : (b.K-L)+(b.g+L) = a.d := by dsimp [Split.g]; omega
  have hoff : (((b.K-L : ℕ) : ℤ) - b.K) = -(L : ℤ) := by
    rw [Int.ofNat_sub hL]
    ring
  have hp := rankPairRow_density b hm (b.K-L) (b.g+L) hr Dᶜ
  rw [hoff] at hp
  have hEq : S.filter (· ∉ acceptedProductSlice (rankPairInside b hm) (rankPairOutside b hm) D
      (b.K-L) (b.g+L)) = S.filter (fun X => ¬P X) := by
    ext X
    simp only [mem_filter,acceptedProductSlice]
    change X ∈ S ∧ ¬(X ∈ S ∧ P X) ↔ X ∈ S ∧ ¬P X
    tauto
  unfold density
  rw [hEq]
  simp only [mem_compl] at hp
  unfold Split.p at hp
  rw [← sdiff_eq_inter_compl] at hp
  exact hp


theorem tree_rank_tail_input (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ Stmt_22_4 c₁ δ₀ := by
  exact rank_polynomial_tail c₁ hc₁

/-- The passing probability of the actual uniformly ordered pool at
a feasible rank is the accepted rank density of the shared split. -/
theorem uniform_order_rank_acceptance {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (D : Family a.n) (z : ℤ)
    (hi₀ : 0 ≤ (b.K : ℤ)+z) (hi : (b.K : ℤ)+z ≤ b.m)
    (ho₀ : 0 ≤ (b.g : ℤ)-z) (ho : (b.g : ℤ)-z ≤ b.N) :
    (𝔼 π : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
      if chainPool (π.1.toEmbedding.trans (rankPairInside b hm))
          (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g z ∈ D
        then (1 : ℝ) else 0) = b.p D z := by
  let k := ((b.K : ℤ)+z).toNat
  let l := ((b.g : ℤ)-z).toNat
  have hk : (k : ℤ) = (b.K : ℤ)+z := Int.toNat_of_nonneg hi₀
  have hl : (l : ℤ) = (b.g : ℤ)-z := Int.toNat_of_nonneg ho₀
  have hg : b.K+b.g = a.d := by dsimp [Split.g]; omega
  have hg' : (b.K : ℤ)+b.g = a.d := by exact_mod_cast hg
  have hkl : k+l = a.d := by omega
  have hh := uniform_group_chain_pool (K := b.K) (g := b.g) (z := z)
    hi ho (rankPairInside b hm) (rankPairOutside b hm)
    (fun X => if X ∈ D then (1 : ℝ) else 0)
  rw [hh,expect_indicator_eq]
  have H := rankPairRow_density b hm k l hkl D
  have hz : (k : ℤ)-b.K = z := by omega
  rw [hz] at H
  exact H

/-- Use the positive tail at a prescribed threshold, so the tree and
rank induction can use the same short width. -/
theorem growing_rank_positive_input_of_tail (c₁ δ₀ : ℝ) (hδ : 0 ≤ δ₀)
    (hTail : Stmt_22_4 c₁ δ₀) :
    ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
          let b i := Split.pure (s.params i) (K i)
          let w := ShortWidth s δ₀ K
          ∀ᶠ i in atTop, 1 ≤ w i ∧
            (∀ L : ℕ, 0 < L → (b i).upper (s.family i) L ≤
              C*(b i).W 0*w i*(w i/L)^p) ∧
            (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 1/(b i).H →
              (b i).p (s.family i) j ≤ C*(w i/j)^p) := by
  intro p hp
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  obtain ⟨C,hC,h⟩ := hTail.2 p hp'
  refine ⟨C,hC,?_⟩
  intro s K hset b w
  filter_upwards [h s K hset] with i ⟨hU,hpos⟩
  have hw : 1 ≤ w i := shortWidth_pos s hδ K i
  have hs : 0 < w i := by linarith
  refine ⟨hw,?_,?_⟩
  · intro L hL
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hratio : 0 < (L : ℝ)/w i := div_pos hL' hs
    have he : (1+(L : ℝ)/w i)^(-(p : ℝ)) ≤ (w i/L)^p := calc
      _ ≤ ((L : ℝ)/w i)^(-(p : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hratio (by linarith) (by linarith)
      _ = _ := by rw [Real.rpow_neg hratio.le, ← Real.inv_rpow hratio.le, inv_div, Real.rpow_natCast]
    refine (hU L).trans (mul_le_mul_of_nonneg_left he ?_)
    unfold Split.W
    positivity
  · intro j hj hbound
    simpa only [Real.rpow_natCast] using hpos j hj hbound

/-- The positive tail inputs in the growing clip come from §22.4. -/
theorem growing_rank_positive_input (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
          let b i := Split.pure (s.params i) (K i)
          let w := ShortWidth s δ₀ K
          ∀ᶠ i in atTop, 1 ≤ w i ∧
            (∀ L : ℕ, 0 < L → (b i).upper (s.family i) L ≤
              C*(b i).W 0*w i*(w i/L)^p) ∧
            (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 1/(b i).H →
              (b i).p (s.family i) j ≤ C*(w i/j)^p) := by
  obtain ⟨δ₀,hδ,hTail⟩ := rank_polynomial_tail c₁ hc₁
  exact ⟨δ₀,hδ,growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le hTail⟩

end WindowTree
