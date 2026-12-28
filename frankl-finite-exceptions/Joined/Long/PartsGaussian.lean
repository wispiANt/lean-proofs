module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.SmoothPartsTransfer

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowLong

/-- Mean over a finite population. -/
noncomputable def popMean {α : Type*} (M : Finset α) (c : α → ℝ) : ℝ := (∑ x ∈ M, c x) / M.card

/-- Centered square sum over a finite population. -/
noncomputable def popSquare {α : Type*} (M : Finset α) (c : α → ℝ) : ℝ :=
  ∑ x ∈ M, (c x - popMean M c)^2

/-- The factor of the variance of a sample of size `k` from a population of size `n`. -/
noncomputable def sampleFactor (n k : ℕ) : ℝ := (k : ℝ) * ((n : ℝ) - k) / ((n : ℝ) * ((n : ℝ) - 1))

theorem expectation_two {α : Fin 2 → Type*} [∀ i, DecidableEq (α i)] (s : (i : Fin 2) → Finset (α i))
    (F : α 0 → α 1 → ℝ) : expectation (Fintype.piFinset s) (fun X => F (X 0) (X 1)) =
      𝔼 x ∈ s 0, 𝔼 y ∈ s 1, F x y := by
  rw [← expect_product (s 0) (s 1) (fun p => F p.1 p.2)]
  unfold expectation
  rw [← expect_eq_sum_div_card]
  refine expect_equiv (piFinTwoEquiv α) (fun X => ?_) fun X _ => rfl
  rw [Fintype.mem_piFinset, mem_product, Fin.forall_fin_two]
  rfl

theorem sample_transport {α : Type*} [DecidableEq α] (M : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    𝔼 Y ∈ M.powersetCard k, F Y = 𝔼 X ∈ slice M.card k,
      F (X.map (M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))) := by
  set e := M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _) with he
  have hM : (univ : Finset (Fin M.card)).map e = M := by
    ext x
    simp only [mem_map, mem_univ, true_and, he, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (M.equivFin.symm y).2, fun hx => ⟨M.equivFin ⟨x, hx⟩, by simp⟩⟩
  have h : (slice M.card k).map (mapEmbedding e).toEmbedding = M.powersetCard k := by
    unfold slice; rw [← powersetCard_map, hM]
  rw [← h, expect_eq_sum_div_card, sum_map, card_map, ← expect_eq_sum_div_card]
  rfl

theorem sum_transport {α : Type*} (M : Finset α) (c : α → ℝ) :
    ∑ i : Fin M.card, c (M.equivFin.symm i) = ∑ x ∈ M, c x := by
  rw [← sum_coe_sort M c]
  exact Equiv.sum_comp M.equivFin.symm fun x : M => c x

theorem slice_variance_score {n k : ℕ} (hk : k ≤ n) {b : Fin n → ℝ} (hb : Centered b) :
    sliceVariance k (score b) = sampleFactor n k * (∑ i, b i ^ 2) := by
  have hE (f : Row n → ℝ) : expectation (slice n k) f = LastTools.smean (univ : Row n) k f := by
    rw [LastTools.smean_eq]; simp [expectation, slice, card_powersetCard]
  have hm := LastTools.smean_linear (M := (univ : Row n)) (k := k) (by simpa using hk) b
  have hmean : expectation (slice n k) (score b) = 0 := by
    rw [hE]
    change LastTools.smean (univ : Row n) k (fun X => ∑ x ∈ X, b x) = 0
    rw [hm, show ∑ i, b i = 0 from hb, mul_zero]
  unfold sliceVariance
  rw [hmean]
  simp only [sub_zero, hE]
  refine (LastTools.smean_sq' (by simpa using hk) hb).trans ?_
  simp [LastTools.vfac, sampleFactor]

theorem pop_centered {α : Type*} (M : Finset α) (c : α → ℝ) :
    ∑ x ∈ M, (c x - popMean M c) = 0 := by
  rcases M.eq_empty_or_nonempty with rfl | h
  · simp
  have : (M.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, popMean]
  field_simp; ring

/-- The error of one part. -/
noncomputable def partError {α : Type*} (M : Finset α) (k : ℕ) (c : α → ℝ) : ℝ :=
  ((min k (M.card - k) : ℕ) : ℝ) / M.card * (∑ x ∈ M, |c x - popMean M c|^3) +
    sampleFactor M.card k * popSquare M c / M.card

theorem two_parts_gaussian : ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (M' : Finset β) (k k' : ℕ), k ≤ M.card → k' ≤ M'.card →
    ∀ (c : α → ℝ) (c' : β → ℝ) (f : ℝ → ℝ), SmoothTest f → LipschitzWith 1 f →
    ∀ ρ ν τ : ℝ, 0 ≤ τ →
      |𝔼 Y ∈ M.powersetCard k, 𝔼 Y' ∈ M'.powersetCard k', f (ρ + (∑ x ∈ Y, c x + ∑ x ∈ Y', c' x)) -
        gaussianMean τ (fun x => f (ν + x))| ≤
      C * (partError M k c + partError M' k' c') +
        |ρ + k * popMean M c + k' * popMean M' c' - ν| +
        |sampleFactor M.card k * popSquare M c + sampleFactor M'.card k' * popSquare M' c' - τ^2| / 2 := by
  obtain ⟨C, hC, h⟩ := Window.Pairs.conditional_smooth_parts_transfer
  refine ⟨C, hC, ?_⟩
  intro α β _ _ M M' k k' hk hk' c c' f hf hL ρ ν τ hτ
  let n : Fin 2 → ℕ := ![M.card, M'.card]
  let l : Fin 2 → ℕ := ![k, k']
  let b₁ (i : Fin M.card) : ℝ := c (M.equivFin.symm i) - popMean M c
  let b₂ (i : Fin M'.card) : ℝ := c' (M'.equivFin.symm i) - popMean M' c'
  let b : (i : Fin 2) → Fin (n i) → ℝ :=
    Fin.cons (α := fun i : Fin 2 => Fin (n i) → ℝ) b₁
      (Fin.cons (α := fun i : Fin 1 => Fin (n i.succ) → ℝ) b₂ finZeroElim)
  have hb₁ : Centered b₁ := (sum_transport M fun x => c x - popMean M c).trans (pop_centered M c)
  have hb₂ : Centered b₂ := (sum_transport M' fun x => c' x - popMean M' c').trans (pop_centered M' c')
  have key := h 2 n l (Fin.forall_fin_two.mpr ⟨hk, hk'⟩) b (Fin.forall_fin_two.mpr ⟨hb₁, hb₂⟩) f hf hL
    (ρ + k * popMean M c + k' * popMean M' c') ν τ hτ
  simp only [Fin.sum_univ_two] at key
  rw [expectation_two (fun i => slice (n i) (l i)) fun X Y =>
    f (ρ + k * popMean M c + k' * popMean M' c' + (score (b 0) X + score (b 1) Y))] at key
  change |𝔼 X ∈ slice M.card k, 𝔼 Y ∈ slice M'.card k',
      f (ρ + k * popMean M c + k' * popMean M' c' + (score b₁ X + score b₂ Y)) - _| ≤
    C * (((min k (M.card - k) : ℕ) : ℝ) / M.card * (∑ j, |b₁ j|^3) +
        sliceVariance k (score b₁) / M.card +
      (((min k' (M'.card - k') : ℕ) : ℝ) / M'.card * (∑ j, |b₂ j|^3) +
        sliceVariance k' (score b₂) / M'.card)) + _ +
      |sliceVariance k (score b₁) + sliceVariance k' (score b₂) - τ^2| / 2 at key
  rw [slice_variance_score hk hb₁, slice_variance_score hk' hb₂,
    sum_transport M fun x => |c x - popMean M c|^3, sum_transport M' fun x => |c' x - popMean M' c'|^3,
    sum_transport M fun x => (c x - popMean M c)^2,
    sum_transport M' fun x => (c' x - popMean M' c')^2] at key
  refine le_trans (le_of_eq ?_) key
  congr 2
  rw [sample_transport]
  refine expect_congr rfl fun X hX => ?_
  rw [sample_transport]
  refine expect_congr rfl fun Y hY => ?_
  congr 1
  have hs {γ : Type} [DecidableEq γ] (N : Finset γ) (d : γ → ℝ) {j : ℕ} {Z : Row N.card}
      (hZ : Z ∈ slice N.card j) :
      ∑ x ∈ Z.map (N.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)), d x =
        j * popMean N d + score (fun i => d (N.equivFin.symm i) - popMean N d) Z := by
    rw [sum_map]
    unfold score
    rw [sum_sub_distrib, sum_const, (mem_powersetCard.mp hZ).2, nsmul_eq_mul]
    change ∑ x ∈ Z, d (N.equivFin.symm x) = _
    ring
  rw [hs M c hX, hs M' c' hY]
  change _ = _ + (score (fun i => _) X + score (fun i => _) Y)
  ring

end WindowLong
