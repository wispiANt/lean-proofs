module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Finite

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem swap_preserves_block {α : Type*} [DecidableEq α] (A : Finset α)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) (x : α) :
    Equiv.swap p q x ∈ A ↔ x ∈ A := by
  by_cases hxp : x = p
  · subst x
    simpa using iff_of_true hq hp
  by_cases hxq : x = q
  · subst x
    simpa using iff_of_true hp hq
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]

private theorem swap_map_block {α : Type*} [DecidableEq α] (A : Finset α)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) (π : Equiv.Perm α) :
    A.map (π * Equiv.swap p q).toEmbedding = A.map π.toEmbedding := by
  ext x
  let y := π.symm x
  have hy : π y = x := π.apply_symm_apply x
  rw [← hy, mem_map, mem_map]
  constructor
  · rintro ⟨u, hu, hu'⟩
    have h : Equiv.swap p q u = y := by
      apply π.injective
      exact hu'
    exact ⟨y, h ▸ (swap_preserves_block A hp hq u).2 hu, rfl⟩
  · rintro ⟨u, hu, hu'⟩
    have h : u = y := π.injective hu'
    subst u
    refine ⟨Equiv.swap p q y, (swap_preserves_block A hp hq y).2 hu, ?_⟩
    change π (Equiv.swap p q (Equiv.swap p q y)) = π y
    simp

private theorem expect_block_position {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (p : α) (hp : p ∈ A) (F : Finset α → α → ℝ) :
    (𝔼 π : Equiv.Perm α, F (A.map π.toEmbedding) (π p)) =
    𝔼 π : Equiv.Perm α, 𝔼 q ∈ A, F (A.map π.toEmbedding) (π q) := by
  have h (q : α) (hq : q ∈ A) :
      (𝔼 π : Equiv.Perm α, F (A.map π.toEmbedding) (π p)) =
      𝔼 π : Equiv.Perm α, F (A.map π.toEmbedding) (π q) := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap p q)) _ _ fun π => ?_
    change F (A.map π.toEmbedding) (π p) =
      F (A.map (π * Equiv.swap p q).toEmbedding) (π (Equiv.swap p q q))
    rw [swap_map_block A hp hq, Equiv.swap_apply_right]
  rw [Finset.expect_comm]
  exact (expect_const ⟨p, hp⟩ _).symm.trans (expect_congr rfl h)

private theorem expect_map_embedding {α β : Type*} (e : α ↪ β)
    (s : Finset α) (f : β → ℝ) :
    (𝔼 a ∈ s.map e, f a) = 𝔼 a ∈ s, f (e a) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]

/-- At a fixed aggregate, the leaving inside label and the entering outside
label of the reverse split may be integrated as independent uniform labels
of their two current blocks, even with a test of both unordered blocks. -/
theorem trial_order_exchange_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (p : α) (q : β) (hp : p ∈ A) (hq : q ∈ B)
    (F : Finset α → Finset β → α → β → ℝ) :
    (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π p) (τ q)) =
    𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      𝔼 a ∈ A.map π.toEmbedding, 𝔼 b ∈ B.map τ.toEmbedding,
        F (A.map π.toEmbedding) (B.map τ.toEmbedding) a b := by
  calc
    _ = 𝔼 τ : Equiv.Perm β, 𝔼 π : Equiv.Perm α,
        F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π p) (τ q) :=
      Finset.expect_comm _ _ _
    _ = 𝔼 τ : Equiv.Perm β, 𝔼 π : Equiv.Perm α,
        𝔼 a ∈ A, F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π a) (τ q) :=
      expect_congr rfl fun τ _ => expect_block_position A p hp
        (fun X a => F X (B.map τ.toEmbedding) a (τ q))
    _ = 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        𝔼 a ∈ A, F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π a) (τ q) :=
      Finset.expect_comm _ _ _
    _ = _ := by
      apply expect_congr rfl
      intro π _
      simp only [expect_map_embedding, Equiv.toEmbedding_apply]
      calc
        _ = 𝔼 a ∈ A, 𝔼 τ : Equiv.Perm β,
            F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π a) (τ q) :=
          Finset.expect_comm _ _ _
        _ = 𝔼 a ∈ A, 𝔼 τ : Equiv.Perm β, 𝔼 b ∈ B,
            F (A.map π.toEmbedding) (B.map τ.toEmbedding) (π a) (τ b) :=
          expect_congr rfl fun a _ => expect_block_position B q hq
            (fun Y b => F (A.map π.toEmbedding) Y (π a) b)
        _ = _ := Finset.expect_comm _ _ _

end Window.Pairs

namespace Window.Pairs

theorem trial_window_weight_telescope (lo hi T : ℤ)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hlT : lo ≤ T) (hTh : T ≤ hi) (w : ℤ → ℝ) :
    w T - w 0 = ∑ i ∈ Ioc lo hi, cutoffDifference T i * (w i - w (i - 1)) := by
  have h := split_primitive_telescope T 0 w
  simp only [cutoffSupport, min_self, max_self, Ioc_self, sum_empty, sum_const_zero, add_zero] at h
  rw [← h]
  apply sum_subset
  · intro i hi
    rw [mem_Ioc] at hi ⊢
    exact ⟨(le_min hlT hlo).trans_lt hi.1, hi.2.trans (max_le hTh hhi)⟩
  · intro i _ hnot
    have he : (i ≤ T) ↔ (i ≤ 0) := by
      change i ∉ Ioc (min T 0) (max T 0) at hnot
      rw [mem_Ioc] at hnot
      omega
    simp [cutoffDifference, baseline, he]

/-- A nested test on a clipped order has one last passing rank.
This gives the rank-mask identity used in the order normalizer. -/
theorem trial_nested_order_cutoff (lo hi : ℤ) (hlo : lo ≤ hi) (pass : ℤ → Bool)
    (hbottom : pass lo = true)
    (hnested : ∀ i ∈ Icc lo hi, ∀ j ∈ Icc lo hi, i ≤ j → pass j = true → pass i = true) :
    ∃ T ∈ Icc lo hi, ∀ i ∈ Icc lo hi, pass i = true ↔ i ≤ T := by
  let ranks := (Icc lo hi).filter (fun i => pass i = true)
  have hne : ranks.Nonempty := ⟨lo, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hlo⟩, hbottom⟩⟩
  let T := ranks.max' hne
  have hT : T ∈ ranks := max'_mem ranks hne
  refine ⟨T, (mem_filter.mp hT).1, fun i hi' => ⟨?_, ?_⟩⟩
  · intro hp
    exact le_max' ranks i (mem_filter.mpr ⟨hi', hp⟩)
  · intro hle
    exact hnested i hi' T (mem_filter.mp hT).1 hle (mem_filter.mp hT).2

/-- Exact conditional telescoping on a fixed aggregate in §32.6(2).
Both blocks lose one position at each reverse step: the first row's
inside block and the second row's outside block. The cutoff mask is
read from the current unordered split before the reverse exchange. -/
theorem trial_order_normalizer_identity {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (A : ℤ → Finset α) (B : ℤ → Finset β) (p : ℤ → α) (q : ℤ → β)
    (W : Finset α → Finset β → ℝ) (pass : ℤ → Finset α → Finset β → Bool)
    (T : Equiv.Perm α → Equiv.Perm β → ℤ)
    (hT : ∀ π τ, T π τ ∈ Icc lo hi)
    (hA : ∀ i ∈ Ioc lo hi, p i ∈ A i ∧ A (i - 1) = (A i).erase (p i))
    (hB : ∀ i ∈ Ioc lo hi, q i ∈ B i ∧ B (i - 1) = (B i).erase (q i))
    (hpass : ∀ π τ i, i ∈ Ioc lo hi →
      (pass i ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding) = true ↔ i ≤ T π τ)) :
    let split (i : ℤ) (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      W ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding)
    let drift (X : Finset α) (Y : Finset β) := 𝔼 a ∈ X, 𝔼 b ∈ Y, (W X Y - W (X.erase a) (Y.erase b))
    (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, split (T π τ) π τ) -
      (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, split 0 π τ) =
        ∑ i ∈ Ioc lo hi, 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
          (((if pass i ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding) then 1 else 0) -
            baseline i) * drift ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding)) := by
  intro split drift
  have hrep (i : ℤ) (hi' : i ∈ Ioc lo hi) :
      (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        (cutoffDifference (T π τ) i * (split i π τ - split (i - 1) π τ))) =
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        (((if pass i ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding) then 1 else 0) -
          baseline i) * drift ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding)) := by
    let mask (X : Finset α) (Y : Finset β) : ℝ := (if pass i X Y then 1 else 0) - baseline i
    let f (X : Finset α) (Y : Finset β) (a : α) (b : β) :=
      mask X Y * (W X Y - W (X.erase a) (Y.erase b))
    calc
      _ = 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
          f ((A i).map π.toEmbedding) ((B i).map τ.toEmbedding) (π (p i)) (τ (q i)) := by
        apply expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
        dsimp only [f, mask, split]
        rw [(hA i hi').2, (hB i hi').2, map_erase, map_erase]
        simp only [cutoffDifference, hpass π τ i hi', Equiv.toEmbedding_apply]
      _ = _ := by
        rw [trial_order_exchange_law (A i) (B i) (p i) (q i) (hA i hi').1 (hB i hi').1 f]
        apply expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
        simp only [f, drift, mask, expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
  rw [← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  calc
    _ = 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        ∑ i ∈ Ioc lo hi, cutoffDifference (T π τ) i * (split i π τ - split (i - 1) π τ) :=
      expect_congr rfl fun π _ => expect_congr rfl fun τ _ =>
        trial_window_weight_telescope lo hi (T π τ) hlo hhi (mem_Icc.mp (hT π τ)).1
          (mem_Icc.mp (hT π τ)).2 (fun i => split i π τ)
    _ = _ := by
      simp_rw [expect_sum_comm]
      exact sum_congr rfl hrep

end Window.Pairs
