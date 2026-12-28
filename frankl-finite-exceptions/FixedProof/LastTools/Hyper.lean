module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

/-!
# The hypergeometric law: atoms, recurrence, mean and variance
-/

open Finset

namespace LastTools

/-- The hypergeometric atom `C(K,k) C(M-K,s-k) / C(M,s)` (zero for `k > s`). -/
noncomputable def hyp (M K s k : ℕ) : ℝ :=
  if k ≤ s then (K.choose k : ℝ) * ((M - K).choose (s - k) : ℝ) / (M.choose s : ℝ) else 0

lemma hyp_nonneg (M K s k : ℕ) : 0 ≤ hyp M K s k := by
  unfold hyp; split_ifs <;> positivity

lemma hyp_eq_zero {M K s k : ℕ} (h : s < k) : hyp M K s k = 0 := by
  unfold hyp; rw [ite_eq_right (by omega)]

lemma hyp_reflect {M K s k : ℕ} (hK : K ≤ M) (hk : k ≤ s) :
    hyp M (M - K) s (s - k) = hyp M K s k := by
  unfold hyp
  rw [ite_eq_left (Nat.sub_le _ _), ite_eq_left hk, Nat.sub_sub_self hK, Nat.sub_sub_self hk]
  ring

/-- The recurrence of the atoms, in real form. -/
lemma hyp_succ {M K : ℕ} (hK : K ≤ M) (s k : ℕ) :
    hyp M K s (k + 1) * (((k : ℝ) + 1) * (M - K - s + k + 1)) =
      hyp M K s k * (((K : ℝ) - k) * (s - k)) := by
  rcases lt_trichotomy k s with h | h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    unfold hyp
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show k + m + 1 - (k + 1) = m by omega,
      show k + m + 1 - k = m + 1 by omega]
    have h1 : (K.choose (k + 1) : ℝ) * (k + 1) = K.choose k * ((K : ℝ) - k) := by
      rcases le_or_gt k K with h | h
      · have := Nat.choose_succ_right_eq K k
        have h2 : ((K.choose (k + 1) * (k + 1) : ℕ) : ℝ) = (K.choose k * (K - k) : ℕ) := by rw [this]
        push_cast [Nat.cast_sub h] at h2; exact h2
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h2 : ((M - K).choose (m + 1) : ℝ) * (m + 1) = (M - K).choose m * ((M : ℝ) - K - m) := by
      rcases le_or_gt m (M - K) with h | h
      · have := Nat.choose_succ_right_eq (M - K) m
        have h2 : (((M - K).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((M - K).choose m * (M - K - m) : ℕ) := by rw [this]
        push_cast [Nat.cast_sub h, Nat.cast_sub hK] at h2; exact h2
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    push_cast
    calc _ = ((K.choose (k + 1) : ℝ) * (k + 1)) * ((M - K).choose m * ((M : ℝ) - K - m)) /
          (M.choose (k + m + 1) : ℝ) := by ring
      _ = _ := by rw [h1, ← h2]; ring
  · subst h; rw [hyp_eq_zero (Nat.lt_succ_self _)]; simp
  · rw [hyp_eq_zero h, hyp_eq_zero (by omega)]; simp

variable {α : Type*} [DecidableEq α] {M S : Finset α}

lemma sprob_dec (M : Finset α) (s : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    sprob M s P = smean M s fun X => if P X then 1 else 0 := by
  unfold sprob; exact smean_congr fun X _ _ => by congr

/-- The law of `|X ∩ S|` for a uniform `s`-subset `X` of `M`. -/
theorem sprob_card_inter (hS : S ⊆ M) (s k : ℕ) :
    sprob M s (fun X => (X ∩ S).card = k) = hyp M.card S.card s k := by
  classical
  rw [sprob_dec, smean_eq, sum_boole]
  unfold hyp
  split_ifs with h
  · congr 1
    rw [← card_sdiff_of_subset hS]
    have : ((M.powersetCard s).filter fun X => (X ∩ S).card = k).card =
        ((S.powersetCard k) ×ˢ ((M \ S).powersetCard (s - k))).card := by
      refine card_bij' (fun X _ => (X ∩ S, X \ S)) (fun Y _ => Y.1 ∪ Y.2) ?_ ?_ ?_ ?_
      · intro X hX
        rw [mem_filter, mem_powersetCard] at hX
        rw [mem_product, mem_powersetCard, mem_powersetCard]
        refine ⟨⟨inter_subset_right, hX.2⟩, sdiff_subset_sdiff hX.1.1 le_rfl, ?_⟩
        have := card_inter_add_card_sdiff X S
        dsimp only; omega
      · rintro ⟨A, B⟩ hY
        rw [mem_product, mem_powersetCard, mem_powersetCard] at hY
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hY
        dsimp only at h1 h2 h3 h4
        have hd : Disjoint B S := disjoint_of_subset_left h3 sdiff_disjoint
        have hAB : Disjoint A B := (disjoint_of_subset_right h1 hd).symm
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨union_subset (h1.trans hS) (h3.trans sdiff_subset), ?_⟩, ?_⟩
        · rw [card_union_of_disjoint hAB]; omega
        · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hd, union_empty,
            inter_eq_left.2 h1, h2]
      · intro X _
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      · rintro ⟨A, B⟩ hY
        rw [mem_product, mem_powersetCard, mem_powersetCard] at hY
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hY
        dsimp only at h1 h2 h3 h4
        ext x
        · have := @h1 x; have := @h3 x
          simp only [mem_union, mem_inter, mem_sdiff] at *; tauto
        · have := @h1 x; have := @h3 x
          simp only [mem_union, mem_sdiff] at *; tauto
    rw [this, card_product, card_powersetCard, card_powersetCard]; push_cast; rfl
  · have : ((M.powersetCard s).filter fun X => (X ∩ S).card = k) = ∅ := by
      refine filter_eq_empty_iff.2 fun X hX => ?_
      have := (mem_powersetCard.1 hX).2
      have := card_le_card (inter_subset_left : X ∩ S ⊆ X)
      omega
    rw [this]; simp

/-- Means of functions of `|X ∩ S|`. -/
theorem smean_card_inter (hS : S ⊆ M) (s : ℕ) (f : ℕ → ℝ) :
    smean M s (fun X => f (X ∩ S).card) = ∑ k ∈ range (s + 1), hyp M.card S.card s k * f k := by
  classical
  have h1 : smean M s (fun X => f (X ∩ S).card) =
      smean M s (fun X => ∑ k ∈ range (s + 1), f k * if (X ∩ S).card = k then 1 else 0) := by
    refine smean_congr fun X hX hs => ?_
    have := card_le_card (inter_subset_left : X ∩ S ⊆ X)
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
  rw [h1, smean_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smean_mul_left, ← sprob_card_inter hS, mul_comm, sprob_dec]

/-- The hypergeometric law as the law of a section. -/
lemma sum_hyp_mul {M K s : ℕ} (hK : K ≤ M) (f : ℕ → ℝ) :
    ∑ k ∈ range (s + 1), hyp M K s k * f k =
      smean (univ : Finset (Fin M)) s fun X => f (X ∩ univ.filter fun i => i.1 < K).card := by
  have h : (univ.filter fun i : Fin M => i.1 < K).card = K := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hK
  rw [smean_card_inter (filter_subset _ _), h, card_univ, Fintype.card_fin]

lemma sum_hyp {M K s : ℕ} (hK : K ≤ M) (hs : s ≤ M) : ∑ k ∈ range (s + 1), hyp M K s k = 1 := by
  have := sum_hyp_mul (s := s) hK fun _ => 1
  simp only [mul_one] at this
  rw [this, smean_const (by simpa using hs)]

/-- The centred indicator of `S`. -/
lemma card_inter_sub (X : Finset α) :
    ((X ∩ S).card : ℝ) - X.card * S.card / M.card =
      ∑ x ∈ X, ((if x ∈ S then 1 else 0) - (S.card : ℝ) / M.card) := by
  rw [sum_sub_distrib, sum_boole, filter_mem_eq_inter, sum_const, nsmul_eq_mul]; ring

lemma sum_centred (hS : S ⊆ M) (hM : M.Nonempty) :
    ∑ x ∈ M, ((if x ∈ S then 1 else 0) - (S.card : ℝ) / M.card) = 0 := by
  have h : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hM
  rw [← card_inter_sub M, inter_eq_right.2 hS]; field_simp; simp

lemma sum_centred_sq (hS : S ⊆ M) (hM : M.Nonempty) :
    ∑ x ∈ M, ((if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / M.card) ^ 2 =
      S.card * (M.card - S.card) / M.card := by
  have h : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hM
  have h1 : ∀ x : α, ((if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / M.card) ^ 2 =
      (if x ∈ S then 1 else 0) * (1 - 2 * ((S.card : ℝ) / M.card)) + ((S.card : ℝ) / M.card) ^ 2 := by
    intro x; split_ifs <;> ring
  simp only [h1]
  rw [sum_add_distrib, ← sum_mul, sum_boole, filter_mem_eq_inter, inter_eq_right.2 hS, sum_const,
    nsmul_eq_mul]
  field_simp; ring

/-- The variance of the hypergeometric law. -/
theorem hyp_var {M K s : ℕ} (hM : 0 < M) (hK : K ≤ M) (hs : s ≤ M) :
    ∑ k ∈ range (s + 1), hyp M K s k * ((k : ℝ) - s * K / M) ^ 2 =
      s * (K / M) * (1 - K / M) * (M - s) / (M - 1) := by
  have h : (univ.filter fun i : Fin M => i.1 < K).card = K := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hK
  have hne : (univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, mem_univ _⟩
  rw [sum_hyp_mul hK fun k : ℕ => ((k : ℝ) - s * K / M) ^ 2]
  have h1 := smean_sq (M := (univ : Finset (Fin M))) (k := s) (by simpa using hs)
    (sum_centred (S := univ.filter fun i : Fin M => i.1 < K) (filter_subset _ _) hne)
  rw [sum_centred_sq (filter_subset _ _) hne, h, card_univ, Fintype.card_fin] at h1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine Eq.trans (smean_congr fun X _ hc => ?_) (h1.trans ?_)
  · have := card_inter_sub (M := univ) (S := univ.filter fun i : Fin M => i.1 < K) X
    rw [hc, h, card_univ, Fintype.card_fin] at this
    rw [← this]
  · rcases eq_or_ne ((M : ℝ) - 1) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp

end LastTools
