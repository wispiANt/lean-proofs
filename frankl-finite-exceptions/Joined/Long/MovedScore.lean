module

public import Joined.Window.ScoreMoment

@[expose] public section

/-! §33.6. A score seen from a second pure width.

The residual of a precision score at the width K equals the score of the
coefficients minus the signed slab indicator, recentred, minus the offset at
the width K'. The second moment on a rank of the new width needs no centering. -/

open Finset Window

namespace WindowLong

/-- One on the labels removed from the prefix, minus one on those added. -/
noncomputable def slabSign {n : ℕ} (m m' : ℕ) (x : Fin n) : ℝ :=
  (if x.val < m then 1 else 0) - (if x.val < m' then 1 else 0)

theorem score_prefix {n : ℕ} (m : ℕ) (X : Row n) :
    (∑ x ∈ X, (if x.val < m then (1 : ℝ) else 0)) = prefixCount m X := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold prefixCount
  congr 2
  ext x
  simp [mem_initialSegment]

theorem score_slabSign {n : ℕ} (m m' : ℕ) (X : Row n) :
    score (slabSign m m') X = (prefixCount m X : ℝ) - prefixCount m' X := by
  unfold score slabSign
  rw [sum_sub_distrib, score_prefix, score_prefix]

theorem sum_slabSign {n m m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n) :
    ∑ x : Fin n, slabSign m m' x = (m : ℝ) - m' := by
  have h (v : ℕ) (hv : v ≤ n) : prefixCount v (univ : Row n) = v := by
    unfold prefixCount
    rw [univ_inter, card_initialSegment hv]
  have := score_slabSign m m' (univ : Row n)
  rw [h m hm, h m' hm'] at this
  exact this

/-- The residual at K read at K'. -/
theorem residual_move (a : Parameters) (K K' : ℕ) (q : PrecisionScore a.n) (X : Row a.n) :
    q.residual (Split.pure a K) X =
      score (fun x => q.coeff x - slabSign (width a K) (width a K') x) X +
        ((K : ℝ) - K') + q.intercept - (Split.pure a K').offset X := by
  have h : score (fun x => q.coeff x - slabSign (width a K) (width a K') x) X =
      score q.coeff X - score (slabSign (width a K) (width a K')) X := by
    unfold score
    exact sum_sub_distrib _ _
  rw [h, score_slabSign]
  unfold PrecisionScore.residual Split.offset Split.pure
  push_cast
  ring

theorem sum_sq_sub_mean_le {α : Type*} (P : Finset α) (e : α → ℝ) :
    ∑ x ∈ P, (e x - (∑ y ∈ P, e y) / P.card)^2 ≤ ∑ x ∈ P, (e x)^2 := by
  set T := ∑ y ∈ P, e y with hT
  have h : ∑ x ∈ P, (e x - T / P.card)^2 =
      ∑ x ∈ P, (e x)^2 - 2 * (T / P.card) * T + P.card * (T / P.card)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 2
    rw [hT, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h]
  by_cases hP : (P.card : ℝ) = 0
  · simp [hP]
  · have he : (P.card : ℝ) * (T / P.card)^2 = (T / P.card) * T := by field_simp
    have h0 : 0 ≤ (T / P.card) * T := by
      rw [← he]; positivity
    rw [he]
    linarith only [h0]

theorem sum_sub_mean_eq_zero {α : Type*} (P : Finset α) (e : α → ℝ) (hP : 0 < P.card) :
    ∑ x ∈ P, (e x - (∑ y ∈ P, e y) / P.card) = 0 := by
  have : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- Rows of a rank have fixed intersections with the two parts. -/
theorem rank_part_cards {a : Parameters} (b : Split a) {k l : ℕ} (hd : k + l = a.d)
    {X : Row a.n} (hX : X ∈ b.rank ((k : ℤ) - b.K)) :
    (X ∩ initialSegment a.n b.m).card = k ∧ (X ∩ (initialSegment a.n b.m)ᶜ).card = l := by
  obtain ⟨hs, ho⟩ := mem_filter.mp hX
  have h₁ : prefixCount b.m X = k := by
    unfold Split.offset at ho
    omega
  have hc := mem_slice.mp hs
  have h₂ := card_inter_add_card_sdiff X (initialSegment a.n b.m)
  rw [sdiff_eq_inter_compl] at h₂
  exact ⟨h₁, by unfold prefixCount at h₁; omega⟩

/-- Remove the part means of the coefficients. -/
noncomputable def partCentered {a : Parameters} (b : Split a) (e : Fin a.n → ℝ) (x : Fin a.n) : ℝ :=
  e x - if x ∈ initialSegment a.n b.m then
      (∑ y ∈ initialSegment a.n b.m, e y) / (initialSegment a.n b.m).card
    else (∑ y ∈ (initialSegment a.n b.m)ᶜ, e y) / ((initialSegment a.n b.m)ᶜ).card

theorem score_partCentered {a : Parameters} (b : Split a) (e : Fin a.n → ℝ) {k l : ℕ}
    (hd : k + l = a.d) {X : Row a.n} (hX : X ∈ b.rank ((k : ℤ) - b.K)) :
    score e X = score (partCentered b e) X +
      (k * ((∑ y ∈ initialSegment a.n b.m, e y) / (initialSegment a.n b.m).card) +
       l * ((∑ y ∈ (initialSegment a.n b.m)ᶜ, e y) / ((initialSegment a.n b.m)ᶜ).card)) := by
  obtain ⟨h₁, h₂⟩ := rank_part_cards b hd hX
  unfold score partCentered
  rw [sum_sub_distrib, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    filter_mem_eq_inter, h₁]
  have : (X.filter fun x => x ∉ initialSegment a.n b.m) = X ∩ (initialSegment a.n b.m)ᶜ := by
    ext x; simp
  rw [this, h₂]
  ring

/-- The second moment about any constant of an uncentred score on a rank. -/
theorem shifted_rank_second_moment {a : Parameters} (b : Split a)
    (e : Fin a.n → ℝ) {k l : ℕ} (hd : k + l = a.d)
    (hm : b.m ≤ a.n) (hk : 2 ≤ k) (hl : 2 ≤ l) (hk' : k ≤ b.m) (hl' : l ≤ b.N)
    {ρ : ℝ} (hρk : (k : ℝ) / b.m ≤ ρ) (hρl : (l : ℝ) / b.N ≤ ρ) (τ : ℝ) :
    (∑ X ∈ b.rank ((k : ℤ) - b.K), (score e X + τ)^2) ≤
      (b.rank ((k : ℤ) - b.K)).card * (4 * ρ * (∑ x, (e x)^2) +
        2 * ((k : ℝ) / b.m * (∑ y ∈ initialSegment a.n b.m, e y) +
          (l : ℝ) / b.N * (∑ y ∈ (initialSegment a.n b.m)ᶜ, e y) + τ)^2) := by
  classical
  let I := initialSegment a.n b.m
  let c := partCentered b e
  have hI : I.card = b.m := card_initialSegment hm
  have hJ : Iᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, hI]; rfl
  have hc₁ : ∑ x ∈ I, c x = 0 := by
    rw [← sum_sub_mean_eq_zero I e (by omega)]
    exact sum_congr rfl fun x hx => by simp only [c, partCentered, I] at hx ⊢; rw [ite_eq_left hx]
  have hc₂ : ∑ x ∈ Iᶜ, c x = 0 := by
    rw [← sum_sub_mean_eq_zero Iᶜ e (by omega)]
    exact sum_congr rfl fun x hx => by
      simp only [c, partCentered, I] at hx ⊢; rw [ite_eq_right (mem_compl.mp hx)]
  have hcs : ∑ x, (c x)^2 ≤ ∑ x, (e x)^2 := by
    rw [← sum_add_sum_compl I, ← sum_add_sum_compl I (fun x => (e x)^2)]
    refine add_le_add (le_trans (le_of_eq ?_) (sum_sq_sub_mean_le I e))
      (le_trans (le_of_eq ?_) (sum_sq_sub_mean_le Iᶜ e))
    · exact sum_congr rfl fun x hx => by
        simp only [c, partCentered, I] at hx ⊢; rw [ite_eq_left hx]
    · exact sum_congr rfl fun x hx => by
        simp only [c, partCentered, I] at hx ⊢; rw [ite_eq_right (mem_compl.mp hx)]
  have hρ : 0 ≤ ρ := le_trans (by positivity) hρk
  have hM := centered_rank_second_moment b c hd hm hk hl hk' hl' hρk hρl hc₁ hc₂
  set μ := (k : ℝ) / b.m * (∑ y ∈ I, e y) + (l : ℝ) / b.N * (∑ y ∈ Iᶜ, e y) + τ with hμ
  calc
    _ ≤ ∑ X ∈ b.rank ((k : ℤ) - b.K), (2 * (score c X)^2 + 2 * μ^2) := by
      apply sum_le_sum
      intro X hX
      have he : score e X + τ = score c X + μ := by
        rw [score_partCentered b e hd hX]
        change _ + (_ * (_ / (I.card : ℝ)) + _ * (_ / (Iᶜ.card : ℝ))) + τ = _
        rw [hI, hJ, hμ]
        ring
      rw [he]
      nlinarith only [sq_nonneg (score c X - μ)]
    _ = 2 * (∑ X ∈ b.rank ((k : ℤ) - b.K), (score c X)^2) +
        (b.rank ((k : ℤ) - b.K)).card * (2 * μ^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h1 : ((b.rank ((k : ℤ) - b.K)).card : ℝ) * (2 * ρ) * (∑ x, (c x)^2) ≤
          (b.rank ((k : ℤ) - b.K)).card * (2 * ρ) * (∑ x, (e x)^2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      nlinarith only [hM, h1]

end WindowLong
