module

public import Joined.LastTools.Defs
public import FixedProof.LastTools.Atoms

@[expose] public section

/-!
# Hypergeometric atoms (Lemma 22), main statements
-/

open Finset

namespace LastTools

/-- Lower bound to the right of the mode. -/
lemma hyp_right {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1) {A : ℝ}
    (hA : 1 ≤ A) (hσ : 2 * (A + 2) ≤ hsd M K s) {k₀ : ℕ} (hpos : 0 < hyp M K s k₀)
    (hmax : ∀ k, hyp M K s k ≤ hyp M K s k₀) (hk₀ : |(k₀ : ℝ) - s * K / M| ≤ 1) {l : ℕ}
    (hl : (l : ℝ) ≤ (A + 1) * hsd M K s) :
    Real.exp (-(2 * l * (l + 1) / hsd M K s ^ 2)) * hyp M K s k₀ ≤ hyp M K s (k₀ + l) := by
  have hσ0 : 0 < hsd M K s := by linarith
  have hw : ∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + l → |(k : ℝ) - s * K / M| ≤ (A + 2) * hsd M K s := by
    intro k h1 h2
    have h1' : (k₀ : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ k₀ + l := by exact_mod_cast h2
    have := abs_le.1 hk₀
    rw [abs_le]; constructor <;> nlinarith
  have h0 := (hyp_window hM hK hs1 hs hA hσ (hw k₀ le_rfl (by omega))).2.2.1
  have := (hyp_up hK (t := 4 / hsd M K s ^ 2) (by exact_mod_cast h0) (hmax _) hpos l
    (fun k h1 h2 => hyp_window hM hK hs1 hs hA hσ (hw k h1 h2)) l le_rfl).1
  convert this using 3
  ring

/-- Lower bound around the mode. -/
lemma hyp_around {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1) {A : ℝ}
    (hA : 1 ≤ A) (hσ : 2 * (A + 2) ≤ hsd M K s) {k₀ : ℕ} (hk₀s : k₀ ≤ s) (hpos : 0 < hyp M K s k₀)
    (hmax : ∀ k, hyp M K s k ≤ hyp M K s k₀) (hk₀ : |(k₀ : ℝ) - s * K / M| ≤ 1) {k : ℕ}
    (hk : |(k : ℝ) - s * K / M| ≤ A * hsd M K s) :
    Real.exp (-(2 * (A + 1) ^ 2 + 1)) * hyp M K s k₀ ≤ hyp M K s k := by
  have hσ0 : 0 < hsd M K s := by linarith
  have key : ∀ l : ℕ, (l : ℝ) ≤ (A + 1) * hsd M K s →
      Real.exp (-(2 * (A + 1) ^ 2 + 1)) ≤ Real.exp (-(2 * l * (l + 1) / hsd M K s ^ 2)) := by
    intro l hl
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have := mul_le_mul hl hl h0 (by positivity)
    nlinarith
  have h1 := abs_le.1 hk
  have h2 := abs_le.1 hk₀
  rcases le_total k₀ k with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have hl : (l : ℝ) ≤ (A + 1) * hsd M K s := by push_cast at h1; nlinarith
    exact (mul_le_mul_of_nonneg_right (key l hl) hpos.le).trans
      (hyp_right hM hK hs1 hs hA hσ hpos hmax hk₀ hl)
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have hl : (l : ℝ) ≤ (A + 1) * hsd M K s := by push_cast at h2; nlinarith
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hr := hsd_reflect (s := s) (by omega : 0 < M) hK
    have h3 := hyp_right (K := M - K) (k₀ := s - (k + l)) (l := l) hM (Nat.sub_le _ _) hs1 hs hA
      (by rwa [hr]) (by rwa [hyp_reflect hK hk₀s]) (fun j => ?_) ?_ (by rwa [hr])
    · rw [hr, hyp_reflect hK hk₀s, show s - (k + l) + l = s - k by omega,
        hyp_reflect hK (by omega)] at h3
      exact (mul_le_mul_of_nonneg_right (key l hl) hpos.le).trans h3
    · rw [hyp_reflect hK hk₀s]
      rcases le_or_gt j s with hj | hj
      · have := hyp_reflect (s := s) (k := s - j) hK (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hj] at this; rw [this]; exact hmax _
      · rw [hyp_eq_zero hj]; exact hpos.le
    · rw [Nat.cast_sub hk₀s, Nat.cast_sub hK]
      have : (s : ℝ) - (k + l : ℕ) - s * (M - K) / M = -((k + l : ℕ) - s * K / M) := by
        field_simp; ring
      rw [this, abs_neg]; exact hk₀

/-- **Lemma 22 (a)**: hypergeometric atoms are at most `e³/σ`. -/
theorem hyp_le {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1)
    (hσ : 6 ≤ hsd M K s) (k : ℕ) : hyp M K s k ≤ Real.exp 3 / hsd M K s := by
  obtain ⟨k₀, hk₀s, hpos, hmax, hk₀⟩ := hyp_mode (by omega) hK (by omega : s ≤ M)
  refine (hmax k).trans ?_
  set σ := hsd M K s with hσd
  have hσ0 : 0 < σ := by linarith
  have h1 : ∀ l ∈ range ⌈σ⌉₊, Real.exp (-3) * hyp M K s k₀ ≤ hyp M K s (k₀ + l) := by
    intro l hl
    have hl' : (l : ℝ) < σ := Nat.lt_ceil.1 (mem_range.1 hl)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
      (hyp_right (A := 1) hM hK hs1 hs le_rfl (by linarith) hpos hmax hk₀ (by linarith))
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith [mul_le_mul hl'.le hl'.le h0 hσ0.le]
  have h2 : ∑ l ∈ range ⌈σ⌉₊, hyp M K s (k₀ + l) ≤ 1 := by
    rw [← sum_hyp hK (by omega : s ≤ M), ← sum_filter_add_sum_filter_not _ (fun l => k₀ + l ≤ s),
      sum_eq_zero (s := filter (fun l => ¬ k₀ + l ≤ s) _) fun l hl =>
        hyp_eq_zero (not_le.1 (mem_filter.1 hl).2), add_zero]
    rw [← sum_image (f := hyp M K s) (g := fun l => k₀ + l) (fun a _ b _ h => by simpa using h)]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hyp_nonneg _ _ _ _
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (by have := (mem_filter.1 hl).2; omega)
  have h3 := (sum_le_sum h1).trans h2
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  have h4 : σ * (Real.exp (-3) * hyp M K s k₀) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil σ) (by positivity)).trans h3
  rw [le_div_iff₀ hσ0]
  rw [Real.exp_neg] at h4
  have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 3).le
  field_simp at this; linarith

/-- The largest atom is at least `3/(20σ)`. -/
lemma le_mode {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs : s ≤ M - 1)
    (hσ : 1 ≤ hsd M K s) {R : ℝ} (hmax : ∀ k, hyp M K s k ≤ R) : 3 / 20 / hsd M K s ≤ R := by
  set σ := hsd M K s with hσd
  have hσ0 : 0 < σ := by linarith
  have hvar := hyp_var (by omega : 0 < M) hK (by omega : s ≤ M)
  have hv : σ ^ 2 = (s : ℝ) * (K / M) * (1 - K / M) * (M - s) / (M - 1) := by
    rw [hσd, hsd, Real.sq_sqrt]
    rw [← hvar]; exact sum_nonneg fun _ _ => mul_nonneg (hyp_nonneg _ _ _ _) (sq_nonneg _)
  rw [← hv] at hvar
  set μ : ℝ := s * K / M with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hR : 0 ≤ R := (hyp_nonneg M K s 0).trans (hmax 0)
  set I := (range (s + 1)).filter fun k : ℕ => |(k : ℝ) - μ| ≤ 2 * σ with hI
  have h1 : 3 / 4 ≤ ∑ k ∈ I, hyp M K s k := by
    have h : ∑ k ∈ (range (s + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ 2 * σ), hyp M K s k ≤
        1 / 4 := by
      have : ∑ k ∈ (range (s + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ 2 * σ),
          hyp M K s k * (4 * σ ^ 2) ≤ σ ^ 2 := by
        refine le_trans (sum_le_sum fun k hk => ?_) ((sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun _ _ _ => mul_nonneg (hyp_nonneg _ _ _ _) (sq_nonneg _)).trans_eq
          hvar)
        refine mul_le_mul_of_nonneg_left ?_ (hyp_nonneg _ _ _ _)
        have := not_le.1 (mem_filter.1 hk).2
        rw [← sq_abs ((k : ℝ) - μ)]
        nlinarith [abs_nonneg ((k : ℝ) - μ)]
      rw [← sum_mul] at this
      have hs2 : 0 < σ ^ 2 := by positivity
      nlinarith
    have := sum_filter_add_sum_filter_not (range (s + 1)) (fun k : ℕ => |(k : ℝ) - μ| ≤ 2 * σ)
      (hyp M K s)
    rw [sum_hyp hK (by omega)] at this
    linarith
  have h2 : (I.card : ℝ) ≤ 5 * σ := by
    have hsub : I ⊆ Icc ⌈μ - 2 * σ⌉₊ ⌊μ + 2 * σ⌋₊ := fun k hk => by
      have := abs_le.1 (mem_filter.1 hk).2
      exact mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    rcases Nat.eq_zero_or_pos I.card with h0 | h0
    · rw [h0]; push_cast; linarith
    · have h3 : ((I.card + ⌈μ - 2 * σ⌉₊ : ℕ) : ℝ) ≤ (⌊μ + 2 * σ⌋₊ + 1 : ℕ) := by
        exact_mod_cast (by omega)
      push_cast at h3
      linarith [Nat.le_ceil (μ - 2 * σ), Nat.floor_le (by linarith : 0 ≤ μ + 2 * σ)]
  have h3 : 3 / 4 ≤ (I.card : ℝ) * R := h1.trans ((sum_le_card_nsmul _ _ _ fun k _ => hmax k).trans_eq
    (nsmul_eq_mul _ _))
  rw [div_le_iff₀ hσ0]
  nlinarith [mul_le_mul_of_nonneg_right h2 hR]

lemma atomC_pos (A : ℝ) : 0 < atomC A := by unfold atomC; positivity

/-- **Lemma 22 (b)**: lower bound for the atoms within `A` standard deviations. -/
theorem le_hyp {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1) {A : ℝ}
    (hA : 1 ≤ A) (hσ : 2 * (A + 2) ≤ hsd M K s) {k : ℕ}
    (hk : |(k : ℝ) - s * K / M| ≤ A * hsd M K s) : atomC A / hsd M K s ≤ hyp M K s k := by
  obtain ⟨k₀, hk₀s, hpos, hmax, hk₀⟩ := hyp_mode (by omega) hK (by omega : s ≤ M)
  refine le_trans ?_ (hyp_around hM hK hs1 hs hA hσ hk₀s hpos hmax hk₀ hk)
  have := mul_le_mul_of_nonneg_left (le_mode hM hK hs (by linarith) hmax)
    (Real.exp_pos (-(2 * (A + 1) ^ 2 + 1))).le
  refine le_trans (le_of_eq ?_) this
  unfold atomC; ring

/-- **Lemma 22 (c)**: comparison of two atoms within `A` standard deviations. -/
theorem hyp_ratio {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1) {A : ℝ}
    (hA : 1 ≤ A) (hσ : 2 * (A + 2) ≤ hsd M K s) {k k' : ℕ}
    (hk : |(k : ℝ) - s * K / M| ≤ A * hsd M K s) (hk' : |(k' : ℝ) - s * K / M| ≤ A * hsd M K s) :
    0 < hyp M K s k ∧ Real.exp (-(2 * (A + 1) ^ 2 + 1)) ≤ hyp M K s k' / hyp M K s k := by
  have h0 : 0 < hyp M K s k := lt_of_lt_of_le (div_pos (atomC_pos A) (by linarith))
    (le_hyp hM hK hs1 hs hA hσ hk)
  refine ⟨h0, ?_⟩
  obtain ⟨k₀, hk₀s, hpos, hmax, hk₀⟩ := hyp_mode (by omega) hK (by omega : s ≤ M)
  rw [le_div_iff₀ h0]
  exact (mul_le_mul_of_nonneg_left (hmax k) (Real.exp_pos _).le).trans
    (hyp_around hM hK hs1 hs hA hσ hk₀s hpos hmax hk₀ hk')

end LastTools
