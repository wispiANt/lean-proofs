module

public import FixedProof.LastTools.Hyper

@[expose] public section

/-!
# Hypergeometric atoms (Lemma 22)
-/

open Finset

namespace LastTools

lemma exp_neg_inv_le {u v : ℝ} (hu : 0 < u) (h : 1 / u ≤ v) : (u + 1) * Real.exp (-v) ≤ u := by
  have h1 : (u + 1) / u ≤ Real.exp (1 / u) := by
    have := Real.add_one_le_exp (1 / u)
    have e : (u + 1) / u = 1 / u + 1 := by field_simp; ring
    rw [e]; exact this
  have h2 : Real.exp (1 / u) ≤ Real.exp v := Real.exp_le_exp.2 h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have := h1.trans h2
  rw [div_le_iff₀ hu] at this; linarith

/-- One step of the ratio of consecutive atoms. -/
lemma four_step {u₁ u₂ u₃ u₄ t : ℝ} (h1 : 0 < u₁) (h2 : 0 < u₂) (h3 : 0 < u₃) (h4 : 0 < u₄)
    (ht : 1 / u₁ + 1 / u₂ + 1 / u₃ + 1 / u₄ ≤ t) :
    (u₁ + 1) * (u₂ + 1) * ((u₃ + 1) * (u₄ + 1)) * Real.exp (-t) ≤ u₁ * u₂ * (u₃ * u₄) := by
  have e : Real.exp (-t) ≤ Real.exp (-(1 / u₁)) * Real.exp (-(1 / u₂)) *
      (Real.exp (-(1 / u₃)) * Real.exp (-(1 / u₄))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ (u₁ + 1) * (u₂ + 1) * ((u₃ + 1) * (u₄ + 1)) * (Real.exp (-(1 / u₁)) *
        Real.exp (-(1 / u₂)) * (Real.exp (-(1 / u₃)) * Real.exp (-(1 / u₄)))) :=
        mul_le_mul_of_nonneg_left e (by positivity)
    _ = ((u₁ + 1) * Real.exp (-(1 / u₁))) * ((u₂ + 1) * Real.exp (-(1 / u₂))) *
        (((u₃ + 1) * Real.exp (-(1 / u₃))) * ((u₄ + 1) * Real.exp (-(1 / u₄)))) := by ring
    _ ≤ _ := by
        have a1 := exp_neg_inv_le h1 le_rfl
        have a2 := exp_neg_inv_le h2 le_rfl
        have a3 := exp_neg_inv_le h3 le_rfl
        have a4 := exp_neg_inv_le h4 le_rfl
        gcongr

/-- Descent from the mode to the right. -/
lemma hyp_up {M K s k₀ : ℕ} (hK : K ≤ M) {t : ℝ} (hk₀ : 1 ≤ k₀)
    (hmode : hyp M K s (k₀ - 1) ≤ hyp M K s k₀) (hpos : 0 < hyp M K s k₀) (n : ℕ)
    (hw : ∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + n → 0 < (K : ℝ) - k ∧ 0 < (s : ℝ) - k ∧ 0 < (k : ℝ) ∧
      0 < (M : ℝ) - K - s + k ∧
      1 / ((K : ℝ) - k) + 1 / ((s : ℝ) - k) + 1 / (k : ℝ) + 1 / ((M : ℝ) - K - s + k) ≤ t) :
    ∀ l ≤ n, Real.exp (-(t * (l * (l + 1) / 2))) * hyp M K s k₀ ≤ hyp M K s (k₀ + l) ∧
      Real.exp (-(t * (l + 1))) * (((k₀ + l : ℕ) + 1 : ℝ) * (M - K - s + (k₀ + l : ℕ) + 1)) ≤
        ((K : ℝ) - (k₀ + l : ℕ)) * (s - (k₀ + l : ℕ)) := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hw k₀ le_rfl (by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk₀
    have h := hyp_succ hK s j
    rw [show 1 + j - 1 = j by omega] at hmode
    rw [show 1 + j = j + 1 by omega] at *
    have h4 := four_step a1 a2 a3 a4 a5
    push_cast at *
    simp only [add_zero, zero_add, mul_one] at *
    have b : ((j : ℝ) + 1) * (M - K - s + j + 1) ≤ ((K : ℝ) - j) * (s - j) := by
      have c : 0 ≤ ((K : ℝ) - j) * (s - j) := mul_nonneg (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right hmode c
      rw [← h] at this
      exact le_of_mul_le_mul_left this hpos
    have p : 0 < ((j : ℝ) + 1) * (M - K - s + j + 1) := mul_pos a3 (by linarith)
    have h5 : (((j : ℝ) + 1 + 1) * (M - K - s + (j + 1) + 1)) * Real.exp (-t) *
        (((j : ℝ) + 1) * (M - K - s + j + 1)) ≤
        ((K : ℝ) - (j + 1)) * (s - (j + 1)) * (((j : ℝ) + 1) * (M - K - s + j + 1)) := by
      calc _ ≤ (((j : ℝ) + 1 + 1) * (M - K - s + (j + 1) + 1)) * Real.exp (-t) *
          (((K : ℝ) - j) * (s - j)) := by
            refine mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg ?_ ?_) (Real.exp_pos _).le) <;>
              linarith
        _ = ((K : ℝ) - (j + 1) + 1) * (s - (j + 1) + 1) * (((j : ℝ) + 1 + 1) *
          (M - K - s + (j + 1) + 1)) * Real.exp (-t) := by ring
        _ ≤ _ := h4.trans_eq (by ring)
    have := le_of_mul_le_mul_right h5 p
    linarith
  | succ l ih =>
    intro hl
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨a1, a2, a3, a4, a5⟩ := hw (k₀ + (l + 1)) (by omega) (by omega)
    have h4 := four_step a1 a2 a3 a4 a5
    have h := hyp_succ hK s (k₀ + l)
    rw [show k₀ + l + 1 = k₀ + (l + 1) by omega] at h
    have b0 : (0 : ℝ) < (k₀ + l : ℕ) + 1 := by positivity
    push_cast at *
    have b1 : (0 : ℝ) < M - K - s + (k₀ + l) + 1 := by linarith
    have p := mul_pos b0 b1
    constructor
    · have h5 := mul_le_mul i1 i2 (mul_nonneg (Real.exp_pos _).le p.le) (hyp_nonneg _ _ _ _)
      rw [← h] at h5
      have e : Real.exp (-(t * ((l + 1 : ℝ) * (l + 1 + 1) / 2))) =
          Real.exp (-(t * (l * (l + 1) / 2))) * Real.exp (-(t * (l + 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h5) p
      rw [e]; ring
    · have e : Real.exp (-(t * (l + 1 + 1 : ℝ))) = Real.exp (-t) * Real.exp (-(t * (l + 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      have q : 0 ≤ ((k₀ : ℝ) + (l + 1) + 1) * (M - K - s + (k₀ + (l + 1)) + 1) * Real.exp (-t) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
      have h5 := (mul_le_mul_of_nonneg_left i2 q).trans (le_trans (le_of_eq (by ring)) h4)
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))) p
      · rw [e]; ring
      · ring

/-- The mode of the hypergeometric law lies within one of the mean. -/
lemma hyp_mode {M K s : ℕ} (hM : 0 < M) (hK : K ≤ M) (hs : s ≤ M) :
    ∃ k₀ ≤ s, 0 < hyp M K s k₀ ∧ (∀ k, hyp M K s k ≤ hyp M K s k₀) ∧
      |(k₀ : ℝ) - s * K / M| ≤ 1 := by
  obtain ⟨k₀, hk₀, hmax⟩ := exists_max_image (range (s + 1)) (hyp M K s) ⟨0, by simp⟩
  have hk := Nat.lt_succ_iff.1 (mem_range.1 hk₀)
  have hmax' : ∀ k, hyp M K s k ≤ hyp M K s k₀ := fun k => by
    rcases le_or_gt k s with h | h
    · exact hmax k (mem_range.2 (by omega))
    · rw [hyp_eq_zero h]; exact hyp_nonneg _ _ _ _
  have hpos : 0 < hyp M K s k₀ := by
    by_contra h
    have h0 : ∀ k ∈ range (s + 1), hyp M K s k = 0 := fun k _ =>
      le_antisymm ((hmax' k).trans (not_lt.1 h)) (hyp_nonneg _ _ _ _)
    have := sum_hyp hK hs
    rw [sum_eq_zero h0] at this; norm_num at this
  refine ⟨k₀, hk, hpos, hmax', ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (K : ℝ) ≤ M := by exact_mod_cast hK
  have hs' : (s : ℝ) ≤ M := by exact_mod_cast hs
  have hk' : (k₀ : ℝ) ≤ s := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- support
  have hkK : (k₀ : ℝ) ≤ K := by
    by_contra h
    have h : K < k₀ := by exact_mod_cast not_le.1 h
    unfold hyp at hpos; rw [Nat.choose_eq_zero_of_lt h] at hpos; simp at hpos
  have hkM : (0 : ℝ) ≤ M - K - s + k₀ := by
    by_contra h
    have h : M + k₀ < K + s := by
      have : (M : ℝ) + k₀ < K + s := by linarith [not_le.1 h]
      exact_mod_cast this
    unfold hyp at hpos
    rw [ite_eq_left hk, Nat.choose_eq_zero_of_lt (by omega : M - K < s - k₀)] at hpos; simp at hpos
  have up : ((K : ℝ) - k₀) * (s - k₀) ≤ (k₀ + 1) * (M - K - s + k₀ + 1) := by
    have h := hyp_succ hK s k₀
    have := mul_le_mul_of_nonneg_right (hmax' (k₀ + 1))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ k₀ + 1) (by linarith : (0 : ℝ) ≤ M - K - s + k₀ + 1))
    rw [h] at this
    exact le_of_mul_le_mul_left this hpos
  have dn : (k₀ : ℝ) * (M - K - s + k₀) ≤ (K - k₀ + 1) * (s - k₀ + 1) := by
    rcases k₀ with _ | j
    · push_cast; nlinarith
    · have h := hyp_succ hK s j
      have := mul_le_mul_of_nonneg_right (hmax' j)
        (mul_nonneg (by push_cast at hkK; linarith : (0 : ℝ) ≤ K - j)
          (by push_cast at hk'; linarith : (0 : ℝ) ≤ s - j))
      rw [← h] at this
      have := le_of_mul_le_mul_left this hpos
      push_cast; linarith
  have e : ∀ x : ℝ, x - s * K / M = (x * M - s * K) / M := fun x => by field_simp
  rw [e, abs_div, abs_of_pos hM', div_le_one hM', abs_le]
  have f1 : (K + 1 : ℝ) * (s + 1) ≤ (k₀ + 1) * (M + 2) := by linarith
  have f2 : (k₀ : ℝ) * (M + 2) ≤ (K + 1) * (s + 1) := by linarith
  have g : (0 : ℝ) < M + 2 := by linarith
  have q1 := mul_le_mul_of_nonneg_right f1 hM'.le
  have q2 := mul_le_mul_of_nonneg_right f2 hM'.le
  constructor
  · refine le_of_mul_le_mul_right ?_ g
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hs'), mul_nonneg hs0 (sub_nonneg.2 hK')]
  · refine le_of_mul_le_mul_right ?_ g
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hs'), mul_nonneg hs0 (sub_nonneg.2 hK'),
      mul_nonneg hK0 hs0, mul_nonneg (sub_nonneg.2 hK') (sub_nonneg.2 hs')]

/-- The standard deviation of the hypergeometric law. -/
noncomputable def hsd (M K s : ℕ) : ℝ := √((s : ℝ) * (K / M) * (1 - K / M) * (M - s) / (M - 1))

lemma hsd_reflect {M K s : ℕ} (hM : 0 < M) (hK : K ≤ M) : hsd M (M - K) s = hsd M K s := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold hsd; congr 1; rw [Nat.cast_sub hK]; field_simp; ring

lemma four_inv {a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ V m M : ℝ} (r1 : 0 < a₁) (r2 : 0 < a₂) (r3 : 0 < a₃)
    (r4 : 0 < a₄) (hV : 0 < V) (hm : 0 < m) (v1 : V * m = a₁ * a₂) (v2 : V * m = a₃ * a₄)
    (hs : a₁ + a₂ + (a₃ + a₄) = M) (hM : M ≤ 2 * m) (d1 : a₁ / 2 ≤ x₁) (d2 : a₂ / 2 ≤ x₂)
    (d3 : a₃ / 2 ≤ x₃) (d4 : a₄ / 2 ≤ x₄) : 1 / x₁ + 1 / x₂ + 1 / x₃ + 1 / x₄ ≤ 4 / V := by
  have f : ∀ {a x : ℝ}, 0 < a → a / 2 ≤ x → 1 / x ≤ 2 / a := fun {a x} ha hx => by
    rw [div_le_div_iff₀ (by linarith) ha]; linarith
  have s1 : 2 / a₁ + 2 / a₂ = 2 * (a₁ + a₂) / (V * m) := by
    rw [v1]; field_simp; ring
  have s2 : 2 / a₃ + 2 / a₄ = 2 * (a₃ + a₄) / (V * m) := by
    rw [v2]; field_simp; ring
  calc _ ≤ 2 / a₁ + 2 / a₂ + (2 / a₃ + 2 / a₄) := by linarith [f r1 d1, f r2 d2, f r3 d3, f r4 d4]
    _ = 2 * M / (V * m) := by rw [s1, s2, ← hs]; ring
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) hV]
        nlinarith

lemma mul_div_le_sub_one {a b M : ℝ} (hM : 0 < M) (_ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b)
    (hb1 : b ≤ M - 1) : a * b / M ≤ M - 1 := by
  rw [div_le_iff₀ hM]; nlinarith [mul_le_mul haM hb1 hb hM.le]

/-- The four numbers on the window around the mean. -/
lemma hyp_window {M K s : ℕ} (hM : 2 ≤ M) (hK : K ≤ M) (hs1 : 1 ≤ s) (hs : s ≤ M - 1) {A : ℝ}
    (hA : 1 ≤ A) (hσ : 2 * (A + 2) ≤ hsd M K s) {k : ℝ}
    (hk : |k - s * K / M| ≤ (A + 2) * hsd M K s) :
    0 < (K : ℝ) - k ∧ 0 < (s : ℝ) - k ∧ 0 < k ∧ 0 < (M : ℝ) - K - s + k ∧
      1 / ((K : ℝ) - k) + 1 / ((s : ℝ) - k) + 1 / k + 1 / ((M : ℝ) - K - s + k) ≤
        4 / hsd M K s ^ 2 := by
  set σ := hsd M K s with hσd
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hK' : (K : ℝ) ≤ M := by exact_mod_cast hK
  have hs' : (s : ℝ) ≤ M - 1 := by
    have : ((s + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : s + 1 ≤ M)
    push_cast at this; linarith
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hσ0 : 0 < σ := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : (0 : ℝ) < M - 1 := by linarith
  have hq : (0 : ℝ) ≤ 1 - K / M := by rw [sub_nonneg, div_le_one hM0]; exact hK'
  have hv : σ ^ 2 = (s : ℝ) * (K / M) * (1 - K / M) * (M - s) / (M - 1) := by
    rw [hσd, hsd, Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hq) (by linarith)) hM1.le
  set a₁ : ℝ := K * (M - s) / M with h1
  set a₂ : ℝ := s * (M - K) / M with h2
  set a₃ : ℝ := s * K / M with h3
  set a₄ : ℝ := (M - K) * (M - s) / M with h4
  have v1 : σ ^ 2 * (M - 1) = a₁ * a₂ := by rw [hv, h1, h2]; field_simp
  have v2 : σ ^ 2 * (M - 1) = a₃ * a₄ := by rw [hv, h3, h4]; field_simp
  have p1 : 0 ≤ a₁ := div_nonneg (mul_nonneg hK0 (by linarith)) hM0.le
  have p2 : 0 ≤ a₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) hM0.le
  have p3 : 0 ≤ a₃ := by positivity
  have p4 : 0 ≤ a₄ := div_nonneg (mul_nonneg (by linarith) (by linarith)) hM0.le
  have b1 : a₁ ≤ M - 1 := mul_div_le_sub_one hM0 hK0 hK' (by linarith) (by linarith)
  have b2 : a₂ ≤ M - 1 := by
    rw [h2, mul_comm]
    exact mul_div_le_sub_one hM0 (by linarith) (by linarith) (by linarith) hs'
  have b3 : a₃ ≤ M - 1 := by
    rw [h3, mul_comm]
    exact mul_div_le_sub_one hM0 hK0 hK' (by linarith) hs'
  have b4 : a₄ ≤ M - 1 := mul_div_le_sub_one hM0 (by linarith) (by linarith) (by linarith) (by linarith)
  have hv0 : 0 < σ ^ 2 := by positivity
  have c1 : σ ^ 2 ≤ a₁ := le_of_mul_le_mul_right (v1.trans_le (mul_le_mul_of_nonneg_left b2 p1)) hM1
  have c2 : σ ^ 2 ≤ a₂ := le_of_mul_le_mul_right
    (v1.trans_le ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left b1 p2))) hM1
  have c3 : σ ^ 2 ≤ a₃ := le_of_mul_le_mul_right (v2.trans_le (mul_le_mul_of_nonneg_left b4 p3)) hM1
  have c4 : σ ^ 2 ≤ a₄ := le_of_mul_le_mul_right
    (v2.trans_le ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left b3 p4))) hM1
  have hw : (A + 2) * σ ≤ σ ^ 2 / 2 := by nlinarith
  have hk' := abs_le.1 (hk.trans hw)
  have e1 : (K : ℝ) - k = a₁ - (k - a₃) := by rw [h1, h3]; field_simp; ring
  have e2 : (s : ℝ) - k = a₂ - (k - a₃) := by rw [h2, h3]; field_simp; ring
  have e4 : (M : ℝ) - K - s + k = a₄ + (k - a₃) := by rw [h4, h3]; field_simp; ring
  have d1 : a₁ / 2 ≤ K - k := by rw [e1]; linarith [hk'.2]
  have d2 : a₂ / 2 ≤ s - k := by rw [e2]; linarith [hk'.2]
  have d3 : a₃ / 2 ≤ k := by linarith [hk'.1]
  have d4 : a₄ / 2 ≤ M - K - s + k := by rw [e4]; linarith [hk'.1]
  have r1 : 0 < a₁ := by linarith
  have r2 : 0 < a₂ := by linarith
  have r3 : 0 < a₃ := by linarith
  have r4 : 0 < a₄ := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  exact four_inv (M := (M : ℝ)) r1 r2 r3 r4 hv0 hM1 v1 v2 (by rw [h1, h2, h3, h4]; field_simp; ring)
    (by linarith)
    d1 d2 d3 d4

end LastTools
