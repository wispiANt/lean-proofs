module

public import FixedProof.Scores.SplitC

@[expose] public section

/-! **Lemma 42** (split scores), final form on two label sets `U`, `V` with one function `H y` for each score `y` of the first group. -/
open Finset MeasureTheory LastTools

namespace Last.Sc
variable {α : Type*} [DecidableEq α]

/-- **Lemma 42.** The first group has `k`, `k'` labels of `U`, `V`, with score `y`, the second one is uniform in the rest, with `p`, `p'` labels. The
conditional mean of `H(y, score of the second group)` is `E H(y, -θ y + √(ω Q) ζ)` up to an error whose mean square is at most the right side. -/
theorem lemma42 {U V : Finset α} {k p k' p' : ℕ} {θ ω ϱ R : ℝ} (s : Share U.card k p θ ω ϱ R) (s' : Share V.card k' p' θ ω ϱ R) (hω : 0 ≤ ω) (hR : 0 ≤ R)
    {c : α → ℝ} (hc : ∑ x ∈ U, c x = 0) (hc' : ∑ x ∈ V, c x = 0) {a Q : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ U, |c x| ≤ a) (h' : ∀ x ∈ V, |c x| ≤ a)
    (hQ : ∑ x ∈ U, c x ^ 2 + ∑ x ∈ V, c x ^ 2 = Q) {H H1 H2 : ℝ → ℝ → ℝ} {B₁ B₂ B₃ : ℝ} (t : ∀ y, Tame (H y) (H1 y) (H2 y) B₁ B₂ B₃) :
    (smean U k fun X => smean V k' fun Y =>
      ((smean (U \ X) p fun Z => smean (V \ Y) p' fun W => H (∑ x ∈ X, c x + ∑ x ∈ Y, c x) (∑ x ∈ Z, c x + ∑ x ∈ W, c x)) -
        ∫ z, H (∑ x ∈ X, c x + ∑ x ∈ Y, c x) (-(θ * (∑ x ∈ X, c x + ∑ x ∈ Y, c x)) + √(ω * Q) * z) ∂gau) ^ 2) ≤
      8 * ((a * (64 * B₂ * √Q + 8 * B₃ * Q)) ^ 2 + B₁ ^ 2 * ϱ ^ 2 * Q + B₂ ^ 2 * (1 + 3 * R) * a ^ 2 * Q + B₂ ^ 2 * ϱ ^ 2 * Q ^ 2) := by
  have p1 := (t 0).p1
  have p2 := (t 0).p2
  have p3 := (t 0).p3
  have ϱ0 : 0 ≤ ϱ := (abs_nonneg _).trans s.mean
  set q := ∑ x ∈ U, c x ^ 2 with hq
  set q' := ∑ x ∈ V, c x ^ 2 with hq'
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have q0' : 0 ≤ q' := sum_nonneg fun _ _ => sq_nonneg _
  have Q0 : 0 ≤ Q := by linarith
  set f : Finset α → ℝ := fun X => ∑ x ∈ X, (c x ^ 2 - q / U.card)
  set f' : Finset α → ℝ := fun X => ∑ x ∈ X, (c x ^ 2 - q' / V.card)
  set y : Finset α → ℝ := fun X => ∑ x ∈ X, c x
  set M : ℝ := ((U.card - k : ℕ) : ℝ)
  set M' : ℝ := ((V.card - k' : ℕ) : ℝ)
  set E := a * (64 * B₂ * √Q + 8 * B₃ * Q)
  -- one conditional law
  have pt : ∀ X ⊆ U, X.card = k → ∀ Y ⊆ V, Y.card = k' →
      ((smean (U \ X) p fun Z => smean (V \ Y) p' fun W => H (y X + y Y) (∑ x ∈ Z, c x + ∑ x ∈ W, c x)) -
        ∫ z, H (y X + y Y) (-(θ * (y X + y Y)) + √(ω * Q) * z) ∂gau) ^ 2 ≤
      8 * (E ^ 2 + (B₁ * ϱ) ^ 2 * y X ^ 2 + (B₁ * ϱ) ^ 2 * y Y ^ 2 + B₂ ^ 2 * f X ^ 2 + B₂ ^ 2 * f' Y ^ 2 + B₂ ^ 2 * (y X ^ 2 / M) ^ 2 +
        B₂ ^ 2 * (y Y ^ 2 / M') ^ 2 + (B₂ * ϱ * Q) ^ 2) := by
    intro X hX hXk Y hY hYk
    have cX : (U \ X).card = U.card - k := by rw [card_sdiff_of_subset hX, hXk]
    have cY : (V \ Y).card = V.card - k' := by rw [card_sdiff_of_subset hY, hYk]
    have kX : p ≤ (U \ X).card := by rw [cX]; exact s.pk
    have kY : p' ≤ (V \ Y).card := by rw [cY]; exact s'.pk
    obtain ⟨m1, v1⟩ := side_cond s hX hXk hc
    obtain ⟨m2, v2⟩ := side_cond s' hY hYk hc'
    have e1 := two_any kX kY (t (y X + y Y)) ha (fun x hx => h x (mem_sdiff.mp hx).1) fun x hx => h' x (mem_sdiff.mp hx).1
    have r1 : ∑ x ∈ U \ X, c x ^ 2 ≤ q := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
    have r2 : ∑ x ∈ V \ Y, c x ^ 2 ≤ q' := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
    have e2 : a * (32 * B₂ * √(∑ x ∈ U \ X, c x ^ 2) + 8 * B₃ * ∑ x ∈ U \ X, c x ^ 2) + a * (32 * B₂ * √(∑ x ∈ V \ Y, c x ^ 2) + 8 * B₃ * ∑ x ∈ V \ Y, c x ^ 2) ≤ E := by
      calc _ ≤ a * (32 * B₂ * √Q + 8 * B₃ * q) + a * (32 * B₂ * √Q + 8 * B₃ * q') := by gcongr <;> linarith
        _ = _ := by simp only [E]; rw [← hQ]; ring
    have w0 : 0 ≤ vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c :=
      add_nonneg (mul_nonneg (vfac_01 kX).1 (ss_nonneg _ _)) (mul_nonneg (vfac_01 kY).1 (ss_nonneg _ _))
    have e3 := (t (y X + y Y)).gau_lip (p * mu (U \ X) c + p' * mu (V \ Y) c) (-(θ * (y X + y Y))) w0 (mul_nonneg hω Q0)
    have e4 : |p * mu (U \ X) c + p' * mu (V \ Y) c - -(θ * (y X + y Y))| ≤ ϱ * |y X| + ϱ * |y Y| := by
      rw [show p * mu (U \ X) c + p' * mu (V \ Y) c - -(θ * (y X + y Y)) = (p * mu (U \ X) c + θ * y X) + (p' * mu (V \ Y) c + θ * y Y) by ring]
      exact (abs_add_le _ _).trans (add_le_add m1 m2)
    have e5 : |vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c - ω * Q| ≤ |f X| + |f' Y| + y X ^ 2 / M + y Y ^ 2 / M' + ϱ * Q := by
      rw [show vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c - ω * Q =
        (vfac (U \ X) p * ss (U \ X) c - ω * q) + (vfac (V \ Y) p' * ss (V \ Y) c - ω * q') by rw [← hQ]; ring]
      refine (abs_add_le _ _).trans ((add_le_add v1 v2).trans_eq ?_)
      rw [← hQ]; simp only [f, f', y, M, M']; ring
    have tot := (abs_add_le _ _).trans (add_le_add (e1.trans e2) (e3.trans (add_le_add (mul_le_mul_of_nonneg_left e4 p1) (mul_le_mul_of_nonneg_left e5 p2))))
    rw [sub_add_sub_cancel] at tot
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) tot 2).trans ?_
    have h8 := sq_sum8 E (B₁ * ϱ * |y X|) (B₁ * ϱ * |y Y|) (B₂ * |f X|) (B₂ * |f' Y|) (B₂ * (y X ^ 2 / M)) (B₂ * (y Y ^ 2 / M')) (B₂ * ϱ * Q)
    simp only [mul_pow _ |_|, sq_abs] at h8
    refine le_trans (le_of_eq ?_) (h8.trans_eq ?_)
    · ring
    · ring
  -- the means
  have ku := s.ku.le
  have kv := s'.ku.le
  obtain ⟨a1, a2, a3⟩ := side_moments s hR hc ha h
  obtain ⟨b1, b2, b3⟩ := side_moments s' hR hc' ha h'
  refine (smean_mono fun X hX hXk => smean_mono fun Y hY hYk => pt X hX hXk Y hY hYk).trans ?_
  simp only [smean_mul_left, smean_add, smean_const ku, smean_const kv]
  calc _ ≤ 8 * (E ^ 2 + (B₁ * ϱ) ^ 2 * q + (B₁ * ϱ) ^ 2 * q' + B₂ ^ 2 * (a ^ 2 * q) + B₂ ^ 2 * (a ^ 2 * q') + B₂ ^ 2 * (3 * R * a ^ 2 * q) +
        B₂ ^ 2 * (3 * R * a ^ 2 * q') + (B₂ * ϱ * Q) ^ 2) := by gcongr
    _ = _ := by rw [← hQ]; ring

end Last.Sc
