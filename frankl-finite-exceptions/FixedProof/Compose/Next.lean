module

public import FixedProof.Scores.SplitD

@[expose] public section

/-! One conditional law on two label sets: the score of the next row, given the labels of the earlier rows. The proof of `two_ab` is that of `Last.Sc.two_any`
in Scores/SplitB.lean, for labels of two types, and `next_row` is the first part of Lemma 42 in Scores/SplitD.lean with one test for each pair of exposed sets. -/
open Finset MeasureTheory LastTools

namespace Last.Comp
open Last.Sc
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {g g1 g2 : ℝ → ℝ} {B₁ B₂ B₃ : ℝ}

/-- both sides, for labels of two kinds: normal approximation with the conditional mean and the conditional variance -/
theorem two_ab {M : Finset α} {M' : Finset β} {k k' : ℕ} (hk : k ≤ M.card) (hk' : k' ≤ M'.card) (t : Tame g g1 g2 B₁ B₂ B₃) {c : α → ℝ} {c' : β → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ M, |c x| ≤ a) (h' : ∀ x ∈ M', |c' x| ≤ a) :
    |(smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c' y)) -
        ∫ z, g (k * mu M c + k' * mu M' c' + √(vfac M k * ss M c + vfac M' k' * ss M' c') * z) ∂gau| ≤
      a * (32 * B₂ * √(∑ x ∈ M, c x ^ 2) + 8 * B₃ * ∑ x ∈ M, c x ^ 2) + a * (32 * B₂ * √(∑ x ∈ M', c' x ^ 2) + 8 * B₃ * ∑ x ∈ M', c' x ^ 2) := by
  set E := a * (32 * B₂ * √(∑ x ∈ M, c x ^ 2) + 8 * B₃ * ∑ x ∈ M, c x ^ 2)
  set E' := a * (32 * B₂ * √(∑ x ∈ M', c' x ^ 2) + 8 * B₃ * ∑ x ∈ M', c' x ^ 2)
  have p := mul_nonneg (vfac_01 hk).1 (ss_nonneg M c)
  have p' := mul_nonneg (vfac_01 hk').1 (ss_nonneg M' c')
  set s := √(vfac M k * ss M c)
  set s' := √(vfac M' k' * ss M' c')
  set u := (k : ℝ) * mu M c
  set u' := (k' : ℝ) * mu M' c'
  have st1 : |(smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c' y)) - smean M k fun X => ∫ z, g (∑ x ∈ X, c x + u' + s' * z) ∂gau| ≤ E' := by
    rw [← smean_sub]
    have b := fun X : Finset α => slice_any hk' t ha h' (∑ x ∈ X, c x)
    rw [abs_le]; constructor
    · rw [← smean_const (M := M) hk (-E')]; exact smean_mono fun X _ _ => (abs_le.mp (b X)).1
    · exact (smean_mono fun X _ _ => (abs_le.mp (b X)).2).trans_eq (smean_const hk _)
  have ig : ∀ X : Finset α, Integrable (fun z => g (u' + s' * z + ∑ x ∈ X, c x)) gau := fun X => by
    refine (t.int (∑ x ∈ X, c x + u') s').congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only; congr 1; ring
  have sw : (smean M k fun X => ∫ z, g (∑ x ∈ X, c x + u' + s' * z) ∂gau) = ∫ z, smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)) ∂gau := by
    rw [integral_smean M k ig]
    congr 1; ext X; congr 1; ext z; congr 1; ring
  have cv : ∫ w, (∫ z, g (u' + s' * w + u + s * z) ∂gau) ∂gau = ∫ z, g (u + u' + √(vfac M k * ss M c + vfac M' k' * ss M' c') * z) ∂gau := by
    have := t.conv (u + u') s s'
    rw [Real.sq_sqrt p, Real.sq_sqrt p'] at this
    rw [← this]; congr 1; ext w; congr 1; ext z; congr 1; ring
  have i1 := integrable_smean M k ig
  have b := fun z : ℝ => slice_any hk t ha h (u' + s' * z)
  have st2 : |∫ z, smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)) ∂gau - ∫ w, (∫ z, g (u' + s' * w + u + s * z) ∂gau) ∂gau| ≤ E := by
    have i4 : Integrable (fun w => ∫ z, g (u' + s' * w + u + s * z) ∂gau) gau := by
      have mc : AEStronglyMeasurable (fun w => ∫ z, g (u' + s' * w + u + s * z) ∂gau) gau := by
        refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => g (u' + s' * p.1 + u + s * p.2)) ?_).aestronglyMeasurable
        exact Continuous.stronglyMeasurable (by have := t.cont; fun_prop)
      refine (i1.norm.add (integrable_const E)).mono' mc (Filter.Eventually.of_forall fun z => ?_)
      have b1 := b z
      rw [abs_sub_comm] at b1
      have b2 := abs_add_le (smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)))
        (∫ w, g (u' + s' * z + u + s * w) ∂gau - smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)))
      rw [add_sub_cancel] at b2
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      linarith
    rw [← integral_sub i1 i4, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := E) (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
    exact b z
  rw [sw] at st1
  rw [cv] at st2
  have t3 := (abs_add_le _ _).trans (add_le_add st1 st2)
  rw [sub_add_sub_cancel] at t3
  linarith

/-- the error at the exposed sets `X`, `Y` -/
noncomputable def errR (U : Finset α) (V : Finset β) (c : α → ℝ) (c' : β → ℝ) (a ϱ : ℝ) (X : Finset α) (Y : Finset β) : ℝ :=
  a * (64 * √(∑ x ∈ U, c x ^ 2 + ∑ x ∈ V, c' x ^ 2) + 8 * (∑ x ∈ U, c x ^ 2 + ∑ x ∈ V, c' x ^ 2)) + ϱ * (|∑ x ∈ X, c x| + |∑ x ∈ Y, c' x|) +
    (|∑ x ∈ X, (c x ^ 2 - (∑ x ∈ U, c x ^ 2) / U.card)| + |∑ x ∈ Y, (c' x ^ 2 - (∑ x ∈ V, c' x ^ 2) / V.card)| +
      (∑ x ∈ X, c x) ^ 2 / (U.card - X.card : ℕ) + (∑ x ∈ Y, c' x) ^ 2 / (V.card - Y.card : ℕ) + ϱ * (∑ x ∈ U, c x ^ 2 + ∑ x ∈ V, c' x ^ 2))

theorem next_row {U : Finset α} {V : Finset β} {k p k' p' : ℕ} {θ ω ϱ R : ℝ} (s : Share U.card k p θ ω ϱ R) (s' : Share V.card k' p' θ ω ϱ R) (hω : 0 ≤ ω)
    {c : α → ℝ} {c' : β → ℝ} (hc : ∑ x ∈ U, c x = 0) (hc' : ∑ x ∈ V, c' x = 0) {a C : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ U, |c x| ≤ a) (h' : ∀ x ∈ V, |c' x| ≤ a)
    (t : Tame g g1 g2 C C C) {X : Finset α} (hX : X ⊆ U) (hXk : X.card = k) {Y : Finset β} (hY : Y ⊆ V) (hYk : Y.card = k') :
    |(smean (U \ X) p fun Z => smean (V \ Y) p' fun W => g (∑ x ∈ Z, c x + ∑ x ∈ W, c' x)) -
        ∫ z, g (-(θ * (∑ x ∈ X, c x + ∑ x ∈ Y, c' x)) + √(ω * (∑ x ∈ U, c x ^ 2 + ∑ x ∈ V, c' x ^ 2)) * z) ∂gau| ≤ C * errR U V c c' a ϱ X Y := by
  have p1 := t.p1
  set q := ∑ x ∈ U, c x ^ 2 with hq
  set q' := ∑ x ∈ V, c' x ^ 2 with hq'
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have q0' : 0 ≤ q' := sum_nonneg fun _ _ => sq_nonneg _
  have cX : (U \ X).card = U.card - k := by rw [card_sdiff_of_subset hX, hXk]
  have cY : (V \ Y).card = V.card - k' := by rw [card_sdiff_of_subset hY, hYk]
  have kX : p ≤ (U \ X).card := by rw [cX]; exact s.pk
  have kY : p' ≤ (V \ Y).card := by rw [cY]; exact s'.pk
  obtain ⟨m1, v1⟩ := side_cond s hX hXk hc
  obtain ⟨m2, v2⟩ := side_cond s' hY hYk hc'
  have e1 := two_ab kX kY t ha (fun x hx => h x (mem_sdiff.mp hx).1) fun x hx => h' x (mem_sdiff.mp hx).1
  have r1 : ∑ x ∈ U \ X, c x ^ 2 ≤ q := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  have r2 : ∑ x ∈ V \ Y, c' x ^ 2 ≤ q' := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  have e2 : a * (32 * C * √(∑ x ∈ U \ X, c x ^ 2) + 8 * C * ∑ x ∈ U \ X, c x ^ 2) + a * (32 * C * √(∑ x ∈ V \ Y, c' x ^ 2) + 8 * C * ∑ x ∈ V \ Y, c' x ^ 2) ≤
      C * (a * (64 * √(q + q') + 8 * (q + q'))) := by
    calc _ ≤ a * (32 * C * √(q + q') + 8 * C * q) + a * (32 * C * √(q + q') + 8 * C * q') := by gcongr <;> linarith
      _ = _ := by ring
  have w0 : 0 ≤ vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c' :=
    add_nonneg (mul_nonneg (vfac_01 kX).1 (ss_nonneg _ _)) (mul_nonneg (vfac_01 kY).1 (ss_nonneg _ _))
  have e3 := t.gau_lip (p * mu (U \ X) c + p' * mu (V \ Y) c') (-(θ * (∑ x ∈ X, c x + ∑ x ∈ Y, c' x))) w0 (mul_nonneg hω (add_nonneg q0 q0'))
  have e4 : |p * mu (U \ X) c + p' * mu (V \ Y) c' - -(θ * (∑ x ∈ X, c x + ∑ x ∈ Y, c' x))| ≤ ϱ * |∑ x ∈ X, c x| + ϱ * |∑ x ∈ Y, c' x| := by
    rw [show p * mu (U \ X) c + p' * mu (V \ Y) c' - -(θ * (∑ x ∈ X, c x + ∑ x ∈ Y, c' x)) =
      (p * mu (U \ X) c + θ * ∑ x ∈ X, c x) + (p' * mu (V \ Y) c' + θ * ∑ x ∈ Y, c' x) by ring]
    exact (abs_add_le _ _).trans (add_le_add m1 m2)
  have e5 : |vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c' - ω * (q + q')| ≤
      |∑ x ∈ X, (c x ^ 2 - q / U.card)| + |∑ x ∈ Y, (c' x ^ 2 - q' / V.card)| + (∑ x ∈ X, c x) ^ 2 / (U.card - k : ℕ) +
        (∑ x ∈ Y, c' x) ^ 2 / (V.card - k' : ℕ) + ϱ * (q + q') := by
    rw [show vfac (U \ X) p * ss (U \ X) c + vfac (V \ Y) p' * ss (V \ Y) c' - ω * (q + q') =
      (vfac (U \ X) p * ss (U \ X) c - ω * q) + (vfac (V \ Y) p' * ss (V \ Y) c' - ω * q') by ring]
    refine (abs_add_le _ _).trans ((add_le_add v1 v2).trans_eq ?_)
    ring
  have tot := (abs_add_le _ _).trans (add_le_add (e1.trans e2) (e3.trans (add_le_add (mul_le_mul_of_nonneg_left e4 p1) (mul_le_mul_of_nonneg_left e5 p1))))
  rw [sub_add_sub_cancel] at tot
  refine tot.trans (le_of_eq ?_)
  unfold errR; rw [hXk, hYk]; ring

end Last.Comp
