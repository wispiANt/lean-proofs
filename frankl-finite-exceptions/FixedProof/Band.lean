module

public import FixedProof.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Curved

/-- A change away from the block decision can happen only in a score tail
of at least the size of the offset. This is the layer inclusion of 62(b). -/
theorem clip_bad_score {b D j Z : ℝ} {f : Prop} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hf : f ↔ j ≤ 0) (h : ¬ (accept b D (j - Z) f ↔ j ≤ 0)) :
    |j| ≤ |Z| := by
  by_cases hj : j ≤ 0
  · have hF := hf.mpr hj
    have hz : D < j - Z := by
      by_contra! hle
      exact h ⟨fun _ => hj, fun _ => ⟨hle, Or.inr hF⟩⟩
    have hZj : Z ≤ j := by linarith
    rw [abs_of_nonpos hj, abs_of_nonpos (hZj.trans hj)]
    linarith
  · have j0 := lt_of_not_ge hj
    have hF : ¬f := fun hf' => hj (hf.mp hf')
    have ha : accept b D (j - Z) f := by
      by_contra hna
      exact h ⟨fun ha => (hna ha).elim, fun hj' => (hj hj').elim⟩
    have hz := ha.2.resolve_right hF
    have hZj : j ≤ Z := by linarith only [hz, mul_nonneg hb hD]
    rw [abs_of_pos j0, abs_of_nonneg (j0.le.trans hZj)]
    exact hZj

/-- The deterministic residual bound of Lemma 62(d) on a chain on which the
score variation is at most a quarter of the clipping parameter. -/
theorem cutoff_band {b D Z₀ : ℝ} {lo hi T : ℤ} {Z : ℤ → ℝ} {f : ℤ → Prop}
    (hb : 2 ≤ b) (hD : 2 ≤ D) (hTlo : lo ≤ T) (hThi : T ≤ hi)
    (hZlo : (lo : ℝ) ≤ Z₀) (hZhi : Z₀ ≤ (hi : ℝ))
    (hscore : ∀ j : ℤ, lo < j → j ≤ hi → |Z j - Z₀| ≤ D / 4)
    (cutoff : ∀ j : ℤ, lo < j → j ≤ hi →
      (j ≤ T ↔ accept b D ((j : ℝ) - Z j) (f j))) :
    |(T : ℝ) - Z₀| ≤ 3 * b * D := by
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hbD := mul_le_mul_of_nonneg_right hb hD0
  apply abs_le.mpr
  constructor
  · rcases lt_or_eq_of_le hThi with h | h
    · have jlo : lo < T + 1 := by omega
      have jhi : T + 1 ≤ hi := by omega
      have no : ¬accept b D (((T + 1 : ℤ) : ℝ) - Z (T + 1)) (f (T + 1)) := by
        intro h
        have := (cutoff (T + 1) jlo jhi).mpr h
        omega
      have val : -(2 * b * D) ≤ (((T + 1 : ℤ) : ℝ) - Z (T + 1)) := by
        by_contra! h
        apply no
        refine ⟨?_, Or.inl ?_⟩
        · linarith only [h, hbD, hD]
        · linarith only [h]
      push_cast at val
      have lower := (abs_le.mp (hscore (T + 1) jlo jhi)).1
      linarith only [lower, val, hbD, hD]
    · rw [h]
      linarith only [hZhi, hbD, hD]
  · rcases lt_or_eq_of_le hTlo with h | h
    · have val := ((cutoff T h hThi).mp le_rfl).1
      have upper := (abs_le.mp (hscore T h hThi)).2
      linarith only [val, upper, hbD, hD]
    · rw [← h]
      linarith only [hZlo, hbD, hD]

/-- Truncating the original cutoff to a smaller clip costs at most its
fourth moment divided by the square of the new positive clip length. -/
theorem clip_transfer_sq {b L T : ℝ} (hb : 1 ≤ b) (hL : 0 < L) :
    (T - max (-b * L) (min L T)) ^ 2 ≤ |T| ^ 4 / L ^ 2 := by
  have bL : L ≤ b * L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hL.le
  have outside {U : ℝ} (hU : |T - U| ≤ |T|) (hT : L ≤ |T|) :
      (T - U) ^ 2 ≤ |T| ^ 4 / L ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hU 2
    rw [sq_abs] at h1
    refine h1.trans ?_
    rw [le_div_iff₀ (sq_pos_of_pos hL)]
    calc
      |T| ^ 2 * L ^ 2 ≤ |T| ^ 2 * |T| ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hT 2) (sq_nonneg _)
      _ = |T| ^ 4 := by ring
  rcases le_or_gt T L with h | h
  · rw [min_eq_right h]
    rcases le_or_gt (-b * L) T with inClip | below
    · rw [max_eq_right inClip, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      positivity
    · rw [max_eq_left below.le]
      have T0 : T ≤ 0 := by linarith only [below, bL, hL]
      apply outside
      · rw [abs_of_nonpos (by linarith only [below] : T - -b * L ≤ 0), abs_of_nonpos T0]
        linarith only [bL, hL]
      · rw [abs_of_nonpos T0]
        linarith only [below, bL]
  · rw [min_eq_left h.le, max_eq_right (by linarith only [bL, hL])]
    have T0 : 0 ≤ T := by linarith
    apply outside
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le), abs_of_nonneg T0]
      linarith
    · simpa only [abs_of_nonneg T0] using h.le

/-- Outside the score-variation margin, a layer crossed by the difference
between the cutoff and the central score contributes to the weighted defect
of the original family. The two cases record the direction of its defect. -/
theorem r62_layer_defect {b D j Z Z₀ U ell : ℝ} {f : Prop}
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hell : 0 ≤ ell) (hU : 0 ≤ U)
    (variation : |Z - Z₀| ≤ U)
    (far : 2 * (U + ell + 1) ≤ |j - Z₀|)
    (crossed : ¬ (accept b D (j - Z) f ↔ j ≤ Z₀)) :
    (f ∧ Z - j + ell ≤ -|j - Z₀| / 2) ∨
    (¬ f ∧ |j - Z₀| / 2 ≤ Z - j + ell) := by
  obtain ⟨lower, upper⟩ := abs_le.mp variation
  by_cases hj : j ≤ Z₀
  · rw [abs_of_nonpos (sub_nonpos.mpr hj)] at far ⊢
    have hz : j - Z < 0 := by linarith only [far, lower, hU, hell]
    have absent : ¬ accept b D (j - Z) f := fun a =>
      crossed ⟨fun _ => hj, fun _ => a⟩
    refine Or.inr ⟨fun hf => absent ⟨hz.le.trans hD, Or.inr hf⟩, ?_⟩
    linarith only [far, lower, hell]
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hj))] at far ⊢
    have hz : 0 < j - Z := by linarith only [far, upper, hU, hell]
    have present : accept b D (j - Z) f := by
      by_contra no
      exact crossed ⟨fun a => (no a).elim, fun j' => (hj j').elim⟩
    refine Or.inl ⟨present.2.resolve_left ?_, ?_⟩
    · linarith only [hz, mul_nonneg hb hD]
    · linarith only [far, upper]

end Curved
