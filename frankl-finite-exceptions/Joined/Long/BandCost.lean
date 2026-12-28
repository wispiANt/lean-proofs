module

public import Joined.Window.TrialCost

@[expose] public section

/-! §33.6. Precision cost of a wrong decision on a band of ranks.

If on every rank of a band a fixed proportion of the rows is decided against
the sign of its residual, at distance at least `w` from zero, the clipped loss of
(20.1) is at least the product of the band length, the proportion, the atom
and `w / P`. -/

open Finset

namespace Window

/-- The clipped integrand of (20.1). -/
noncomputable def precisionLoss {a : Parameters} (b : Split a) (D : Family a.n)
    (q : PrecisionScore a.n) (A : ℝ) (X : Row a.n) : ℝ :=
  if |q.normalized b X| ≤ A then
    |q.normalized b X| * |familyTest D X - (if 0 ≤ q.normalized b X then 1 else 0)|
  else 0

theorem precisionLoss_nonneg {a : Parameters} (b : Split a) (D : Family a.n)
    (q : PrecisionScore a.n) (A : ℝ) (X : Row a.n) : 0 ≤ precisionLoss b D q A X := by
  unfold precisionLoss
  split <;> positivity

theorem precisionLoss_rejected {a : Parameters} {b : Split a} {D : Family a.n}
    {q : PrecisionScore a.n} {A w : ℝ} {X : Row a.n} (hP : 0 < b.P) (hw : 0 ≤ w)
    (hX : X ∉ D) (h₁ : w ≤ q.residual b X) (h₂ : q.residual b X ≤ A * b.P) :
    w / b.P ≤ precisionLoss b D q A X := by
  have hV : 0 ≤ q.normalized b X := div_nonneg (hw.trans h₁) hP.le
  have hA : q.normalized b X ≤ A := (div_le_iff₀ hP).mpr h₂
  unfold precisionLoss
  simp only [abs_of_nonneg hV, ite_eq_left hA, ite_eq_left hV, familyTest, ite_eq_right hX,
    zero_sub, abs_neg, abs_one, mul_one]
  exact div_le_div_of_nonneg_right h₁ hP.le

theorem precisionLoss_accepted {a : Parameters} {b : Split a} {D : Family a.n}
    {q : PrecisionScore a.n} {A w : ℝ} {X : Row a.n} (hP : 0 < b.P) (hw : 0 < w)
    (hX : X ∈ D) (h₁ : q.residual b X ≤ -w) (h₂ : -(A * b.P) ≤ q.residual b X) :
    w / b.P ≤ precisionLoss b D q A X := by
  have hV : q.normalized b X < 0 := div_neg_of_neg_of_pos (by linarith) hP
  have hA : |q.normalized b X| ≤ A := by
    rw [abs_of_neg hV]
    unfold PrecisionScore.normalized
    rw [← neg_div]
    exact (div_le_iff₀ hP).mpr (by linarith)
  unfold precisionLoss
  simp only [ite_eq_left hA, ite_eq_right (not_le.mpr hV), familyTest, ite_eq_left hX,
    sub_zero, abs_one, mul_one]
  rw [abs_of_neg hV]
  unfold PrecisionScore.normalized
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hP.le

/-- The band estimate. The ranks may belong to a split different from the one
that defines the loss. -/
theorem band_cost {a : Parameters} (b b' : Split a) (D : Family a.n) (q : PrecisionScore a.n)
    {A w mass atom : ℝ} (L : Finset ℕ) (event : Row a.n → Prop) [DecidablePred event]
    (hS : 0 < (slice a.n a.d).card) (hP : 0 < b.P) (hw : 0 ≤ w) (hmass : 0 ≤ mass)
    (hAtom : ∀ l ∈ L, atom ≤ b'.W (-(l : ℤ)))
    (hMass : ∀ l ∈ L, mass * (b'.rank (-(l : ℤ))).card ≤
      ((b'.rank (-(l : ℤ))).filter event).card)
    (hCost : ∀ l ∈ L, ∀ X ∈ (b'.rank (-(l : ℤ))).filter event,
      w / b.P ≤ precisionLoss b D q A X) :
    (L.card : ℝ) * mass * atom * (w / b.P) ≤
      expectation (slice a.n a.d) (precisionLoss b D q A) := by
  classical
  let J := L.image fun l : ℕ => -(l : ℤ)
  have hJ : J.card = L.card := card_image_of_injective _ fun x y h => by simpa using h
  rw [← hJ]
  apply strip_mass_bound_of_propagation b' J _ (fun _ X => event X) hmass (by positivity) hS
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact hAtom l hl
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    convert hMass l hl
  · intro j hj X hX
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact hCost l hl X (by convert hX)
  · exact fun X _ => precisionLoss_nonneg b D q A X

/-- Chebyshev on a finite set of rows. -/
theorem card_large_le {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) {R τ : ℝ} (hR : 0 < R)
    (h : ∑ X ∈ S, (f X)^2 ≤ S.card * (τ * R^2)) :
    ((S.filter fun X => R < |f X|).card : ℝ) ≤ τ * S.card := by
  have hs : ((S.filter fun X => R < |f X|).card : ℝ) * R^2 ≤ ∑ X ∈ S, (f X)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun X hX => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    have := pow_le_pow_left₀ hR.le (mem_filter.mp hX).2.le 2
    rwa [sq_abs] at this
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hR)).mp (hs.trans (h.trans_eq (by ring)))

end Window
