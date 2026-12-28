module

public import FixedProof.Compose.Gauss
public import FixedProof.Scores.SplitA
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Last.Sc

private theorem gaussian_poly_bound {lo k : ℝ} (hl : 0 < lo) (hlk : lo ≤ k) (n : ℕ) (x : ℝ) :
    |x| ^ n * Real.exp (-k * x ^ 2) ≤ Comp.kd n lo := by
  have he : Real.exp (-k * x ^ 2) ≤ Real.exp (-lo * x ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlk) (sq_nonneg x))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have h0 : |x| ^ n ≤ (1 + |x|) ^ n := by gcongr; linarith
  have h1 := Comp.decay hl n |x| (abs_nonneg x)
  rw [sq_abs] at h1
  have h2 : 0 ≤ Comp.kd n lo := by unfold Comp.kd; positivity
  exact (mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le).trans
    (h1.trans (div_le_self h2 (by nlinarith [sq_nonneg |x|])))

/-- A scalar Gaussian meets the bounded-derivative conditions of Lemma 43(a). -/
theorem gaussian_tame_uniform {lo hi : ℝ} (hl : 0 < lo) (hlh : lo ≤ hi) :
    ∃ B₁ B₂ B₃ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      ∀ {k}, lo ≤ k → k ≤ hi →
        ∃ g1 g2, Tame (fun x => Real.exp (-k * x ^ 2)) g1 g2 B₁ B₂ B₃ := by
  have hh := hl.trans_le hlh
  have kd0 (n : ℕ) : 0 ≤ Comp.kd n lo := by unfold Comp.kd; positivity
  have kd1 := kd0 1
  have kd2 := kd0 2
  have kd3 := kd0 3
  refine ⟨2 * hi * Comp.kd 1 lo, 4 * hi ^ 2 * Comp.kd 2 lo + 2 * hi,
    12 * hi ^ 2 * Comp.kd 1 lo + 8 * hi ^ 3 * Comp.kd 3 lo,
    by positivity, by positivity, by positivity, ?_⟩
  intro k hlk hkh
  have hk := hl.trans_le hlk
  let g := fun x : ℝ => Real.exp (-k * x ^ 2)
  let g1 := fun x : ℝ => (-2 * k * x) * g x
  let g2 := fun x : ℝ => (4 * k ^ 2 * x ^ 2 - 2 * k) * g x
  let g3 := fun x : ℝ => (12 * k ^ 2 * x - 8 * k ^ 3 * x ^ 3) * g x
  have dsq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := (hasDerivAt_id x).pow 2
    change HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1) x at h
    norm_num at h ⊢
    exact h
  have d0 (x : ℝ) : HasDerivAt g (g1 x) x := by
    have h : HasDerivAt g (g x * (-k * (2 * x))) x := ((dsq x).const_mul (-k)).exp
    exact h.congr_deriv (by dsimp [g1]; ring)
  have d1 (x : ℝ) : HasDerivAt g1 (g2 x) x := by
    have hx : HasDerivAt (fun y : ℝ => -2 * k * y) (-2 * k) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-2 * k)
    have h : HasDerivAt g1 (-2 * k * g x + -2 * k * x * g1 x) x := hx.mul (d0 x)
    exact h.congr_deriv (by dsimp [g1,g2]; ring)
  have d2 (x : ℝ) : HasDerivAt g2 (g3 x) x := by
    have h : HasDerivAt g2 (4 * k ^ 2 * (2 * x) * g x +
        (4 * k ^ 2 * x ^ 2 - 2 * k) * g1 x) x :=
      (((dsq x).const_mul (4 * k ^ 2)).sub_const (2 * k)).mul (d0 x)
    exact h.congr_deriv (by dsimp [g1,g3]; ring)
  have triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have g0 (x : ℝ) : 0 < g x := Real.exp_pos _
  have gB (x : ℝ) : g x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _))
  refine ⟨g1, g2, d0, d1, ?_, ?_, ?_⟩
  · intro x
    dsimp only [g1]
    rw [abs_mul, abs_mul, abs_of_pos (g0 x), show |-2 * k| = 2 * k by
      rw [show -2 * k = -(2 * k) by ring, abs_neg, abs_of_nonneg (by positivity)]]
    rw [mul_assoc]
    have hx : |x| * g x ≤ Comp.kd 1 lo := by
      simpa only [pow_one, g] using gaussian_poly_bound hl hlk 1 x
    gcongr
  · intro x
    have hx := gaussian_poly_bound hl hlk 2 x
    have h := triangle (4 * k ^ 2 * x ^ 2) (2 * k)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * k ^ 2 * x ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 2 * k)] at h
    dsimp only [g2]
    rw [abs_mul, abs_of_pos (g0 x)]
    calc
      _ ≤ (4 * k ^ 2 * x ^ 2 + 2 * k) * g x := mul_le_mul_of_nonneg_right h (g0 x).le
      _ = 4 * k ^ 2 * (|x| ^ 2 * g x) + 2 * k * g x := by rw [sq_abs]; ring
      _ ≤ 4 * hi ^ 2 * Comp.kd 2 lo + 2 * hi * 1 := by
        have hx' : |x| ^ 2 * g x ≤ Comp.kd 2 lo := hx
        have hb := gB x
        gcongr
      _ = _ := by ring
  · intro x y
    refine (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (d2 z).hasDerivWithinAt) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)).trans_eq
        (by rw [Real.norm_eq_abs]) |> fun h => by simpa only [Real.norm_eq_abs] using h
    rw [Real.norm_eq_abs]
    have hz₁ : |z| * g z ≤ Comp.kd 1 lo := by
      simpa only [pow_one, g] using gaussian_poly_bound hl hlk 1 z
    have hz₃ : |z| ^ 3 * g z ≤ Comp.kd 3 lo := gaussian_poly_bound hl hlk 3 z
    dsimp only [g3]
    rw [abs_mul, abs_of_pos (g0 z)]
    calc
      _ ≤ (|12 * k ^ 2 * z| + |8 * k ^ 3 * z ^ 3|) * g z :=
        mul_le_mul_of_nonneg_right (triangle _ _) (g0 z).le
      _ = 12 * k ^ 2 * (|z| * g z) + 8 * k ^ 3 * (|z| ^ 3 * g z) := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hk.le,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        ring
      _ ≤ _ := by gcongr

end Last.Sc
