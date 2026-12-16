module

public import EK.Trig
public import EK.LocalSpec

@[expose] public section


open Finset EMC EMC.Spec EK.LocalSpec Real
noncomputable section
namespace EK.Trig

def phase (x : ℝ) : ℂ := Complex.exp (↑(2*π*x) * Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_re (x : ℝ) : (phase x).re = cos (2*π*x) :=
  Complex.exp_ofReal_mul_I_re _

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_one : phase 1 = 1 := by
  simp [phase]

lemma phase_lin {α : Type*} (c : α → ℝ) (X : Finset α) :
    phase (lin c X) = ∏ i ∈ X, phase (c i) := by
  unfold phase lin
  rw [mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

lemma rotated_re {X : Finset α} (hg : G X = 0 ∨ G X = 1) :
    (phase (z k G) * ∏ i ∈ X, phase (coeff k G i)).re =
    cos (2*π*V k G X) := by
  have he : z k G + lin (coeff k G) X = G X + -V k G X := by
    unfold V z
    ring
  have h : phase (G X) = 1 := by
    rcases hg with e|e
    · simp [e, phase]
    · rw [e, phase_one]
  rw [← phase_lin, ← phase_add, he, phase_add, h, one_mul, phase_re, mul_neg, cos_neg]

lemma cosine_avg (hk : k ≤ Fintype.card α) {m : ℝ}
    (hm : ω k G ≤ m) (hu : 40*m ≤ 9) :
    T (40*m) ≤ avg (layer k univ) (fun X => cos (2*π*V k G X)) := by
  have hn : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rwa [card_univ])
  have h : (2*π)^2 * ω k G ≤ 40*m := by
    have hp : (2*π)^2 ≤ 40 := by
      nlinarith [pi_pos, pi_lt_d2]
    exact mul_le_mul hp hm (Spec.nonneg _ _) (by norm_num)
  have s := mul_nonneg_of_nonpos_of_nonpos (slope_neg (40*m)) (sub_nonpos.mpr h)
  refine le_trans ?_ (avg_mono fun X (_ : X ∈ layer k univ) => tangent hu (2*π*V k G X))
  simp only [mul_pow, avg_add, avg_mul_left, avg_sub, avg_const hn]
  simp only [ω, dot, ← sq, mul_pow] at s
  exact le_add_of_nonneg_right s

/-- Rotate the slice average by its constant term. Since the indicator is
integer-valued, the resulting real part sees only the residual. -/
theorem phase_lower (hk : k ≤ Fintype.card α)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    {m : ℝ} (hm : ω k G ≤ m) (hu : 40*m ≤ 9) :
    T (40*m) ≤ ‖(∑ X ∈ powersetCard k univ, ∏ i ∈ X, phase (coeff k G i)) /
      ((Fintype.card α).choose k : ℂ)‖ := by
  let a := (∑ X ∈ powersetCard k univ, ∏ i ∈ X, phase (coeff k G i)) /
    ((Fintype.card α).choose k : ℂ)
  have h := Complex.re_le_norm (phase (z k G) * a)
  rw [norm_mul, phase_norm, one_mul] at h
  refine (cosine_avg hk hm hu).trans (le_trans (le_of_eq ?_) h)
  unfold a
  rw [← mul_div_assoc, mul_sum, Complex.div_natCast_re, Complex.re_sum,
    avg, layer, card_powersetCard, card_univ]
  congr 1
  exact sum_congr rfl fun X hx => (rotated_re (k := k) (hg X hx)).symm

end EK.Trig
