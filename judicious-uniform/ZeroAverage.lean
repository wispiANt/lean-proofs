module

public import TailBlock
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
noncomputable section
namespace AllColours

def Q (r : ℕ) (s : ℝ) := 1-s/r
def D (r : ℕ) (t s : ℝ) := 1+(t-1)*Q r s ^ r
def V₀ (r : ℕ) (t u : ℝ) := t / D r t u * Q r u
def den (r : ℕ) (t s : ℝ) :=
  (r:ℝ)*(t+s/r)/D r t s - ((r:ℝ)-1)*Q r s
/-- On the right tail g=T and h'=1. The argument m is m_* at s. -/
def X₀ (r : ℕ) (t s m : ℝ) :=
  ((1+t)/(Q r s*m)) / ((t/D r t s)*Q r s)

lemma tail_point {L r : ℕ} {C : ℝ} (block : Strip L C) (hr : L ≤ r) (hr4 : 4 ≤ r) {s u t m : ℝ} (hs : 5/2 ≤ s)
    (hu : s ≤ u) (hur : u < r) (ht : 4/3 ≤ t) (ht' : t ≤ 2)
    (hm : den r t s ≤ Q r s * m) :
    X₀ r t s m * V₀ r t u ≤ C := by
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have tp : 0 < t := by linarith
  have qs : 0 < Q r s := sub_pos.mpr ((div_lt_one rp).mpr (hu.trans_lt hur))
  have qu : 0 < Q r u := sub_pos.mpr ((div_lt_one rp).mpr hur)
  have weak : Q r s ≤ 1 := sub_le_self _ (div_nonneg (by linarith) rp.le)
  have mono : Q r u ≤ Q r s := sub_le_sub_left (div_le_div_of_nonneg_right hu rp.le) _
  have tp' : 0 ≤ t-1 := by linarith
  have ds : 0 < D r t s := by unfold D; positivity
  have du : 1 ≤ D r t u := le_add_of_nonneg_right (by positivity)
  have ds' : D r t s ≤ t := by
    unfold D
    linarith [mul_le_of_le_one_right tp' (pow_le_one₀ qs.le weak (n := r))]
  have pos : 0 < den r t s := by
    unfold den
    apply sub_pos.mpr
    rw [lt_div_iff₀ ds]
    have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have k := mul_le_mul (mul_le_of_le_one_right (sub_nonneg.mpr h) weak)
      ds' ds.le (sub_nonneg.mpr h)
    nlinarith [mul_pos rp (div_pos (show 0 < s by linarith) rp)]
  have mp := pos.trans_le hm
  have v : V₀ r t u ≤ t * Q r s :=
    mul_le_mul (div_le_self tp.le du) mono qu.le tp.le
  calc
    _ ≤ X₀ r t s m * (t * Q r s) := by
      apply mul_le_mul_of_nonneg_left v
      unfold X₀
      positivity
    _ = (1+t)*D r t s / (Q r s*m) := by
      unfold X₀
      field_simp
    _ ≤ (1+t)*D r t s / den r t s := div_le_div_of_nonneg_left (by positivity) pos hm
    _ ≤ _ := block hr hs (hu.trans_lt hur) ht ht'

/-- The measure can already include the density and interval restriction.
    The terminal argument u is fixed across the entire integral. -/
theorem tail_average {L r : ℕ} {C : ℝ} (block : Strip L C) (hr : L ≤ r) (hr4 : 4 ≤ r) {u t : ℝ} (hur : u < r)
    (ht : 4/3 ≤ t) (ht' : t ≤ 2) (hc : 0 ≤ C) (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ → ℝ)
    (h : ∀ᵐ s ∂μ, 5/2 ≤ s ∧ s ≤ u ∧ den r t s ≤ Q r s * m s)
    (hi : Integrable (fun s => X₀ r t s (m s) * V₀ r t u) μ) :
    (∫ s, X₀ r t s (m s) * V₀ r t u ∂μ) / μ.real Set.univ ≤ C := by
  have aux := integral_mono_ae hi (integrable_const C)
    (h.mono fun s hs => tail_point block hr hr4 hs.1 hs.2.1 hur ht ht' hs.2.2)
  rw [integral_const, smul_eq_mul, mul_comm] at aux
  rcases (measureReal_nonneg (μ := μ) (s := Set.univ)).eq_or_lt with hz | hp
  · rw [← hz,div_zero]; exact hc
  exact (div_le_iff₀ hp).mpr aux

end AllColours
