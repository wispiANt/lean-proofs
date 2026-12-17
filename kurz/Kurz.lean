module

public import Kurz.Growth
public import Kurz.Moment
public import Kurz.One
public import Kurz.Walsh
public import Kurz.Energy
public import Kurz.Exhaustion
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section
namespace Kurz
open Filter

/-- The binary simplex case works even below all asymptotic thresholds. -/
theorem simplex (r : ℕ) : Universal r 1 := by
  intro V _ _ _ S h0 hc hv
  let _ : Fintype (Dual V) := @Fintype.ofFinite _ finiteDual
  exact one_split orth ⟨by decide,h0,hc,hv⟩

private theorem large_scale (a : ℝ) : ∀ᶠ r in atTop, a ≤ (scale r : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop n] with r hr
  apply hn.le.trans
  exact_mod_cast hr.trans ((Nat.le_succ r).trans (Nat.lt_two_pow_self (n := r+1)).le)

/-- Each positive multiplicity works from a threshold depending on it alone.
The ambient space is quantified inside Universal, after the threshold. -/
theorem eventual_splitting (d : ℕ) (hd : 0 < d) :
    ∀ᶠ r in atTop, Universal r d := by
  obtain ⟨b,hb,hdense⟩ := densityBound d hd
  obtain ⟨e,he,he'⟩ := exists_between
    (show (0:ℝ) < min (b/4) (1/(1000 * (d:ℝ)^3)) by positivity)
  obtain ⟨ha,hc⟩ := lt_min_iff.mp he'
  have he₁ : 4 * e < b := by linarith
  have he₂ : 1000 * e * (d:ℝ)^3 < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < 1000 * (d:ℝ)^3)).mp hc]
  obtain ⟨L,hL⟩ := refinementBound d hd b e hb he
  filter_upwards [large_scale (8*d), large_scale ((d:ℝ)^2 / e),
    large_scale ((d:ℝ) * 2^L / (e*b))] with r hm hneg hs
  have hm' : 8*d ≤ scale r := by exact_mod_cast hm
  have hd' : d ≤ scale r := by omega
  have hneg' : (d:ℝ)^2 / scale r ≤ e := by
    apply (div_le_iff₀ (by unfold scale; positivity : (0:ℝ) < scale r)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hneg
  have hs' : (d:ℝ) * 2^L ≤ e * (b * scale r) := by
    rw [← mul_assoc, mul_comm (e*b)]
    exact (div_le_iff₀ (by positivity)).mp hs
  intro V _ _ _ S h0 hcard hv
  let _ : Fintype (Dual V) := @Fintype.ofFinite _ finiteDual
  have hi : Input S r d := ⟨hd,h0,hcard,hv⟩
  have hspec := spectral orth hi hd'
  exact finish hi b e he he₁ he₂ hm' (hdense V S r hi hd' orth hspec)
    (hL V S r hi orth hspec hneg' hs') (kernel_moment orth hspec) (residual_exact orth hspec)
end Kurz
