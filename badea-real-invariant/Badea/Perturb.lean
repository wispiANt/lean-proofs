module

public import Badea.Realize
public import Badea.Chain

@[expose] public section

open IspMinimal Polynomial Filter Topology
namespace Badea

private theorem near_tests {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V →L[ℝ] V) (hf : Continuous f) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖f a - f 0‖ < δ := by
  have hc : Continuous (fun a => ‖f a - f 0‖) := (hf.sub continuous_const).norm
  exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by simpa using h))

private theorem near_unit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V →L[ℝ] V) (hf : Continuous f) (h : ‖f 0‖ < 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖f a‖ < 1 :=
  (hf.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- The factor 1+i avoids a square-root normalization of the phase.
The compensating real monomial has coefficient 1/(2a²). -/
theorem perturb {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (G : Geometry K)
    (t : K →L[ℂ] K) (R Y : K →L[ℂ] K) (q : ℕ)
    (h : ∀ z : ℂ, z ≠ 0 → IsBlock (t + z • R) (q * (d+1)) ∧
      (t + z • R)^q = z • Y)
    (ht : ‖realize G t‖ < 1)
    (F : Finset ℂ[X]) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : K →L[ℂ] K, IsBlock s (q * (d+1)) ∧ ‖realize G s‖ < 1 ∧
      (∀ p ∈ F, ‖realize G (aeval s p) - realize G (aeval t p)‖ < δ) ∧
      ∃ a : ℝ, 0 < a ∧ s ^ q = ((a : ℂ) * (1 + Complex.I)) • Y ∧
        (2 * a^2)⁻¹ • (realize G s) ^ (2*q) = realize G (Complex.I • Y^2) := by
  let Z := fun a : ℝ => (a : ℂ) * (1 + Complex.I)
  let S := fun a => t + Z a • R
  have hs : Continuous S := by unfold S Z; fun_prop
  have hg : Continuous (realize G) :=
    (realize G).toLinearMap.continuous_of_finiteDimensional
  have hs0 : S 0 = t := by unfold S; rw [show Z 0 = 0 by simp [Z], zero_smul, add_zero]
  have hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖realize G (S a)‖ < 1 := by
    have h0 : ‖realize G (S 0)‖ < 1 := by rwa [hs0]
    exact near_unit (fun a => realize G (S a)) (hg.comp hs) h0
  have hf : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ F,
      ‖realize G (aeval (S a) p) - realize G (aeval t p)‖ < δ := by
    rw [Filter.eventually_all_finset]
    intro p _
    have hh : Continuous (fun a => realize G (aeval (S a) p)) := hg.comp (p.continuous_aeval.comp hs)
    simpa only [hs0] using near_tests _ hh hδ
  obtain ⟨a,ha,hb',hf'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hb.and hf)).exists
  change 0 < a at ha
  have hn : Z a ≠ 0 := mul_ne_zero (by exact_mod_cast ha.ne') (by
    intro he; have := congrArg Complex.re he; simp at this)
  obtain ⟨hc,hpow⟩ := h (Z a) hn
  refine ⟨S a,hc,hb',hf',a,ha,hpow,?_⟩
  have hz : Z a ^ 2 = (↑(2 * a^2 : ℝ) : ℂ) * Complex.I := by
    unfold Z
    push_cast
    rw [mul_pow, add_sq, Complex.I_sq]
    ring
  rw [← map_pow, Nat.mul_comm 2 q, pow_mul, hpow, _root_.smul_pow, hz, mul_smul,
    Complex.coe_smul, map_smul, inv_smul_smul₀ (by positivity : 2 * a^2 ≠ 0)]

end Badea
