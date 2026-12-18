module
public import Krivine.Cauchy

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries Filter Topology

variable {ι : Type} {s : Finset ι} {p t : ι → ℝ}

theorem jet_sum (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 ∧
    jet (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, jet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨analyticAt_const, ?_⟩
    rw [Probe.same analyticAt_const, TauCeti.taylorSeries_const, map_zero]
  | insert i s hi ih =>
    have ha := hf i (Finset.mem_insert_self _ _)
    obtain ⟨hb,he⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun z => ∑ j ∈ insert i s, f j z) = f i + (fun z => ∑ j ∈ s, f j z)
      from funext fun _ => Finset.sum_insert hi]
    refine ⟨ha.add hb, ?_⟩
    rw [Probe.same (ha.add hb), TauCeti.taylorSeries_add ha hb, Finset.sum_insert hi,
      ← he, Probe.same ha, Probe.same hb]

theorem jet_weight (r : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jet (fun w => r * f w) = r • jet f := by
  change jet ((fun _ => r) * f) = _
  rw [jet_mul analyticAt_const hf, Probe.same analyticAt_const, TauCeti.taylorSeries_const,
    smul_eq_C_mul]

theorem slope_identity (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) :
    jet (slope s p t) = derivative (subst (jet Complex.sin) (mixture s p t)) := by
  have hD (i) (hi : i ∈ s) : AnalyticAt ℂ (Disk.D (t i)) 0 :=
    Disk.analyticAt_D (ht i hi) (by simp [Real.pi_pos])
  have h := jet_sum s (fun i w => (p i : ℂ) * Disk.D (t i) w)
    (fun i hi => analyticAt_const.mul (hD i hi))
  unfold slope
  change jet (fun w => ∑ i ∈ s, (p i : ℂ) * Disk.D (t i) w) = _
  rw [h.2, mixture, ← coe_substAlgHom sin_subst, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [jet_weight _ (hD i hi), coe_substAlgHom, subst_smul sin_subst, Derivation.map_smul, jet_slope_atom]
  rfl

theorem mixture_const : constantCoeff (mixture s p t) = 0 := by
  simp [mixture, atom_const, PowerSeries.smul_eq_C_mul]

theorem primitive_identity (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1)
    {G : ℂ → ℂ} (h0 : G 0 = 0) (hd : ∀ᶠ w in 𝓝 0, HasDerivAt G (slope s p t w) w) :
    jet G = subst (jet Complex.sin) (mixture s p t) := by
  apply eq_of_derivative
  · rw [jet_deriv, ← slope_identity ht]
    exact jet_congr (hd.mono fun _ hw => hw.deriv)
  · rw [jet_zero, h0, sin_subst_const, mixture_const]

end Krivine
