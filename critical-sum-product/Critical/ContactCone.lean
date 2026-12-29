module
public import Critical.Terminal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

theorem extract_limit {ν : Measure Ω} {f : ℕ → Ω → ℝ} (hi : ∀ k, Integrable (f k) ν)
    (hs : ∀ k x, 0 ≤ f k x) (h : Tendsto (fun k => ∫ x, f k x ∂ν) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂ν, Tendsto (fun k => f (n k) x) atTop (𝓝 0) := by
  suffices w : TendstoInMeasure ν f atTop (fun _ => (0:ℝ)) from w.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have e (k) : eLpNorm (f k - fun _ => (0:ℝ)) 1 ν = ENNReal.ofReal (∫ x, f k x ∂ν) := by
    rw [show (fun _ : Ω => (0:ℝ)) = 0 by rfl,sub_zero,
      eLpNorm_one_eq_lintegral_eNorm (hi k).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hs k))]
    simp only [← ofReal_norm,Real.norm_of_nonneg (hs k _)]
  simp_rw [e]
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h

theorem trimmed (hp : Parameters p) (h : Admissible p t P) :
    ∃ (n : ℕ → ℕ) (Y : ∀ k, Cells r (n k)), StrictMono n ∧
      (∀ k, Y k ∈ Set.Icc 0 1) ∧ (∀ k, tests p t (Y k)) ∧
      ∀ i, ∀ᵐ x ∂law (p i), Tendsto (fun k => Y k i (pref (n k) x)) atTop (𝓝 (terminal p P i x)) := by
  let b : Fin r := ⟨0,by have := hp.rows; omega⟩
  choose Z z _ g l u v using fun k => trim_one hp h k b
  let f := fun k x => process P b k x - Z k b (pref k x)
  have m (k) : Integrable (fun x => Z k b (pref k x)) (law (p b)) :=
    (continuous_pref (Z k b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a (k) : Integrable (f k) (law (p b)) := (process_int _ _ _ _).sub (m k)
  have w (k x) : 0 ≤ f k x := sub_nonneg.mpr (l k b _)
  have y : Tendsto (fun k => ∫ x, f k x ∂law (p b)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg (w k)) (fun k => ?_) (window_limit (hp.omit b) (r-1))
    unfold f
    rw [integral_sub (process_int _ _ _ _) (m k)]
    unfold process
    rw [integral_pref (hp.valid b),integral_pref (hp.valid b)]
    exact u k b
  obtain ⟨n,c,d⟩ := extract_limit a w y
  refine ⟨n,fun k => Z (n k),c,fun _ => z _,fun _ => g _,fun i => ?_⟩
  by_cases e : i=b
  · subst i
    filter_upwards [terminal_ae hp h b,d] with x hx dx
    have j := (hx.comp c.tendsto_atTop).sub dx
    simpa only [Function.comp_def,f,sub_sub_cancel,sub_zero] using j
  filter_upwards [terminal_ae hp h i] with x hx
  simp_rw [v _ i e]
  exact hx.comp c.tendsto_atTop

def Covers (t : ℕ) (x : Fin r → Ω) :=
  ∀ k : ℕ, k-(univ.biUnion fun i => pref k (x i)).card < t

theorem cone_ae (hp : Parameters p) (h : Admissible p t P) (ν : Measure (Fin r → Ω))
    (w : ∀ i, ν.map (fun x => x i) ≪ law (p i)) :
    ∀ᵐ x ∂ν, Covers t x → Cone p (fun i => terminal p P i (x i)) := by
  obtain ⟨n,Y,_,_,u,a⟩ := trimmed hp h
  have f (i) : ∀ᵐ x ∂ν, Tendsto (fun k => Y k i (pref (n k) (x i))) atTop
      (𝓝 (terminal p P i (x i))) :=
    ae_of_ae_map (measurable_pi_apply i).aemeasurable ((w i).ae_le (a i))
  filter_upwards [ae_all_iff.mpr f] with x hx
  intro b c d
  obtain ⟨k,g⟩ := (eventually_all.mpr fun i => (hx i).eventually (lt_mem_nhds (d i))).exists
  exact u k _ (b _) c g
end Critical.Contact
