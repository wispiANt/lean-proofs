module
public import Critical.Process
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

def terminal (p : Fin r → ℝ) (P : Data r) (i : Fin r) (x : Ω) : ℝ :=
  max 0 (min 1 (heads.limitProcess (process P i) (law (p i)) x))

theorem terminal_mem (p : Fin r → ℝ) (P : Data r) (i) (x) :
    terminal p P i x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem terminal_meas (p : Fin r → ℝ) (P : Data r) (i) : Measurable (terminal p P i) := by
  have w : Measurable (heads.limitProcess (process P i) (law (p i))) :=
    Filtration.stronglyMeasurable_limit_process'.measurable
  unfold terminal
  fun_prop

theorem terminal_int (p : Fin r → ℝ) (P : Data r) (i) :
    Integrable (terminal p P i) (law (p i)) :=
  (integrable_const (1:ℝ)).mono' (terminal_meas p P i).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (terminal_mem p P i x).1]; exact (terminal_mem p P i x).2)

theorem process_mem (h : Admissible p t P) (i k x) :
    process P i k x ∈ Set.Icc (0:ℝ) 1 := ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩

theorem terminal_ae (hp : Parameters p) (h : Admissible p t P) (i) :
    ∀ᵐ x ∂law (p i), Tendsto (fun k => process P i k x) atTop (𝓝 (terminal p P i x)) := by
  have b : (⨆ k, eLpNorm (process P i k) 1 (law (p i))) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (by exact ENNReal.one_lt_top)
    have a := eLpNorm_le_of_ae_bound (p := 1) (process_int P i k (p i)).aestronglyMeasurable
      (C := 1) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (process_mem h i k x).1]; exact (process_mem h i k x).2)
    simpa using a
  filter_upwards [(martingale hp h.law i).submartingale.ae_tendsto_limitProcess b] with x hx
  have u := isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun k => process_mem h i k x)
  rwa [terminal,min_eq_right u.2,max_eq_right u.1]

theorem terminal_mean (hp : Parameters p) (h : Admissible p t P) (i) :
    (∫ x, terminal p P i x ∂law (p i)) = P 0 i ∅ := by
  have l := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (process_int P i k (p i)).aestronglyMeasurable)
    (integrable_const _)
    (fun k => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (process_mem h i k x).1]; exact (process_mem h i k x).2)
    (terminal_ae hp h i)
  apply tendsto_nhds_unique l
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun k => (h.law.base k i).trans (integral_pref (hp.valid i) (P k i)).symm

theorem terminal_L1 (hp : Parameters p) (h : Admissible p t P) (i) :
    Tendsto (fun k => ∫ x, |process P i k x - terminal p P i x| ∂law (p i)) atTop (𝓝 0) := by
  have w : (0:ℝ) = ∫ _x : Ω, (0:ℝ) ∂law (p i) := by simp
  conv_rhs => rw [w]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => ((process_int P i k (p i)).sub (terminal_int p P i)).abs.aestronglyMeasurable)
    (integrable_const _) _
  · filter_upwards [terminal_ae hp h i] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := terminal p P i x))).abs
  intro k
  refine Eventually.of_forall fun x => ?_
  obtain ⟨a,b⟩ := terminal_mem p P i x
  obtain ⟨c,d⟩ := process_mem h i k x
  simp only [Pi.sub_apply]
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Critical.Contact
