module
public import Analysis
public import Marking

@[expose] public section
open Filter Topology Set CubeWeighted
open scoped Classical
noncomputable section
namespace Singleton

def marked (d : ℕ) (t : ℝ) : ℝ :=
  ∑ i : GKWPoint 2 d, ∑ P ∈ (gkwPartitions 2 d {0,1,2} (univ \ {i})).toFinset,
    t ^ gkwCount P 0

def profile (d : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt d / (2*gkwN d) * (marked d t / Z d t)

theorem bridge (pos : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, 0 < Z d t)
    (bd : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, profile d t ∈ Icc (0:ℝ) 1)
    (hu : ∀ η : ℝ, 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |profile d t - Real.sqrt gkwP| < ε) :
    Tendsto (fun d : ℕ =>
      Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2}) / (gkwN d / Real.sqrt d))
      atTop (𝓝 (2 * Real.sqrt (Real.sqrt 3 - 1))) := by
  let F := fun (d : ℕ) (t : ℝ) => Real.sqrt d / (2*gkwN d) * Real.log (Z d t)
  have hc : Real.sqrt gkwP ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
    unfold gkwP
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have der : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (F d) (profile d t) t := by
    filter_upwards [pos] with d h t ht
    exact ((Z_mark d t).log (h t ht).ne').const_mul _
  have h := (integrate_zero F profile _ hc der bd hu).const_mul 2
  apply h.congr'
  filter_upwards [pos, eventually_gt_atTop 0] with d hp hd
  have h0 := hp 0 ⟨le_rfl,zero_le_one⟩
  have h1 := hp 1 ⟨zero_le_one,le_rfl⟩
  dsimp only [F]
  rw [← Z_one, ← Z_zero, Real.log_div h1.ne' h0.ne']
  have hn : 0 < gkwN d := by unfold gkwN; positivity
  field_simp

end Singleton
