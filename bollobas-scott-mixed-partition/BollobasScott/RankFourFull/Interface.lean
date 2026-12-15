module

public import BollobasScott.RankFourFull.Law

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

/-- Closed box interface for the fixed point step. No nonemptiness of the index type. -/
def scoreBox (ι : Type) (M : ℝ) : Set (ι → ℝ) :=
  Set.Icc (fun _ => -M) (fun _ => M)

def BoxProperty (ι : Type) : Prop :=
  ∀ (M : ℝ), 0 < M → ∀ F : (ι → ℝ) → ι → ℝ, ContinuousOn F (scoreBox ι M) →
    Set.MapsTo F (scoreBox ι M) (scoreBox ι M) → ∃ d ∈ scoreBox ι M, F d = d

/-- The proposed scores determine both parameters before computing the
stationary distribution. The denominator is always the current second moment. -/
def response (u : State ι → ℝ) (law : (ι → ℝ) → State ι → ℝ) (d : ι → ℝ) :=
  score (law d) u

theorem moment_pos (support : ∀ s, 0 < μ s) (nz : ∃ s, u s ≠ 0) : 0 < moment μ u := by
  obtain ⟨s,hs⟩ := nz
  exact sum_pos' (fun t _ => mul_nonneg (support t).le (sq_nonneg _))
    ⟨s,mem_univ s,mul_pos (support s) (sq_pos_of_ne_zero hs)⟩

theorem score_bound {m : ℝ} (pos : 0 < m) (low : ∀ s, u s ≠ 0 → m ≤ |u s|)
    (supp : ∀ s, 0 < μ s) (nz : ∃ s, u s ≠ 0) (i : ι) : |score μ u i| ≤ 1/m := by
  have hv := moment_pos supp nz
  rw [score,abs_div,abs_of_pos hv,div_le_div_iff₀ hv pos,one_mul]
  have pt (s : State ι) : |μ s * (spin i s * u s)| * m ≤ μ s * u s^2 := by
    rw [abs_mul,abs_of_pos (supp s),abs_mul,
      show |spin i s| = 1 by unfold spin; split <;> norm_num,one_mul,mul_assoc]
    by_cases a : u s = 0
    · simp [a]
    apply mul_le_mul_of_nonneg_left _ (supp s).le
    simpa only [← pow_two,sq_abs] using mul_le_mul_of_nonneg_left (low s a) (abs_nonneg (u s))
  simp only [cov,moment,mean]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) pos.le)
  rw [sum_mul]
  exact sum_le_sum fun s _ => pt s

/-- Combine a continuous full-support family of stationary laws with the box fixed-point property.
Reversal symmetry is carried through on the very same law. -/
theorem fixed_of_family (box : BoxProperty ι) (small : ∀ s, |u s| ≤ 237/500)
    (nz : ∃ s, u s ≠ 0) (law : (ι → ℝ) → State ι → ℝ)
    (cont : Continuous law)
    (st : ∀ d, Stationary (rates d) (biases d) u (law d))
    (supp : ∀ d s, 0 < law d s)
    (sym : ∀ d s, law d (reverse s) = law d s) :
    ∃ μ, Fixed u μ ∧ ∀ s, μ (reverse s) = μ s := by
  classical
  have den (d) : 0 < moment (law d) u := moment_pos (supp d) nz
  have num (f : State ι → ℝ) : Continuous (fun d => mean (law d) f) :=
    continuous_finsetSum _ fun s _ => ((continuous_apply s).comp cont).mul continuous_const
  have cc : Continuous (response u law) := by
    apply continuous_pi
    intro i
    exact (num (fun s => spin i s * u s)).div (num (fun s => u s^2)) (fun d => (den d).ne')
  have ne : (univ.filter fun s => u s ≠ 0).Nonempty := by
    obtain ⟨s,h⟩ := nz
    exact ⟨s,mem_filter.mpr ⟨mem_univ s,h⟩⟩
  obtain ⟨t,ht,least⟩ := exists_min_image _ (fun s => |u s|) ne
  have m := abs_pos.mpr (mem_filter.mp ht).2
  have low (s) (hs : u s ≠ 0) : |u t| ≤ |u s| :=
    least s (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have bound (d i) := abs_le.mp (score_bound m low (supp d) nz i)
  obtain ⟨d,_,fix⟩ := box _ (one_div_pos.mpr m) _ cc.continuousOn
    (fun d _ => ⟨fun i => (bound d i).1,fun i => (bound d i).2⟩)
  refine ⟨law d,⟨?_,den d,small⟩,sym d⟩
  change score (law d) u = d at fix
  rw [fix]
  exact st d

end
end BollobasScott.RankFour.Full
