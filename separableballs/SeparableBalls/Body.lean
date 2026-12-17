module
public import SeparableBalls.Coordinates
public import SeparableBalls.Vertical
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
variable {d : ℕ}

def disk (d : ℕ) := closedBall (0 : Space d) 1
def kappa (d : ℕ) := volume.real (disk d)
def body (P : Set (Space d)) := P + disk d

lemma disk_compact (d : ℕ) : IsCompact (disk d) := isCompact_closedBall _ _
lemma disk_convex (d : ℕ) : Convex ℝ (disk d) := convex_closedBall _ _
lemma body_compact {P : Set (Space d)} (h : IsCompact P) : IsCompact (body P) :=
  h.add (disk_compact d)
lemma body_convex {P : Set (Space d)} (h : Convex ℝ P) : Convex ℝ (body P) :=
  h.add (disk_convex d)
lemma body_mono {P Q : Set (Space d)} (h : P ⊆ Q) : body P ⊆ body Q :=
  Set.add_subset_add h Subset.rfl
lemma mem_body {P : Set (Space d)} {p x : Space d} (hp : p ∈ P) (hx : ‖x‖ ≤ 1) :
    p+x ∈ body P := Set.mem_add.mpr ⟨p,hp,x,by simpa [disk] using hx,rfl⟩

variable (L : Frame d)
lemma mem_round (t : ℝ) (y : Space (d-1)) :
    y ∈ slice L 0 (disk d) t ↔ t^2 + ‖y‖^2 ≤ 1 := by
  simp only [slice, mem_ofPred_eq, zero_add, disk, mem_closedBall, dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, pyth, one_pow]

lemma round_empty (t : ℝ) (ht : t ∉ Icc (-1:ℝ) 1) : area L 0 (disk d) t = 0 := by
  have h : slice L 0 (disk d) t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    rw [mem_round] at hy
    exact ht ⟨by nlinarith [sq_nonneg ‖y‖], by nlinarith [sq_nonneg ‖y‖]⟩
  simp [area,h]

lemma round_area {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    area L 0 (disk d) t = volume.real (closedBall (0 : Space (d-1)) (Real.sqrt (1-t^2))) ∧
    area L 0 (disk d) (0-t) = area L 0 (disk d) t := by
  have h : slice L 0 (disk d) t = closedBall (0 : Space (d-1)) (Real.sqrt (1-t^2)) := by
    ext y
    rw [mem_round, mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith : 0 ≤ 1-t^2)]
    constructor <;> intro <;> linarith
  have h' : slice L 0 (disk d) (0-t) = slice L 0 (disk d) t := by
    ext y
    simp [mem_round]
  simp only [area,h',h,and_self]

end SeparableBalls
