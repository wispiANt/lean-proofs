module
public import Critical.HeadBias
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {x α ε η : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}
  {f g : PointSet k → ℝ}

theorem mean_mono (hx : x ∈ Set.Ioo (0:ℝ) 1) (h : ∀ A, f A ≤ g A) :
    mean x f ≤ mean x g := by
  have u := hx.1
  have v := sub_pos.mpr hx.2
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (by unfold atomMass; positivity)

theorem mean_sub (x : ℝ) (f g : PointSet k → ℝ) :
    mean x (fun A => f A-g A) = mean x f-mean x g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_add (x : ℝ) (f g : PointSet k → ℝ) :
    mean x (fun A => f A+g A) = mean x f+mean x g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_mul (x a : ℝ) (f : PointSet k → ℝ) :
    mean x (fun A => a*f A) = a*mean x f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def deficit (X : Cells r k) (i j : Fin r) (A : PointSet k) := 1-X i A-X j Aᶜ

def lossF (x : ℝ) (X : Cells r k) (i j : Fin r) :=
  mean x fun A => max (deficit X i j A) 0

def lossV (x : ℝ) (f : PointSet k → ℝ) := mean x fun A => minor (f A)
def lossW (x ε : ℝ) (f : PointSet k → ℝ) := mean x fun A => H (scale ε) (minor (f A))

theorem lossV_le (hx : x ∈ Set.Ioo (0:ℝ) 1) (s : Small α ε)
    (b : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) : lossV x f ≤ lossW x ε f := by
  apply mean_mono hx
  intro A
  obtain ⟨u,v⟩ := minor_mem (b A)
  have h : log (minor (f A)) ≤ 0 := log_nonpos u v
  unfold H J
  refine le_min (le_mul_of_one_le_right u ?_) (le_mul_of_one_le_left u ?_)
  · exact one_le_sqrt.mpr (by linarith)
  exact one_le_sqrt.mpr (by linarith [s.low])

theorem Estimates.deficit_floor (h : Estimates α ε η p i j P k) (s : Small α ε)
    (b : Admissible p 1 P) (A : PointSet k) :
    0 ≤ deficit (P k) i j A+η*emptyLoss (One.rest i j) (P k) := by
  have a : P k i A ∈ Set.Icc (0:ℝ) 1 := ⟨b.cube.1 k i A,b.cube.2 k i A⟩
  exact le_trans (div_nonneg (mul_nonneg s.bp.le (H_nonneg (minor_mem a).1))
    (mul_pos (by norm_num) (gapFactor_pos r s.ha)).le) (h.cells A)

theorem Estimates.cost_bound (h : Estimates α ε η p i j P k) (s : Small α ε)
    (hp : Parameters p) :
    β ε*lossW (1-p i) ε (P k i) ≤
    2*gapFactor r α*(lossF (1-p i) (P k) i j+η*emptyLoss (One.rest i j) (P k)) := by
  let c := η*emptyLoss (One.rest i j) (P k)
  have a (A : PointSet k) : cost ε (P k i A) ≤
      2*gapFactor r α*(max (deficit (P k) i j A) 0+c) := by
    rw [mul_comm,← div_le_iff₀ (mul_pos (by norm_num) (gapFactor_pos r s.ha))]
    exact (h.cells A).trans (add_le_add_left (le_max_left _ _) _)
  have y := mean_mono (hp.omit i) a
  simp only [cost,mean_mul,mean_add,mean_const] at y
  exact y

theorem Estimates.loss_bound (h : Estimates α ε η p i j P k) (s : Small α ε)
    (hp : Parameters p) (b : Admissible p 1 P) (v : 0 ≤ η)
    (w : |mean (p j) (fun A => P k j Aᶜ)-mean (1-p i) (fun A => P k j Aᶜ)| ≤ η*(ε*scale ε)) :
    lossF (1-p i) (P k) i j ≤ 1-P 0 i ∅-P 0 j ∅+η*(ε*scale ε)+
      η*emptyLoss (One.rest i j) (P k) := by
  let c := η*emptyLoss (One.rest i j) (P k)
  have u : 0 ≤ c := mul_nonneg v (sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅))
  have y := mean_mono (hp.omit i) (fun A =>
    max_le (le_add_of_nonneg_right u) (h.deficit_floor s b A))
  rw [mean_add,mean_const] at y
  refine y.trans (add_le_add_left ?_ _)
  unfold deficit
  rw [mean_sub,mean_sub,mean_const,show mean (1-p i) (P k i) = P 0 i ∅ from (b.law.base k i).symm]
  rw [mean_compl,← b.law.base k j] at w
  linarith [(abs_le.mp w).2]
end Critical.TwoRow
