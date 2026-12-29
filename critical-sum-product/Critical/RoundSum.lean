module
public import Critical.AtomRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def bit (f : PointSet k → ℝ) (A : PointSet k) : ℝ := if A ∈ rounded f then 1 else 0

theorem mean_bit (x : ℝ) (f : PointSet k → ℝ) : mean x (bit f) = μ x (rounded f) := by
  simp [mean,bit,μ,atomMass,mul_ite]

theorem round_change (hp : Parameters p) (b : Admissible p 1 P) (i : Fin r) (k : ℕ) :
    |μ (1-p i) (rounded (P k i))-P 0 i ∅| ≤ 3*lossV (1-p i) (P k i) := by
  rw [← mean_bit,b.law.base k i]
  change |mean (1-p i) _-mean (1-p i) (P k i)| ≤ _
  rw [← mean_sub,lossV,← mean_mul]
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  have e := hp.omit i
  have a := e.1
  have u := sub_pos.mpr e.2
  rw [abs_mul,abs_of_nonneg (show 0 ≤ atomMass (1-p i) A by unfold atomMass; positivity)]
  exact mul_le_mul_of_nonneg_left (rounded_error ((b.order k).1 i)
    (fun A => ⟨b.cube.1 k i A,b.cube.2 k i A⟩) A) (by unfold atomMass; positivity)

theorem round_sum (hp : Parameters p) (b : Admissible p 1 P) (s : Small α ε)
    (h : Estimates α ε η p i j P k)
    (q : ∀ A : PointSet k, |atomMass (p j) A-atomMass (1-p i) A| ≤ t*atomMass (1-p i) A)
    (z : t ≤ 1/2) (e : 0 ≤ η) :
    lossF (1-p i) (P k) i j/2-η*emptyLoss (One.rest i j) (P k)-
      3*t*lossV (1-p i) (P k i) ≤
      μ (1-p i) (rounded (P k i))+(1-μ (p j) (rounded (P k i)))-(P 0 i ∅+P 0 j ∅) := by
  let d := deficit (P k) i j
  let f := P k i
  let x := 1-p i
  let c := η*emptyLoss (One.rest i j) (P k)
  have X : mean x f = P 0 i ∅ := (b.law.base k i).symm
  have Y : mean (p j) (fun A => P k j Aᶜ) = P 0 j ∅ :=
    (mean_compl _ _).trans (b.law.base k j).symm
  have B (A) : 0 ≤ atomMass x (A : PointSet k) := by
    have a : 0 < x := (hp.omit i).1
    have v : 0 < 1-x := sub_pos.mpr (hp.omit i).2
    unfold atomMass; positivity
  have U : 1/2*lossF x (P k) i j ≤ mean (p j) (fun A => d A+c) := by
    unfold lossF
    rw [← mean_mul]
    apply sum_le_sum
    intro A _
    have v : atomMass x A/2 ≤ atomMass (p j) A := by
      linarith only [(abs_le.mp (q A)).1,mul_le_mul_of_nonneg_right z (B A)]
    have w : 0 ≤ d A+c := h.deficit_floor s b A
    have a : 0 ≤ c := mul_nonneg e
      (sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅))
    change atomMass x A*(1/2*max (d A) 0) ≤ _
    rw [← mul_assoc,mul_one_div]
    exact mul_le_mul v (max_le (le_add_of_nonneg_right a) w) (le_max_right _ _)
      ((div_nonneg (B A) (by norm_num)).trans v)
  have V : mean (p j) (fun A => bit f A-f A)-mean x (fun A => bit f A-f A) ≤
      3*t*lossV x f := by
    unfold lossV
    rw [← mean_mul]
    unfold mean
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro A _
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have j' : |bit f A-f A| ≤ 3*minor (f A) := rounded_error ((b.order k).1 i)
      (fun A => ⟨b.cube.1 k i A,b.cube.2 k i A⟩) A
    exact (mul_le_mul (q A) j' (abs_nonneg _) ((abs_nonneg _).trans (q A))).trans_eq (by
      unfold x; ring)
  rw [mean_add,mean_const] at U
  unfold d deficit at U
  rw [mean_sub,mean_sub,mean_const,Y] at U
  rw [mean_sub,mean_sub,X,mean_bit,mean_bit] at V
  unfold x f c at *
  linarith only [U,V]
end Critical.TwoRow
