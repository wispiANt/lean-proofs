module
public import Critical.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Finset EF
noncomputable section
namespace Critical
variable {n : ℕ}

def incidence (F : Family n) (w : ℕ → ℝ) (i : Fin n) :=
  ∑ X ∈ F.filter (fun X => i ∈ X), w X.card

/-- Right shifts inject the sets counted just at i into those counted just at j. -/
theorem incidence_le {F : Family n} {i j : Fin n} (h : i ≠ j)
    (hf : ∀ X ∈ F, i ∈ X → j ∉ X → move i j X ∈ F)
    {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) : incidence F w i ≤ incidence F w j := by
  unfold incidence
  rw [← sum_filter_add_sum_filter_not _ (fun X => j ∈ X),
    ← sum_filter_add_sum_filter_not (F.filter (fun X => j ∈ X)) (fun X => i ∈ X)]
  have eq : (F.filter (fun X => i ∈ X)).filter (fun X => j ∈ X) =
      (F.filter (fun X => j ∈ X)).filter (fun X => i ∈ X) := by ext; simp [and_comm, and_left_comm]
  rw [eq]
  apply add_le_add le_rfl
  let S := (F.filter (fun X => i ∈ X)).filter (fun X => j ∉ X)
  let T := (F.filter (fun X => j ∈ X)).filter (fun X => i ∉ X)
  have sub : S.image (move i j) ⊆ T := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hX,hj⟩ := mem_filter.mp hx
    obtain ⟨hF,hi⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf X hF hi hj, mem_insert_self _ _⟩,
      by simp [move,h]⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun X => w X.card) sub (fun X _ _ => hw _))
  have inv (X) (hx : X ∈ S) : move j i (move i j X) = X :=
    move_back (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  rw [sum_image (show Set.InjOn (move i j) ↑S from fun X hx Y hy e =>
    (inv X hx).symm.trans ((congrArg (move j i) e).trans (inv Y hy)))]
  refine sum_le_sum fun X hx => ?_
  obtain ⟨hX,hj⟩ := mem_filter.mp hx
  rw [move, card_insert_of_notMem (fun he => hj (mem_erase.mp he).2),
    card_erase_add_one (mem_filter.mp hX).2]

theorem incidence_mono {F : Family n} (hf : Right F) {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) :
    Monotone (incidence F w) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  exact incidence_le h.ne (fun X hX hi => hf X hX i hi j h) hw

theorem incidence_sum (F : Family n) (w : ℕ → ℝ) :
    ∑ i, incidence F w i = ∑ X ∈ F, (X.card : ℝ) * w X.card := by
  simp only [incidence, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_filter, show univ.filter (fun i => i ∈ X) = X by ext; simp, sum_const, nsmul_eq_mul]

theorem size_le_last {F : Family (n+1)} (hf : Right F) {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∑ X ∈ F, (X.card : ℝ) * w X.card ≤ ((n+1 : ℕ) : ℝ) * incidence F w (Fin.last n) := by
  rw [← incidence_sum]
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ (incidence F w) (incidence F w (Fin.last n))
    (fun i _ => incidence_mono hf hw (Fin.le_last i))

/-- A fractional last layer minimizes the first moment for its mass.
The comparison also applies to arbitrary nonnegative weights on the cube. -/
theorem fractional_min {w a b : PointSet n → ℝ} (j : ℕ)
    (hw : ∀ X, 0 ≤ w X)
    (low : ∀ X, X.card < j → a X ≤ b X) (high : ∀ X, j < X.card → b X ≤ a X)
    (mass : ∑ X, w X * a X = ∑ X, w X * b X) :
    ∑ X, (X.card : ℝ) * (w X * b X) ≤ ∑ X, (X.card : ℝ) * (w X * a X) := by
  have bound (X : PointSet n) :
      (X.card : ℝ) * (w X * b X) + j * (w X * a X) ≤
      (X.card : ℝ) * (w X * a X) + j * (w X * b X) := by
    rcases lt_trichotomy X.card j with h | h | h
    · have le : (X.card : ℝ) ≤ j := by exact_mod_cast h.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (mul_nonneg (hw X) (sub_nonneg.mpr (low X h)))]
    · rw [h]; exact le_of_eq (add_comm _ _)
    · have le : (j : ℝ) ≤ X.card := by exact_mod_cast h.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (mul_nonneg (hw X) (sub_nonneg.mpr (high X h)))]
  have e := sum_le_sum (s := univ) (fun X _ => bound X)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mass] at e
  exact le_of_add_le_add_right e

end Critical
