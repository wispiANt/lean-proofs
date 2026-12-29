module
public import Critical.Layer
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical
variable {k s : ℕ} {q : ℝ} {f g : PointSet k → ℝ}

def band (s k : ℕ) (j : ℤ) :=
  (range (k+1)).filter fun a : ℕ => j ≤ (a : ℤ) ∧ (a : ℤ) < j+s

theorem pm_nonneg (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k a : ℕ) : 0 ≤ pm k q a := by
  have l := hq.1
  have u := sub_pos.mpr hq.2
  unfold pm; positivity

theorem band_le (hq : q ∈ Set.Ioo (0 : ℝ) 1) (s k : ℕ) (j : ℤ) :
    ∑ a ∈ band s k j, pm k q a ≤ window s k q := by
  change _ ≤ ⨆ j : ℤ, ∑ a ∈ band s k j, pm k q a
  refine le_ciSup (f := fun j : ℤ => ∑ a ∈ band s k j, pm k q a) ?_ j
  refine ⟨∑ a ∈ range (k+1), pm k q a,?_⟩
  rintro _ ⟨z,rfl⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pm_nonneg hq _ _)

theorem window_nonneg (hq : q ∈ Set.Ioo (0 : ℝ) 1) (s k : ℕ) : 0 ≤ window s k q :=
  le_trans (sum_nonneg fun _ _ => pm_nonneg hq _ _) (band_le hq s k 0)

theorem drop_sum (u : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (u j-u (j+1)) = u 0-u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem band_identity (u : ℕ → ℝ) (s k : ℕ) (q : ℝ) :
    ∑ a ∈ range (k+1), pm k q a * (u a-u (a+s)) =
      ∑ j ∈ range (k+s+1), (u j-u (j+1)) * ∑ a ∈ band s k ((j : ℤ)+1-s), pm k q a := by
  simp only [band,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h := mem_range.mp ha
  simp_rw [mul_comm (u _ - u _) (pm _ _ _)]
  rw [← sum_filter,show (range (k+s+1)).filter
    (fun j : ℕ => (j : ℤ)+1-s ≤ a ∧ (a : ℤ) < (j : ℤ)+1-s+s) = Ico a (a+s) by
      ext j; simp; omega,← mul_sum,sum_Ico_eq_sub _ (Nat.le_add_right _ _),drop_sum,drop_sum]
  ring

theorem window_loss (hq : q ∈ Set.Ioo (0 : ℝ) 1) (s k : ℕ) (u : ℕ → ℝ)
    (hu : Antitone u) (l : ∀ n, 0 ≤ u n) (h : u 0 ≤ 1) :
    ∑ a ∈ range (k+1), pm k q a * (u a-u (a+s)) ≤ window s k q := by
  rw [band_identity]
  refine le_trans (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (band_le hq s k _)
    (sub_nonneg.mpr (hu (Nat.le_succ j))))) ?_
  rw [← sum_mul,drop_sum]
  exact mul_le_of_le_one_left (window_nonneg hq s k) (by linarith [l (k+s+1)])

theorem avg_loss {p : ℝ} (hp : 1-p ∈ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ A, f A ∈ Set.Icc (0 : ℝ) 1) (hd : Antitone f) (hg : ∀ A, 0 ≤ g A)
    (s : ℕ) (h : ∀ A B, A ⊆ B → B.card = A.card+s → f B ≤ g A) :
    avg p f - avg p g ≤ window s k (1-p) := by
  have m : Antitone (meanAt f) := by
    intro a b ab
    rcases le_or_gt b k with l|l
    · exact mean_compare ab l fun _ _ _ _ e => hd e
    rw [mean_zero f l]; exact mean_nonneg (fun i => (hf i).1) _
  have w := window_loss hp s k (meanAt f) m (mean_nonneg fun i => (hf i).1)
    (mean_le_one (fun i => (hf i).2) 0)
  rw [avg_levels,avg_levels,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) w
  intro a _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (pm_nonneg hp _ _)
  apply sub_le_sub_left
  rcases le_or_gt (a+s) k with l|l
  · exact mean_compare (Nat.le_add_right _ _) l fun A ha B hb e =>
      h A B e (by rw [mem_level.mp ha,mem_level.mp hb])
  rw [mean_zero f l]
  exact mean_nonneg hg _
end Critical
