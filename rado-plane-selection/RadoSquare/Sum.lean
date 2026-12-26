module
public import RadoSquare.Band
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}

theorem strips (H : Setup c r s) (no : ¬Progress c r s) (F : Frame)
    (a m b : ℝ) (n : ℕ) (ha : 0 ≤ a) (hn : a + n/100 ≤ (1:ℝ))
    (linear : ∀ t : ℝ, a ≤ t → t ≤ a+n/100 →
      m*t+b ≤ 2*t ∧ m*t+b ≤ t+0.24 ∧ m*t+b ≤ 1.05) :
    Earn (wheel (nearSet c r s) F a (a+n/100))
      ((m*a+b)*n/100 + m*n*(n-1)/20000) := by
  induction n with
  | zero =>
    norm_num
    exact ⟨∅,Set.empty_subset _,MeasurableSet.empty,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn linear ⊢
    have h0 : a ≤ a+(n:ℝ)/100 := le_add_of_nonneg_right (by positivity)
    have h1 : a+(n:ℝ)/100 ≤ a+((n:ℝ)+1)/100 := by linarith
    have old := ih (h1.trans hn) (fun t h k => linear t h (k.trans h1))
    obtain ⟨p,q,u⟩ := linear _ h0 h1
    have new := band H no F (ha.trans h0) (h1.trans hn) h1 p q u
    exact (sew old new ha h0 (h1.trans hn) h1).mono Set.Subset.rfl (le_of_eq (by ring))

theorem side (H : Setup c r s) (no : ¬Progress c r s) (F : Frame) :
    Earn (wheel (nearSet c r s) F 0 1) 0.6879 := by
  have l := strips H no F 0 2 0 24 (by norm_num) (by norm_num)
    (by norm_num; intro t h k; constructor <;> linarith)
  have m := strips H no F 0.24 1 0.24 57 (by norm_num) (by norm_num)
    (by norm_num; intro t h k; constructor <;> linarith)
  have r := band H no F (t := 0.81) (b := 1) (w := 1.05)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  rw [show (0:ℝ)+(24:ℕ)/100 = 0.24 by norm_num] at l
  rw [show (0.24:ℝ)+(57:ℕ)/100 = 0.81 by norm_num] at m
  exact (sew (sew l m (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    r (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono Set.Subset.rfl (by norm_num)

end SquareSelection
