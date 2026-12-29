module
public import Critical.PairLength
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {D : Fin r → Family n} {i j : Fin r}
    {S : Finset (Fin r)}

/-- Probability of simultaneous success in a group of colors in the random partition. -/
def success (p : Fin r → ℝ) (S : Finset (Fin r)) : {n : ℕ} → (Fin r → Family n) → ℝ
  | 0,D => if ∀ i ∈ S, ∅ ∈ D i then 1 else 0
  | _n+1,D => ∑ m, (1-p m)*success p S (slice D m)

theorem congr_success (p : Fin r → ℝ) {D' : Fin r → Family n} (e : ∀ i ∈ S, D i = D' i) :
    success p S D = success p S D' := by
  induction n with
  | zero =>
    rw [success,success]
    have h : (∀ i ∈ S, ∅ ∈ D i) ↔ ∀ i ∈ S, ∅ ∈ D' i := by
      constructor <;> intro a i hi <;> simpa [e i hi] using a i hi
    simp only [h]
  | succ n ih =>
    rw [success,success]
    exact sum_congr rfl fun m _ => congrArg ((1-p m)*·)
      (ih (fun i hi => by simp [slice,e i hi]))

theorem success_mem (hp : Parameters p) (S : Finset (Fin r)) (D : Fin r → Family n) :
    success p S D ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => rw [success]; split <;> simp
  | succ n ih =>
    rw [success]
    exact ⟨sum_nonneg fun m _ => mul_nonneg (hp.omit m).1.le (ih _).1,
      (sum_le_sum (fun m _ => mul_le_of_le_one_right (hp.omit m).1.le
        (ih (slice D m)).2)).trans hp.critical.le⟩

theorem success_empty (hp : Parameters p) (D : Fin r → Family n) : success p ∅ D = 1 := by
  induction n with
  | zero => simp [success]
  | succ n ih => simp [success,ih,hp.critical]

theorem zero_mass (x : ℝ) (U : Family 0) : μ x U = if ∅ ∈ U then 1 else 0 := by
  by_cases h : ∅ ∈ U
  · rw [ite_eq_left h,show U = {∅} by ext A; rw [Subsingleton.elim A ∅]; simp [h]]
    simp [μ]
  rw [ite_eq_right h,show U = ∅ from eq_empty_of_forall_notMem fun A =>
    by rw [Subsingleton.elim A ∅]; exact h]; simp [μ]

theorem slice_mean (hp : Parameters p) (D : Fin r → Family (n+1)) (i) :
    ∑ m, (1-p m)*μ (1-p i) (slice D m i) = μ (1-p i) (D i) := by
  rw [mass_sections (1-p i) (D i),sub_sub_cancel,← avg_one hp]
  exact sum_congr rfl fun m _ => by by_cases e : i=m <;> simp [slice,e]

theorem success_loss (hp : Parameters p) (D : Fin r → Family n) (i) :
    success p S D - success p (insert i S) D ≤ 1-μ (1-p i) (D i) := by
  induction n with
  | zero =>
    simp only [success,success,zero_mass,forall_mem_insert]
    split_ifs <;> grind
  | succ n ih =>
    rw [success,success,← sum_sub_distrib,← slice_mean hp D i]
    conv_rhs => lhs; rw [← hp.critical]
    rw [← sum_sub_distrib]
    exact sum_le_sum fun m _ => by
      rw [← mul_sub,← mul_one_sub]
      exact mul_le_mul_of_nonneg_left (ih _) (hp.omit m).1.le

theorem success_union (hp : Parameters p) (D : Fin r → Family n) (S : Finset (Fin r)) :
    1-success p S D ≤ ∑ i ∈ S, (1-μ (1-p i) (D i)) := by
  induction S using Finset.induction_on with
  | empty => simp [success_empty hp]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    linarith [success_loss (S := S) hp D i]

theorem success_cover (hp : Parameters p) (h : Avoid D) {S : Finset (Fin r)}
    (c : ∀ m, m ∈ S ∨ m = i ∨ m = j) :
    success p (insert i S) D + success p (insert j S) D ≤ success p S D := by
  induction n with
  | zero =>
    have g : ¬((∀ m ∈ S, ∅ ∈ D m) ∧ ∅ ∈ D i ∧ ∅ ∈ D j) := by
      rintro ⟨a,b,d⟩
      apply h (fun _ => ∅) _ (Subsingleton.elim _ _)
      intro m
      rcases c m with u|rfl|rfl
      · exact a m u
      · exact b
      exact d
    simp only [success,success,success,forall_mem_insert,forall_mem_insert]
    split_ifs <;> grind
  | succ n ih =>
    rw [success,success,success,← sum_add_distrib]
    exact sum_le_sum fun m _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih (avoid_slice h m)) (hp.omit m).1.le
end Critical.TwoRow
