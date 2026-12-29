module
public import Critical.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r : ℕ} {p : Fin r → ℝ} {i : Fin r} {S : Finset (Fin r)}

def share (p : Fin r → ℝ) (S : Finset (Fin r)) := ∑ m ∈ S, (1-p m)
def ev (p : Fin r → ℝ) (f : Fin r → ℝ) := ∑ m, (1-p m)*f m
def splitAt (i : Fin r) (x y : ℝ) (m : Fin r) := if i=m then y else x
def project (p : Fin r → ℝ) (S : Finset (Fin r)) (i : Fin r) (x y : ℝ) (m : Fin r) :=
  x + if m ∈ S then 0 else (1-p i)*(y-x)/(1-share p S)

theorem ev_mono (hp : Parameters p) {f g : Fin r → ℝ} (h : ∀ m, f m ≤ g m) :
    ev p f ≤ ev p g :=
  sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (hp.omit m).1.le

theorem ev_cs (hp : Parameters p) (f g : Fin r → ℝ) :
    (ev p (fun m => f m*g m))^2 ≤ ev p (fun m => f m^2)*ev p (fun m => g m^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun m => √(1-p m)*f m) (fun m => √(1-p m)*g m)
  simp only [mul_pow,mul_mul_mul_comm (√_) _ (√_),← sq,sq_sqrt (hp.omit _).1.le] at h
  exact h

theorem ev_group (hp : Parameters p) (S : Finset (Fin r)) (x y : ℝ) :
    ev p (fun m => if m ∈ S then x else y) = share p S*x+(1-share p S)*y := by
  have a : ∑ m ∈ Sᶜ, (1-p m) = 1-share p S := by
    unfold share; linarith [sum_add_sum_compl S (fun m => 1-p m),hp.critical]
  unfold ev
  rw [← sum_add_sum_compl S]
  congr 1
  · rw [share,sum_mul]; exact sum_congr rfl fun m hm => by simp [hm]
  rw [← a,sum_mul]; exact sum_congr rfl fun m hm => by simp [mem_compl.mp hm]

theorem project_eq (hp : Parameters p) (l : share p S < 1)
    (x y : ℝ) (f : Fin r → ℝ) (h : ∀ m ∉ S, f m = f i) :
    ev p (fun m => f m*splitAt i x y m) = ev p (fun m => f m*project p S i x y m) := by
  have a : ∀ m, f m*splitAt i x y m =
      f m*x+(if i=m then f i*(y-x) else 0) := by
    intro m; by_cases e : i=m <;> simp [e,splitAt]; ring
  have b : ∀ m, f m*project p S i x y m =
      f m*x+(if m ∈ S then 0 else f i*((1-p i)*(y-x)/(1-share p S))) := by
    intro m
    by_cases e : m ∈ S
    · simp [project,e]
    simp [project,e,h m e,mul_add]
  simp only [a,b,ev,mul_add,sum_add_distrib]
  congr 1
  have u := ev_group hp S 0 (f i*((1-p i)*(y-x)/(1-share p S)))
  unfold ev at u
  rw [u]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,zero_add]
  have z := sub_pos.mpr l
  field_simp

theorem project_sq (hp : Parameters p) (i) (l : share p S < 1) (x y : ℝ) :
    ev p (fun m => project p S i x y m ^ 2) =
      (p i*x+(1-p i)*y)^2 + ((1-p i)^2*share p S/(1-share p S))*(y-x)^2 := by
  have e (m) : project p S i x y m ^ 2 =
      if m ∈ S then x^2 else (x+(1-p i)*(y-x)/(1-share p S))^2 := by
    by_cases h : m ∈ S <;> simp [project,h]
  simp_rw [e]
  rw [ev_group hp]
  have z := sub_pos.mpr l
  field_simp
  ring
end Critical.TwoRow
