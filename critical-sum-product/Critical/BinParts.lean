module
public import Critical.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def E (q : ℝ) (n : ℕ) (f : ℕ → ℝ) := ∑ A : PointSet n, wt n q A.card*f A.card

theorem constant (q : ℝ) (n : ℕ) (c : ℝ) : E q n (fun _ => c) = c := by
  unfold E
  rw [← sum_mul,show ∑ A : PointSet n, wt n q A.card = 1 from mass_univ _ _,one_mul]

theorem add (f g : ℕ → ℝ) :
    E q n (fun j => f j+g j) = E q n f+E q n g := by simp [E,mul_add,sum_add_distrib]

theorem sub (f g : ℕ → ℝ) :
    E q n (fun j => f j-g j) = E q n f-E q n g := by simp [E,mul_sub,sum_sub_distrib]

theorem mul (a : ℝ) (f : ℕ → ℝ) :
    E q n (fun j => a*f j) = a*E q n f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mono (h : q ∈ Set.Ioo (0:ℝ) 1) {f g : ℕ → ℝ} (w : ∀ j, f j ≤ g j) :
    E q n f ≤ E q n g := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (w _) (wt_pos h _ _).le

theorem succ (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    E q (n+1) f = (1-q)*E q n f+q*E q n (fun j => f (j+1)) := by
  simpa only [Binomial.avg,smul_eq_mul,E] using Binomial.avg_succ q n f

theorem first (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    E q (n+1) (fun j => j*f j) = (n+1:ℕ)*q*E q n (fun j => f (j+1)) := by
  induction n generalizing f with
  | zero =>
    rw [succ]
    simp [E,wt,show ∀ A : PointSet 0, A = ∅ from fun _ => Subsingleton.elim _ _]
  | succ n ih =>
    rw [succ,ih,show (fun j : ℕ => ((j+1:ℕ):ℝ)*f (j+1)) =
      (fun j => j*f (j+1)+f (j+1)) by funext j; push_cast; ring,add,ih, succ q n]
    push_cast
    ring

def W (q s : ℝ) (n j : ℕ) := ((j:ℝ)-n*q)/s

theorem parts (hs : 0 < s) (v : s^2 = (n+1:ℕ)*q*(1-q)) (f : ℕ → ℝ) :
    E q (n+1) (fun j => W q s (n+1) j * f j) =
      s*(E q n (fun j => f (j+1))-E q n f) := by
  rw [show (fun j => W q s (n+1) j * f j) =
      (fun j => s⁻¹*(j*f j-(n+1:ℕ)*q*f j)) by funext j; unfold W; ring,
    mul,sub,mul,first,succ]
  field_simp
  linarith only [congrArg (fun x => x*(E q n (fun j => f (j+1))-E q n f)) v]

theorem step (_hs : 0 < s) (q : ℝ) (n j : ℕ) :
    W q s n (j+1) = W q s n j+1/s := by unfold W; push_cast; ring

theorem covariance (h : q ∈ Set.Ioo (0:ℝ) 1) (hs : 0 < s) (v : s^2 = (n+1:ℕ)*q*(1-q))
    (f : ℕ → ℝ) (a : ℝ) (b : ∀ j, |f j-a| ≤ 1/2) :
    s*(E q n (fun j => f (j+1))-E q n f) ≤ 1/2 := by
  let w := W q s (n+1)
  have y : E q (n+1) w = 0 := by
    simpa [constant,w] using parts hs v (fun _ => 1)
  have t : E q (n+1) (fun j => w j ^ 2) = 1 := by
    rw [show (fun j => w j ^ 2) = fun j => w j*w j by funext; ring,parts hs v]
    simp only [w,step hs,add,constant]
    field_simp
    ring
  have L (j) : w j * f j ≤ (1/4)*(w j^2+1)+a*w j := by
    have u := (le_abs_self (w j*(f j-a))).trans_eq (abs_mul _ _)
    linarith only [u,mul_le_mul_of_nonneg_left (b j) (abs_nonneg (w j)),
      show 0 ≤ w j ^2-2*|w j|+1 by nlinarith [sq_abs (w j),sq_nonneg (|w j|-1)]]
  rw [← parts hs v]
  refine (mono h L).trans ?_
  rw [add,mul,add,t,constant,mul,y]
  norm_num
end Critical.Berry
