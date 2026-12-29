module
public import Critical.FaceProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {S : Finset (Fin r)} {D : Fin r → Family n} {U : Family n}

theorem aggregate (hp : Parameters p)
    (h : ∀ A : Fin r → PointSet n, (∀ i ∈ S, A i ∈ D i) →
      ∀ X : PointSet n, X.card = ∑ i ∈ S, (A i).card → X ∈ U) :
    success p S D ≤ μ (TwoRow.share p S) U := by
  induction n with
  | zero =>
    rw [success,zero_mass]
    split_ifs with v w
    · exact le_rfl
    · exact (w (h (fun _ => ∅) v ∅ (by simp))).elim
    all_goals norm_num
  | succ n ih =>
    rw [success,mass_sections,add_comm,mul_comm (TwoRow.share p S)]
    let g := fun m => if m ∈ S then present U else absent U
    have e : (∑ m, (1-p m)*μ (TwoRow.share p S) (g m)) =
        μ (TwoRow.share p S) (present U)*TwoRow.share p S+(1-TwoRow.share p S)*μ (TwoRow.share p S) (absent U) := by
      rw [mul_comm]
      simpa [ev,g,apply_ite] using ev_group hp S (μ (TwoRow.share p S) (present U)) (μ (TwoRow.share p S) (absent U))
    rw [← e]
    apply sum_le_sum
    intro m _
    apply mul_le_mul_of_nonneg_left _ (hp.omit m).1.le
    apply ih
    intro A b X y
    let B := fun i => if i=m then withLast (A i) else liftSet (A i)
    have l (i) (hi : i ∈ S) : B i ∈ D i := by
      by_cases f : i=m <;> simpa [B,slice,f] using b i hi
    have c : ∑ i ∈ S, (B i).card = X.card + if m ∈ S then 1 else 0 := by
      have v (i) : (B i).card = (A i).card+if i=m then 1 else 0 := by
        by_cases f : i=m <;> simp [B,f,last_card,liftSet]
      simp [v,sum_add_distrib,y]
    unfold g
    split_ifs with z
    · rw [mem_present]
      exact h B l _ (by rw [c,last_card,ite_eq_left z])
    rw [mem_absent]
    exact h B l _ (by simp [c,z,liftSet])

def balls (n : ℕ) (c : Fin r → ℕ) (i : Fin r) : Family n := ball univ (c i)
def cdf (n : ℕ) (q : ℝ) (a : ℕ) := μ q (ball (univ : PointSet n) a)

theorem rare_failure (hp : Parameters p) (S : Finset (Fin r)) (n : ℕ) (c : Fin r → ℕ) :
    1-cdf n (TwoRow.share p S) (∑ i ∈ S, c i) ≤ failures p S (balls n c) := by
  refine (sub_le_sub_left (aggregate (D := balls n c) (S := S) hp ?_) _).trans
    (success_union hp _ _)
  intro A h X e
  simp only [mem_ball,inter_univ,e]
  exact sum_le_sum fun i a => by simpa [balls] using h i a

theorem valid_balls {c : Fin r → ℕ} (l : (∑ m, c m)+1 = n) : Avoid (balls n c) := by
  intro A h e
  have q := card_biUnion_le (s := univ) (t := A)
  rw [e,card_univ,Fintype.card_fin] at q
  have v := q.trans (sum_le_sum (g := c) (fun i _ => by simpa [balls] using h i))
  omega

theorem block_value (p : Fin r → ℝ) (n : ℕ) (c : Fin r → ℕ) :
    score p (block n c) = Face.weight p (balls n c) := by
  unfold score Face.weight
  exact prod_congr rfl fun m _ => by rw [← mass_dual]; simp [block,balls]
end Critical.Obstruction
