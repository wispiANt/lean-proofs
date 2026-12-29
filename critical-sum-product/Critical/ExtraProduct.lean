module
public import Critical.TailGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {S : Finset (Fin r)}
    {D : Fin r → Family n} {α ε η τ : ℝ}

def mass (p : Fin r → ℝ) (D : Fin r → Family n) (i : Fin r) := μ (1-p i) (D i)
def extra (p : Fin r → ℝ) (S : Finset (Fin r)) (D : Fin r → Family n) :=
  ∏ i ∈ S, mass p D i

theorem m_mem (hp : Parameters p) (D : Fin r → Family n) (i) :
    mass p D i ∈ Set.Icc (0:ℝ) 1 := mass_mem (hp.omit i) _

theorem weight_split (ne : i ≠ j) (p : Fin r → ℝ) (D : Fin r → Family n) :
    Face.weight p D = mass p D i*mass p D j*extra p (One.rest i j) D := by
  rw [mul_assoc]; exact (One.rest_prod ne _).symm

theorem extra_le (hp : Parameters p) (S : Finset (Fin r)) (D : Fin r → Family n) :
    extra p S D*(1+failures p S D) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [failures,extra]
  | @insert i S hi ih =>
    have e : extra p (insert i S) D = mass p D i*extra p S D := prod_insert hi
    have f : failures p (insert i S) D = 1-mass p D i+failures p S D := sum_insert hi
    have m := m_mem hp D i
    have z : 0 ≤ extra p S D := prod_nonneg fun i _ => (m_mem hp D i).1
    rw [e,f]
    apply le_trans _ ih
    linarith only [mul_nonneg z (sq_nonneg (1-mass p D i)),
      mul_nonneg (mul_nonneg z (sub_nonneg.mpr m.2)) (fail_nonneg hp S D)]

theorem weight_pair (hp : Parameters p) (ne : i ≠ j) (D : Fin r → Family n) :
    4*Face.weight p D*(1+failures p (One.rest i j) D)+(mass p D i-mass p D j)^2 ≤
      (mass p D i+mass p D j)^2 := by
  rw [weight_split ne]
  linarith only [mul_le_mul_of_nonneg_left (extra_le hp (One.rest i j) D)
    (mul_nonneg (m_mem hp D i).1 (m_mem hp D j).1)]

theorem share_mono (hp : Parameters p) {T : Finset (Fin r)} (l : S ⊆ T) :
    share p S ≤ share p T := sum_le_sum_of_subset_of_nonneg l (fun i _ _ => (hp.omit i).1.le)

theorem share_bound (hp : Parameters p) (hi : i ∈ S) : 1-p i ≤ share p S :=
  single_le_sum (f := fun j => 1-p j) (fun j _ => (hp.omit j).1.le) hi

theorem coarse_cov (hp : Parameters p) (hi : i ∉ S) (ha : 0 < α) (u : α ≤ p i)
    (b : share p S ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3) (w : 2*share p S ≤ τ*α^2)
    (D : Fin r → Family n) :
    |covariance p S D i| ≤ √(60*τ)*√(1-success p S D) := by
  have v := covariance_bound hp hi ha u b t h w D
  have a := success_mem hp S D
  have m := minor_mem (m_mem hp D i)
  apply v.trans
  rw [mul_comm (√(60*τ))]
  exact mul_le_mul (sqrt_le_sqrt (mul_le_of_le_one_left (sub_nonneg.mpr a.2) a.2))
    (le_sqrt_of_sq_le ((spread_sq t h m).2.trans (mul_le_of_le_one_right (by positivity) m.2)))
    (spread_nonneg t m.1) (sqrt_nonneg _)

theorem success_product (hp : Parameters p) (S : Finset (Fin r))
    (b : share p S ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3) (w : 8*share p S ≤ τ)
    (D : Fin r → Family n) :
    extra p S D-success p S D ≤ S.card*√(60*τ) := by
  induction S using Finset.induction_on with
  | empty => simp [success_empty hp,extra]
  | @insert i S hi ih =>
    have l := share_mono hp (subset_insert i S)
    have a : 1/2 ≤ p i := by linarith [share_bound hp (mem_insert_self i S)]
    have d := coarse_cov hp hi (by norm_num : (0:ℝ)<1/2) a (l.trans b) t h (by linarith) D
    have f := (abs_le.mp (d.trans (mul_le_of_le_one_right (sqrt_nonneg _)
      (sqrt_le_one.mpr (by linarith [(success_mem hp S D).1]))))).1
    have e : extra p (insert i S) D = mass p D i*extra p S D := prod_insert hi
    have z := ih (l.trans b) (by linarith)
    rw [e,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    unfold covariance at f
    have g := mul_le_mul_of_nonneg_left z (m_mem hp D i).1
    have q := mul_le_of_le_one_left (show (0:ℝ) ≤ S.card*√(60*τ) by positivity) (m_mem hp D i).2
    unfold mass at *
    linarith only [g,q,f]
end Critical.TwoRow
