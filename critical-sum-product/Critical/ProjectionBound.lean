module
public import Critical.GroupProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i : Fin r} {S : Finset (Fin r)} {s : ℝ}

def Control (q a : ℝ) (B : ℝ → ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
  ((1-q)*B x+q*B y)^2 + (q^2*a/(1-a))*(B y-B x)^2 ≤ (B ((1-q)*x+q*y))^2

theorem power_control {a q : ℝ} (ha : a < 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hs : s ∈ Set.Ioo (1:ℝ) 2) (g : Good a q s) (g' : a*q ≤ strength (1-q) s * ((1-a)*(1-q))) :
    Control q a (fun x => x^(1/s)) := by
  have sp : 0 < s := by linarith [hs.1]
  have t := sub_pos.mpr ha
  have b := hq.1
  have c := sub_pos.mpr hq.2
  intro x hx y hy
  rcases le_total x y with h|h
  · have u := variance_scale hs hq (rpow_nonneg hx.1 (1/s))
      (rpow_le_rpow hx.1 h (by positivity))
    rw [← rpow_mul hx.1,← rpow_mul hy.1,one_div,inv_mul_cancel₀ sp.ne',rpow_one,rpow_one] at u
    rw [one_div]
    apply le_trans _ u
    apply add_le_add le_rfl
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_iff₀ t]
    unfold Good strength at g
    linarith only [mul_le_mul_of_nonneg_left g b.le]
  have u := variance_scale hs (show 1-q ∈ Set.Ioo (0:ℝ) 1 from ⟨c,by linarith⟩)
    (rpow_nonneg hy.1 (1/s)) (rpow_le_rpow hy.1 h (by positivity))
  rw [← rpow_mul hx.1,← rpow_mul hy.1,one_div,inv_mul_cancel₀ sp.ne',rpow_one,rpow_one,
    sub_sub_cancel,add_comm (q*y),add_comm (q*_)] at u
  rw [one_div]
  apply le_trans _ u
  apply add_le_add le_rfl
  rw [← mul_assoc,sub_sq_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ t]
  unfold strength at g'
  linarith only [mul_le_mul_of_nonneg_left g' b.le]

def quadratic (u v x : ℝ) := u^2+(2*u*v+v^2)*x

theorem quadratic_pos {x : ℝ} (u v : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ quadratic u v x := by
  unfold quadratic
  linarith only [mul_nonneg hx.1 (sq_nonneg (u+v)),mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg u)]

theorem quadratic_step (hp : Parameters p) (S : Finset (Fin r)) (u v : ℝ)
    (D : Fin r → Family (n+1)) :
    ev p (fun m => (√(quadratic u v (success p S (slice D m))))^2) =
      quadratic u v (success p S D) := by
  simp only [sq_sqrt (quadratic_pos u v (success_mem hp S _))]
  simp only [quadratic,success,ev,
    mul_add,sum_add_distrib,← sum_mul]
  rw [hp.critical,one_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun m _ => by ring

theorem projected (hp : Parameters p) (l : share p S < 1)
    {B : ℝ → ℝ} (w : Control (1-p i) (share p S) B)
    {x y : ℝ} (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1)
    (c : 0 ≤ B (p i*x+(1-p i)*y)) (f : Fin r → ℝ) (h : ∀ m ∉ S, f m = f i) :
    ev p (fun m => f m*splitAt i (B x) (B y) m) ≤
      √(ev p (fun m => f m^2))*B (p i*x+(1-p i)*y) := by
  rw [project_eq hp l _ _ f h]
  have z : 0 ≤ ev p (fun m => f m^2) :=
    sum_nonneg fun m _ => mul_nonneg (hp.omit m).1.le (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) c)
  rw [mul_pow,sq_sqrt z]
  apply le_trans (ev_cs hp _ _)
  apply mul_le_mul_of_nonneg_left _ z
  rw [project_sq hp _ l]
  simpa only [sub_sub_cancel] using w x a y b

theorem projection_bound (hp : Parameters p) (hi : i ∉ S) (l : share p S < 1)
    {B : ℝ → ℝ} (w : Control (1-p i) (share p S) B)
    (z : B 0 = 0) (o : B 1 = 1) (g : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ B x)
    (u v : ℝ) (D : Fin r → Family n) :
    u*μ (1-p i) (D i)+v*success p (insert i S) D ≤
      √(quadratic u v (success p S D))*B (μ (1-p i) (D i)) := by
  induction n with
  | zero =>
    simp only [success,zero_mass,forall_mem_insert]
    by_cases a : ∅ ∈ D i
    · by_cases b : ∀ m ∈ S, ∅ ∈ D m
      · simp only [a,ite_eq_left b,true_and,ite_true,mul_one,o]
        apply le_sqrt_of_sq_le
        unfold quadratic; linarith
      simp only [a,b,true_and,ite_false,ite_true,mul_one,mul_zero,add_zero,o]
      apply le_sqrt_of_sq_le
      unfold quadratic; linarith
    simp [a,z]
  | succ n ih =>
    let f := fun m => √(quadratic u v (success p S (slice D m)))
    have h (m) (hm : m ∉ S) : f m = f i := by
      have e : success p S (slice D m) = success p S (slice D i) :=
        congr_success p (fun a ha => by simp [slice,show a ≠ m from fun e => hm (e ▸ ha),
          show a ≠ i from fun e => hi (e ▸ ha)])
      simp only [f,e]
    let x := μ (1-p i) (absent (D i))
    let y := μ (1-p i) (present (D i))
    have a : μ (1-p i) (D i) = p i*x+(1-p i)*y := by
      rw [mass_sections,sub_sub_cancel]
    have m := projected hp l w (mass_mem (hp.omit i) (absent (D i)))
      (mass_mem (hp.omit i) (present (D i))) (by rw [← a]; exact g _ (mass_mem (hp.omit i) _)) f h
    unfold f at m
    rw [quadratic_step hp,← a] at m
    refine le_trans ?_ m
    rw [← slice_mean hp D i,success,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have e : splitAt i (B x) (B y) j = B (μ (1-p i) (slice D j i)) := by
      by_cases b : i=j <;> simp [slice,splitAt,x,y,b]
    change _ ≤ (1-p j)*(f j*splitAt i (B x) (B y) j)
    rw [e]
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (ih (slice D j)) (hp.omit j).1.le]
end Critical.TwoRow
