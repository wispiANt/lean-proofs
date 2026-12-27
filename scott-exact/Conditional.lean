module

public import Higher

@[expose] public section

noncomputable section
open Finset Function TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]

def bias (t : ℝ) (x : Cube I) (i : I) := (spin (x i) - t)/4
def ratio (t : ℝ) (x : Cube I) (i : I) (y : Cube I) :=
  velocity (perturb y) t i / (1 + bias t x i * spin (y i))

omit [Fintype I] [DecidableEq I] in
lemma bias_half {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) :
    |bias t x i| ≤ 1/2 := by
  obtain ⟨l,u⟩ := abs_le.mp ht
  unfold bias spin
  rw [abs_le]
  split <;> constructor <;> linarith

omit [Fintype I] [DecidableEq I] in
lemma bias_ok {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) : |bias t x i| ≤ 1 :=
  (bias_half ht x i).trans (by norm_num)

omit [Fintype I] [DecidableEq I] in
lemma denom {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) (b : Bool) :
    (1:ℝ)/2 ≤ 1 + bias t x i * spin b := by
  obtain ⟨l,u⟩ := abs_le.mp (bias_half ht x i)
  cases b <;> norm_num [spin] <;> linarith

omit [Fintype I] [DecidableEq I] in
lemma ratio_bounds {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) (y : Cube I) :
    0 ≤ ratio t x i y ∧ ratio t x i y ≤ 3 := by
  have hd := denom ht x i (y i)
  have hh : 0 < 1 + bias t x i * spin (y i) := by linarith
  have hp : 0 ≤ velocity (perturb y) t i ∧ velocity (perturb y) t i ≤ 3/2 := by
    obtain ⟨l,u⟩ := abs_le.mp ht
    unfold velocity perturb spin
    split <;> constructor <;> linarith
  exact ⟨div_nonneg hp.1 hh.le,(div_le_iff₀ hh).mpr (by linarith [hp.2])⟩

theorem ratio_mean {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) :
    expect (bias t x) (ratio t x i) = 1 := by
  have e : avg (bias t x) i (ratio t x i) = fun _ => 1 := by
    funext y
    obtain ⟨l,u⟩ := abs_le.mp (bias_half ht x i)
    have h : 0 < 1+bias t x i := by linarith
    have h' : 0 < 1-bias t x i := by linarith
    simp only [avg,ratio,velocity,perturb,update_self,spin,ite_true,Bool.false_eq_true,
      ite_false,mul_one,mul_neg,← sub_eq_add_neg]
    field_simp
    ring
  rw [← exp_avg _ i,e,exp_const]

omit [Fintype I] [DecidableEq I] in
theorem atom_factor (x y : Cube I) (t : ℝ) (i : I) :
    atom (curve (perturb y)) x i t =
    (1+t*spin (x i))/2 * (1+bias t x i*spin (y i)) := by
  unfold atom curve perturb bias
  cases x i <;> cases y i <;> simp [spin] <;> ring

theorem factor (x y : Cube I) (t : ℝ) :
    mass (curve (perturb y)) x t =
      Fintype.card (Cube I) * mass (curve (fun _ => t)) x 0 *
        mass (curve (bias t x)) y 0 := by
  have hc : (Fintype.card (Cube I):ℝ) = ∏ _i : I, (2:ℝ) := by
    simp [Cube]
  unfold mass
  rw [hc,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [atom_factor]
  unfold atom curve
  ring

theorem speed_factor {t : ℝ} (ht : |t| ≤ 1) (x y : Cube I) (i : I) :
    speed (curve (perturb y)) (velocity (perturb y)) x i t * (1+t*spin (x i)) =
      mass (curve (perturb y)) x t * ratio t x i y := by
  have h : 0 < 1+bias t x i*spin (y i) := by linarith [denom ht x i (y i)]
  unfold speed mass ratio
  rw [← prod_erase_mul _ _ (mem_univ i),atom_factor]
  field_simp

variable (r : ℕ) (H : Family I)
def noisy (t : ℝ) (x y : Cube I) :=
  oddPart r H x + ∑ i, ratio t x i y * R r H i x

theorem noisy_mean {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) :
    expect (bias t x) (noisy r H t x) = G r H x := by
  unfold noisy
  rw [exp_add,exp_const,exp_sum]
  unfold G
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [mul_comm _ (R r H i x),exp_mul,ratio_mean ht,mul_one]

theorem noisy_grad {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) (i : I) (y : Cube I) :
    |grad i (noisy r H t x) y| ≤ 3 * 2^r * deg H i := by
  unfold grad noisy
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single i]
  · rw [← sub_mul,abs_mul,mul_assoc]
    apply mul_le_mul _ (R_total r H i x) (abs_nonneg _) (by norm_num)
    rw [abs_le]
    obtain ⟨l,u⟩ := ratio_bounds ht x i (update y i true)
    obtain ⟨l',u'⟩ := ratio_bounds ht x i (update y i false)
    constructor <;> linarith
  · intro j _ hj
    simp [ratio,velocity,perturb,hj]
  · simp

def meanAbs (t : ℝ) (x : Cube I) :=
  expect (bias t x) (fun y => |noisy r H t x y|)

theorem noisy_second {t : ℝ} (ht : |t| ≤ 1) (x : Cube I) :
    meanAbs r H t x ^ 2 ≤ G r H x ^ 2 + (3 * (2:ℝ)^r)^2 * Dsq H := by
  have h := bounded_variance (bias_ok ht x) _ _ (noisy_grad r H ht x)
  rw [noisy_mean r H ht] at h
  simp only [mul_pow,← mul_sum] at h
  have c := cs (bias_ok ht x) (fun y => |noisy r H t x y|) (fun _ => 1)
  simp only [mul_one,sq_abs,one_pow,exp_const] at c
  apply c.trans; simpa only [mul_pow,Dsq] using h

theorem noisy_formula {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) (y : Cube I) :
    perturbed r H y s t = ∑ x, mass (curve (perturb y)) x t *
      (noisy r H t x y * mismatch r H s x) := by
  apply sum_congr rfl
  intro x _
  have h (i : I) : speed (curve (perturb y)) (velocity (perturb y)) x i t *
      correction (evenPart r H) (oddPart r H) s t i x =
      mass (curve (perturb y)) x t * ((ratio t x i y * R r H i x) * mismatch r H s x) := by
    unfold correction R mismatch
    rw [← mul_assoc,← mul_assoc,speed_factor ht]
    ring
  simp_rw [h,← mul_sum,← sum_mul]
  unfold noisy mismatch
  ring

theorem noisy_joint {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) :
    joint r H s t ≤ Fintype.card (Cube I) *
      common t (fun x => meanAbs r H t x * |mismatch r H s x|) := by
  unfold joint
  simp_rw [noisy_formula r H ht]
  apply (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  unfold common expect
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  unfold meanAbs expect
  dsimp only
  rw [sum_mul,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have hn := mass_nonneg (curve (fun _ : I => t)) 0 (by simpa [curve] using
    (show ∀ _ : I, |t| ≤ 1 from fun _ => ht)) x
  have hb := mass_nonneg (curve (bias t x)) 0 (by simpa [curve] using bias_ok ht x) y
  rw [factor,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) hb),
    abs_mul]
  exact le_of_eq (by ring)

end ExactSplit
