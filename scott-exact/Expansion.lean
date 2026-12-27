module

public import Counts
public import Moments

@[expose] public section

noncomputable section
open Finset TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]

def χ (T : Finset I) (x : Cube I) := ∏ i ∈ T, spin (x i)
def perturb (x : Cube I) (i : I) := spin (x i) / 4

theorem total_mass (a : I → ℝ) : ∑ x, mass (curve a) x 0 = 1 := by
  let f := fun i (b : Bool) => (1 + curve a 0 i * spin b) / 2
  change ∑ x : Cube I, ∏ i, f i (x i) = 1
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  norm_num [f,spin]
  ring

theorem edge (a : I → ℝ) (b : Bool) (e : Finset I) :
    ∑ x : Cube I, mass (curve a) x 0 * (if ∀ i ∈ e, x i = b then (1:ℝ) else 0) =
    ∏ i ∈ e, ((1+a i*spin b)/2) := by
  let f := fun i (c : Bool) => ((1+a i*spin c)/2) *
    (if i ∈ e then (if c = b then 1 else 0) else 1)
  calc
    _ = ∑ x : Cube I, ∏ i, f i (x i) := by
      apply sum_congr rfl
      intro x _
      unfold f
      rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_ite_zero]
      simp [mass,atom,curve]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
      rw [← univ_inter e,← prod_ite_mem]
      apply prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ e <;> cases b <;> norm_num [f,hi,spin] <;> ring

variable (r : ℕ) (H : Family I)
theorem mean_count (hu : ∀ e ∈ H, e.card = r) (a : I → ℝ) (b : Bool) :
    ∑ x, mass (curve a) x 0 * (count r H b x : ℝ) =
      ∑ e ∈ H, ∏ i ∈ e, (1 + a i * spin b) := by
  simp only [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← sum_boole,
    mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simp_rw [mul_left_comm (mass _ _ _) ((2:ℝ)^r)]
  rw [← mul_sum,edge,prod_div_distrib,prod_const,hu e he]
  field_simp
  simp [mul_comm]

def degree (T : Finset I) : ℝ := (H.filter (T ⊆ ·)).card

theorem expand (hu : ∀ e ∈ H, e.card = r) (x : Cube I) (b : Bool) :
    ∑ y, mass (curve (perturb x)) y 0 * (count r H b y : ℝ) =
      ∑ T : Finset I, degree H T * (spin b / 4)^T.card * χ T x := by
  rw [mean_count r H hu]
  simp_rw [degree, ← sum_boole, sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset I)))]
  apply sum_congr rfl
  intro e _
  rw [prod_one_add]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [← sum_filter, show univ.filter (· ⊆ e) = e.powerset by ext; simp]
  apply sum_congr rfl
  intro T _
  unfold χ
  rw [← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold perturb
  ring

def coeff (T : Finset I) :=
  if T = ∅ then 0 else degree H T * (((1:ℝ)/4)^T.card + (-1/4:ℝ)^T.card)/2

def Y (x : Cube I) := midpoint r H (perturb x)

theorem expansion (hu : ∀ e ∈ H, e.card = r) (x : Cube I) :
    Y r H x = ∑ T, coeff H T * χ T x := by
  unfold Y midpoint evenPart
  simp_rw [mul_sub,mul_div_assoc',mul_add]
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,expand r H hu,expand r H hu,
    ← sum_mul,total_mass,one_mul,← sum_add_distrib,sum_div]
  conv_lhs => rhs; rw [← show (∑ T : Finset I, if T = ∅ then (H.card:ℝ) else 0) =
      H.card by simp]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : T = ∅
  · simp [h,coeff,degree,χ]
  · simp [h,coeff,spin]; ring

theorem lowY (hu : ∀ e ∈ H, e.card = r) : Low univ r (Y r H) := by
  rw [funext (expansion r H hu)]
  suffices h : ∀ F : Finset (Finset I), Low univ r (fun x => ∑ T ∈ F, coeff H T * χ T x) from h _
  intro F
  induction F using Finset.induction_on with
  | empty => simpa using low_const (univ : Finset I) r 0
  | @insert T F ht ih =>
    simp only [sum_insert ht]
    apply Low.add _ ih
    by_cases h : T.card ≤ r
    · exact Low.term _ _ (subset_univ _) h
    have he : H.filter (T ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      exact h ((card_le_card hs).trans_eq (hu e he))
    have hc : coeff H T = 0 := by simp [coeff,degree,he]
    simpa [hc] using low_const (univ : Finset I) r 0

theorem orthogonal (T S : Finset I) :
    ∑ x, χ T x * χ S x = if T = S then (Fintype.card (Cube I):ℝ) else 0 := by
  by_cases h : T = S
  · subst S
    have hχ (x : Cube I) : χ T x * χ T x = 1 := by
      unfold χ
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases x i <;> simp [spin]
    simp [hχ]
  rw [ite_eq_right h]
  let f := fun i b => (if i ∈ T then spin b else 1) * (if i ∈ S then spin b else 1)
  have eq (x : Cube I) : χ T x * χ S x = ∏ i, f i (x i) := by
    simp only [f,prod_mul_distrib,prod_ite_mem,univ_inter,χ]
  simp_rw [eq]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.sum_bool]
  by_cases ht : i ∈ T <;> by_cases hs : i ∈ S <;> simp [ht,hs,spin,f] at hi ⊢

theorem projection (hu : ∀ e ∈ H, e.card = r) (S : Finset I) :
    ∑ x, Y r H x * χ S x = coeff H S * Fintype.card (Cube I) := by
  simp_rw [expansion r H hu, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonal,mul_ite,mul_zero]
  simp

theorem mean_zero (hu : ∀ e ∈ H, e.card = r) : ∑ x, Y r H x = 0 := by
  simpa [χ,coeff] using projection r H hu ∅

theorem parseval (hu : ∀ e ∈ H, e.card = r) :
    moment (Y r H) 2 = (Fintype.card (Cube I):ℝ) * ∑ T, coeff H T ^ 2 := by
  unfold moment
  simp only [sq]
  conv_lhs =>
    arg 2
    ext x
    rhs
    rw [expansion r H hu]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp_rw [mul_left_comm (Y r H _) (coeff H T),← mul_sum,projection r H hu]
  ring

def Wsq := ∑ T : Finset I with T.card = 2, degree H T ^ 2

theorem pair_gain (hu : ∀ e ∈ H, e.card = r) :
    (Fintype.card (Cube I):ℝ)^2 * Wsq H ≤
      256 * 9^r * (∑ x, |Y r H x|)^2 := by
  have hw : Wsq H ≤ 256 * ∑ T, coeff H T ^ 2 := by
    rw [mul_sum]
    unfold Wsq
    rw [sum_filter]
    apply sum_le_sum
    intro T _
    by_cases ht : T.card = 2
    · have hn : T ≠ ∅ := by intro e; simp [e] at ht
      simp [ht,hn,coeff]
      exact le_of_eq (by ring)
    rw [ite_eq_right ht]
    positivity
  have f := first (lowY r H hu)
  rw [parseval r H hu] at f
  linarith only [f,mul_le_mul_of_nonneg_left hw (sq_nonneg (Fintype.card (Cube I):ℝ))]

theorem pair_necessary (hr : 0 < r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    (bad : ¬ Good r H) :
    (Fintype.card (Cube I):ℝ)^2 * Wsq H ≤
      1024 * 9^r * (∑ x, |remainder r H (perturb x)|)^2 := by
  have ha (x : Cube I) (i : I) : |perturb x i| ≤ 1/4 := by
    unfold perturb
    cases x i <;> norm_num [spin]
  have hb (x : Cube I) : |Y r H x| ≤ Y r H x + 2 * |remainder r H (perturb x)| := by
    have h := necessary r H hr hu hm bad _ (ha x)
    change 1 ≤ Y r H x + _ at h
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (remainder r H (perturb x)),
      le_abs_self (remainder r H (perturb x))]
  have hs := sum_le_sum (s := univ) fun x _ => hb x
  rw [sum_add_distrib,mean_zero r H hu,zero_add,← mul_sum] at hs
  apply le_trans (pair_gain r H hu)
  calc
    _ ≤ 256 * 9^r * (2 * ∑ x, |remainder r H (perturb x)|)^2 := by gcongr
    _ = _ := by ring

end ExactSplit
