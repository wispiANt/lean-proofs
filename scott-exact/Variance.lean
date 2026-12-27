module

public import ExactEnvelope

@[expose] public section

noncomputable section
open Finset Function
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ)

def avg (i : I) (f : Cube I → ℝ) (x : Cube I) :=
  (1+a i)/2 * f (update x i true) + (1-a i)/2 * f (update x i false)

lemma exp_add (f g : Cube I → ℝ) :
    expect a (fun x => f x + g x) = expect a f + expect a g := by
  simp [expect,mul_add,sum_add_distrib]

lemma exp_sub (f g : Cube I → ℝ) :
    expect a (fun x => f x - g x) = expect a f - expect a g := by
  simp [expect,mul_sub,sum_sub_distrib]

lemma exp_const (c : ℝ) : expect a (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul,total_mass,one_mul]

lemma exp_mul (c : ℝ) (f : Cube I → ℝ) :
    expect a (fun x => c * f x) = c * expect a f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {a}
lemma exp_le (ha : ∀ i, |a i| ≤ 1) {f g : Cube I → ℝ} (h : ∀ x, f x ≤ g x) :
    expect a f ≤ expect a g := by
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x)
    (mass_nonneg _ _ (by simpa [curve] using ha) x)

variable (a)
lemma exp_avg (i : I) (f : Cube I → ℝ) : expect a (avg a i f) = expect a f := by
  let p := mass (curve a)
  let F := fun (g : Cube I → ℝ) x => p x 0 * g x
  have aux (g : Cube I → ℝ) (x : Cube I) :
      F g x + F g (toggle i x) =
      (∏ j ∈ univ.erase i, atom (curve a) x j 0) * avg a i g x := by
    have eq (b : Bool) : F g (update x i b) =
        (∏ j ∈ univ.erase i, atom (curve a) x j 0) * ((1+a i*spin b)/2) * g (update x i b) := by
      unfold F p mass
      rw [← prod_erase_mul _ _ (mem_univ i)]
      congr 2
      · apply prod_congr rfl
        intro j hj
        simp [atom,update_of_ne (mem_erase.mp hj).1]
      · simp [atom,curve]
    have h : F g x + F g (toggle i x) = F g (update x i true) + F g (update x i false) := by
      change _ + F g (update x i (!(x i))) = _
      cases hx : x i
      · have he : update x i false = x := by rw [← hx]; simp
        simp [he,add_comm]
      · have he : update x i true = x := by rw [← hx]; simp
        simp [he]
    rw [h,eq,eq]
    simp [avg,spin]
    ring
  have h (x : Cube I) : F (avg a i f) x + F (avg a i f) (toggle i x) =
      F f x + F f (toggle i x) := by
    rw [aux,aux]
    simp only [avg,update_idem]
    ring
  have hh := sum_congr (s₁ := univ) rfl fun x _ => h x
  rw [sum_add_distrib,sum_add_distrib,(toggle i).sum_comp,(toggle i).sum_comp] at hh
  change ∑ x, F (avg a i f) x = ∑ x, F f x
  linarith only [hh]

def grad (i : I) (f : Cube I → ℝ) (x : Cube I) :=
  f (update x i true) - f (update x i false)

variable {a}
omit [Fintype I] in
lemma avg_sq (ha : ∀ i, |a i| ≤ 1) (i : I) (f : Cube I → ℝ) (x : Cube I) :
    (avg a i f x)^2 ≤ avg a i (fun y => f y ^ 2) x := by
  obtain ⟨l,u⟩ := abs_le.mp (ha i)
  have hh := mul_nonneg (show 0 ≤ 1 - a i ^ 2 by nlinarith)
    (sq_nonneg (grad i f x))
  unfold grad at hh
  unfold avg
  linarith only [hh]

def weight (a : I → ℝ) (i : I) := (1+a i)/2*((1-a i)/2)

omit [Fintype I] [DecidableEq I] in
lemma weight_bounds (ha : ∀ i, |a i| ≤ 1) (i : I) :
    0 ≤ weight a i ∧ weight a i ≤ 1 := by
  unfold weight
  obtain ⟨l,u⟩ := abs_le.mp (ha i)
  constructor <;> nlinarith [sq_nonneg (a i)]

lemma variance_step (ha : ∀ i, |a i| ≤ 1) (i : I) (f : Cube I → ℝ) :
    expect a (fun x => f x ^ 2) ≤ expect a (fun x => avg a i f x ^ 2) +
      weight a i * expect a (fun x => grad i f x ^ 2) := by
  rw [← exp_avg a i (fun x => f x ^ 2),← exp_mul,← exp_add]
  apply exp_le ha
  intro x
  simp only [avg,grad,weight]
  exact le_of_eq (by ring)

lemma grad_contract (ha : ∀ i, |a i| ≤ 1) {i j : I} (hne : j ≠ i) (f : Cube I → ℝ) :
    expect a (fun x => grad j (avg a i f) x ^ 2) ≤ expect a (fun x => grad j f x ^ 2) := by
  rw [← exp_avg a i (fun x => grad j f x ^ 2)]
  apply exp_le ha
  intro x
  have h : grad j (avg a i f) x = avg a i (grad j f) x := by
    simp only [grad,avg,update_comm hne]
    ring
  rw [h]
  exact avg_sq ha i _ _

theorem poincare (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) :
    expect a (fun x => f x ^ 2) ≤ (expect a f)^2 +
      ∑ i, weight a i * expect a (fun x => grad i f x ^ 2) := by
  suffices h : ∀ (S : Finset I) (g : Cube I → ℝ),
      (∀ x y : Cube I, (∀ i ∈ S, x i = y i) → g x = g y) →
      expect a (fun x => g x ^ 2) ≤ (expect a g)^2 +
      ∑ i ∈ S, weight a i * expect a (fun x => grad i g x ^ 2) by
    exact h univ f fun x y e => congrArg f (funext fun i => e i (mem_univ _))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    have eq : g = fun _ => g (fun _ => false) :=
      funext fun x => hg x _ (by simp)
    conv => lhs; arg 2; ext x; rw [eq]
    conv => rhs; lhs; lhs; rw [eq]
    simp [exp_const]
  | @insert i S hi ih =>
    intro g hg
    have ha' : ∀ x y : Cube I, (∀ j ∈ S, x j = y j) → avg a i g x = avg a i g y := by
      intro x y h
      have e (b : Bool) : g (update x i b) = g (update y i b) := by
        apply hg
        intro j hj
        by_cases hj' : j = i
        · simp [hj']
        simp [hj',h j ((mem_insert.mp hj).resolve_left hj')]
      unfold avg
      rw [e,e]
    have hv := ih _ ha'
    rw [exp_avg] at hv
    rw [sum_insert hi,add_comm (weight a i * _),← add_assoc]
    apply (variance_step ha i g).trans
    apply add_le_add_left
    apply hv.trans
    exact add_le_add le_rfl (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (grad_contract ha (by rintro rfl; contradiction) g)
        (weight_bounds ha j).1)

theorem bounded_variance (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) (b : I → ℝ)
    (hb : ∀ i x, |grad i f x| ≤ b i) :
    expect a (fun x => f x ^ 2) ≤ (expect a f)^2 + ∑ i, b i ^ 2 := by
  apply (poincare ha f).trans
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  have h : expect a (fun x => grad i f x ^ 2) ≤ expect a (fun _ => b i^2) := by
    apply exp_le ha
    intro x
    rw [← sq_abs]
    gcongr
    exact hb i x
  rw [exp_const] at h
  exact (mul_le_mul_of_nonneg_left h (weight_bounds ha i).1).trans
    (mul_le_of_le_one_left (sq_nonneg _) (weight_bounds ha i).2)

omit [Fintype I] in
lemma squared_grad (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) (b : I → ℝ)
    (hb : ∀ i x, |grad i f x| ≤ b i) (i : I) (x : Cube I) :
    weight a i * grad i (fun y => f y^2) x ^ 2 ≤
      2 * b i^2 * avg a i (fun y => f y^2) x := by
  let u := f (update x i true)
  let v := f (update x i false)
  have h : (u-v)^2 ≤ b i^2 := by rw [← sq_abs]; gcongr; exact hb i x
  have hw := (weight_bounds ha i).1
  have e : weight a i * (u^2+v^2) ≤ avg a i (fun y => f y^2) x := by
    change _ ≤ (1+a i)/2*u^2 + (1-a i)/2*v^2
    unfold weight
    linarith only [sq_nonneg ((1+a i)*u),sq_nonneg ((1-a i)*v)]
  change weight a i * (u^2-v^2)^2 ≤ _
  calc
    _ = (u-v)^2 * (weight a i * (u+v)^2) := by ring
    _ ≤ b i^2 * (weight a i * (2*(u^2+v^2))) := by
      gcongr
      nlinarith [sq_nonneg (u-v)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (b i))]

theorem fourth_variance (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) (b : I → ℝ)
    (hb : ∀ i x, |grad i f x| ≤ b i) :
    expect a (fun x => f x ^ 4) ≤ (expect a (fun x => f x^2))^2 +
      2 * (∑ i, b i ^ 2) * expect a (fun x => f x^2) := by
  have h := poincare ha (fun x => f x^2)
  simp only [← pow_mul,show 2*2 = 4 by decide] at h
  apply h.trans
  apply add_le_add_right
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  have h' := exp_le ha (squared_grad ha f b hb i)
  rw [exp_mul,exp_mul,exp_avg] at h'
  exact h'

omit [Fintype I] in
lemma fourth_grad (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) (b : I → ℝ)
    (hb : ∀ i x, |grad i f x| ≤ b i) (i : I) (x : Cube I) :
    weight a i * grad i (fun y => f y^4) x ^ 2 ≤
      16 * b i^2 * avg a i (fun y => f y^6) x := by
  let u := f (update x i true)
  let v := f (update x i false)
  have h : (u-v)^2 ≤ b i^2 := by rw [← sq_abs]; gcongr; exact hb i x
  have hw := (weight_bounds ha i).1
  have e : weight a i * (u^6+v^6) ≤ avg a i (fun y => f y^6) x := by
    change _ ≤ (1+a i)/2*u^6 + (1-a i)/2*v^6
    unfold weight
    linarith only [sq_nonneg ((1+a i)*u^3),sq_nonneg ((1-a i)*v^3)]
  have p : ((u+v)*(u^2+v^2))^2 ≤ 16*(u^6+v^6) := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (u+v)^2 ≤ 2*(u^2+v^2) by nlinarith [sq_nonneg (u-v)])
      (sq_nonneg _))
    linarith only [mul_nonneg (sq_nonneg (u^2-v^2)) (add_nonneg (sq_nonneg u) (sq_nonneg v)),
      show 0 ≤ u^6 + v^6 by positivity]
  change weight a i * (u^4-v^4)^2 ≤ _
  calc
    _ = (u-v)^2 * (weight a i * ((u+v)*(u^2+v^2))^2) := by ring
    _ ≤ b i^2 * (weight a i * (16*(u^6+v^6))) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (b i))]

theorem eighth (ha : ∀ i, |a i| ≤ 1) (f : Cube I → ℝ) (b : I → ℝ)
    (hb : ∀ i x, |grad i f x| ≤ b i) (hf : expect a f = 0) :
    expect a (fun x => f x ^ 8) ≤ 786 * (∑ i, b i ^ 2)^4 := by
  let B := ∑ i, b i^2
  let M := fun n : ℕ => expect a (fun x => f x^n)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : M 2 ≤ B := by simpa [hf] using bounded_variance ha f b hb
  have nn (k : ℕ) : 0 ≤ M (2*k) := by
    rw [← exp_const a 0]
    apply exp_le ha
    intro x
    rw [mul_comm, pow_mul]
    exact sq_nonneg _
  have h₄ : M 4 ≤ 3*B^2 := by
    apply (fourth_variance ha f b hb).trans
    change M 2 ^ 2 + 2 * B * M 2 ≤ _
    have : 0 ≤ M 2 := nn 1
    nlinarith
  have h₈ : M 8 ≤ M 4 ^ 2 + 16 * B * M 6 := by
    have h := poincare ha (fun x => f x^4)
    simp only [← pow_mul,show 4*2 = 8 by decide] at h
    apply h.trans
    apply add_le_add_right
    unfold B
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    have h' := exp_le ha (fourth_grad ha f b hb i)
    rw [exp_mul,exp_mul,exp_avg] at h'
    exact h'
  have mix : 32 * B * M 6 ≤ M 8 + 256 * B^2 * M 4 := by
    unfold M
    rw [← exp_mul,← exp_mul,← exp_add]
    apply exp_le ha
    intro x
    linarith only [sq_nonneg (f x^4 - 16*B*f x^2)]
  have n4 : 0 ≤ M 4 := nn 2
  change M 8 ≤ 786 * B^4
  linarith only [h₈,mix,show M 4 ^ 2 ≤ (3*B^2)^2 by gcongr,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg B)]

end ExactSplit
