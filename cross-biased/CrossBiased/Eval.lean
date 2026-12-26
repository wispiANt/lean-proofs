module

public import CrossBiased.Poly

@[expose] public section
open Finset
noncomputable section
namespace CrossBiased.Poly

def lin (x : ℝ) (u : Lin) := (u.1 : ℝ)+u.2*x
def eval (x : ℝ) : Coeff → ℝ
  | [] => 0
  | a::as => a+x*eval x as

variable {x : ℝ}

theorem eval_nonneg (hx : 0 ≤ x) (F : Coeff) : 0 ≤ eval x F := by
  induction F with
  | nil => simp [eval]
  | cons a as ih => rw [eval]; positivity

theorem eval_weak (hx : 0 ≤ x) {F G : Coeff} (h : weak F G = true) : eval x F ≤ eval x G := by
  induction F generalizing G with
  | nil => exact eval_nonneg hx G
  | cons a as ih =>
    cases G with
    | nil => simp [weak] at h
    | cons b bs =>
      simp only [weak,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [eval,eval]
      exact add_le_add (by exact_mod_cast h.1) (mul_le_mul_of_nonneg_left (ih h.2) hx)

theorem eval_strict (hx : 0 ≤ x) {F G : Coeff} (h : strict F G = true) : eval x F < eval x G := by
  cases F <;> cases G <;> simp [strict] at h
  rw [eval,eval]
  exact add_lt_add_of_lt_of_le (by exact_mod_cast h.1) (mul_le_mul_of_nonneg_left (eval_weak hx h.2) hx)

theorem eval_add (x : ℝ) (F G : Coeff) : eval x (add F G) = eval x F + eval x G := by
  induction F generalizing G with
  | nil => simp [add,eval]
  | cons a as ih => cases G <;> simp [add,eval,ih]; ring

theorem eval_scale (x : ℝ) (k : ℕ) (F : Coeff) : eval x (scale k F) = k*eval x F := by
  induction F with
  | nil => simp [scale,eval]
  | cons a as ih => simp [scale,eval,ih]; ring

theorem eval_mul (x : ℝ) (u : Lin) (F : Coeff) :
    eval x (mul u F) = lin x u * eval x F := by
  simp [mul,eval_add,eval,eval_scale,lin]
  ring

theorem eval_times (x : ℝ) (u : Lin) (F : Coeff) (n : ℕ) :
    eval x (times u F n) = lin x u ^ n * eval x F := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,eval_mul,ih,pow_succ]; ring

theorem eval_horner (x : ℝ) (A B : Lin) (n : ℕ) (f : ℕ → ℕ) :
    eval x (horner A B n f) =
      ∑ i ∈ range (n+1), (f i : ℝ)*lin x A^i*lin x B^(n-i) := by
  induction n generalizing f with
  | zero => simp [horner,eval]
  | succ n ih =>
    rw [horner,eval_add,eval_scale,eval_times,eval_mul,sum_range_succ',ih,mul_sum,add_comm]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [Nat.add_sub_add_right,pow_succ]
      ring
    · simp [eval]

def expect (z : ℝ) (n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range (n+1), (f i : ℝ)*bin n z i

theorem eval_law {x z H : ℝ} {A B : Lin} (ha : lin x A = z*H)
    (hb : lin x B = (1-z)*H) (n : ℕ) (f : ℕ → ℕ) :
    eval x (law A B n f) = expect z n f * H^n := by
  rw [law,eval_horner,expect,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [ha,hb,Certificate.choose,← Nat.choose_eq_factorial_div_factorial h,
    Nat.cast_mul,bin,atom,mul_pow,mul_pow]
  have he : H^i*H^(n-i) = H^n := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [← he]
  ring

def excess (k r : ℕ) (z : ℝ) := expect z (2*k) (fun i => i-r)
def six (z : ℝ) := expect z 6 (fun i => if 4 ≤ i then 1 else 0)

theorem compare_eval {z : ℝ} {A B U V W : Lin} {m k r : ℕ}
    (hx : 0 ≤ x) (hm : 0 < m) (hk : 3 ≤ k)
    (ha : lin x A = z*lin x (m,m)) (hb : lin x B = (1-z)*lin x (m,m))
    (h : compare A B m k r U V W = true) :
    lin x U * lin x (m,m) * excess k r z < lin x V * lin x W * six z := by
  have hp : 0 < lin x (m,m) := by unfold lin; dsimp; positivity
  have he := eval_strict hx h
  simp only [eval_mul,eval_times,eval_law ha hb] at he
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hp.le (2*k))
  unfold excess six
  have e : lin x (m,m)^(2*k-6)*lin x (m,m)^6 = lin x (m,m)^(2*k) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [← e] at he ⊢
  linarith only [he]

theorem rectangle_p {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 21) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 2/5) : 3*excess k k p < 20*(1-2*p)*six p := by
  have h := Certificate.checked first_checked (show k-3 < 19 by omega)
  rw [Nat.sub_add_cancel hk] at h
  let x := (2-5*p)/(5*p)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have ha : lin x (2,0) = p*lin x (5,5) := by
    norm_num [lin,x]
    field_simp
    ring
  have hb : lin x (3,5) = (1-p)*lin x (5,5) := by
    norm_num [lin] at ha ⊢
    linarith
  have he := compare_eval hx (by decide : 0 < 5) hk ha hb h
  have hw : lin x (1,5) = (1-2*p)*lin x (5,5) := by
    norm_num [lin] at ha ⊢
    linarith
  rw [hw] at he
  norm_num [lin] at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+x)*(5+5*x) by positivity)
  linarith only [he]

theorem rectangle_q {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 21) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1/2) : 20*excess k (k+1) q < 3*k*six q := by
  have h := Certificate.checked second_checked (show k-3 < 19 by omega)
  rw [Nat.sub_add_cancel hk] at h
  let x := (1-2*q)/(2*q)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have ha : lin x (1,0) = q*lin x (2,2) := by
    norm_num [lin,x]
    field_simp
    ring
  have hb : lin x (1,2) = (1-q)*lin x (2,2) := by
    norm_num [lin] at ha ⊢
    linarith
  have he := compare_eval hx (by decide : 0 < 2) hk ha hb h
  norm_num [lin] at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+x)*(2+2*x) by positivity)
  linarith only [he]

def tilt (k : ℕ) (z : ℝ) := (slope k : ℝ)*(16*z-7)

theorem slope_le (k : ℕ) : slope k ≤ 12 := by unfold slope; split_ifs <;> decide

theorem middle_bound {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 15) {p : ℝ}
    (hp : 2/5 < p) (hp' : p ≤ 19/40) :
    (32-tilt k p)*excess k k p < (32+tilt k p)*(1+k*(1-2*p))*six p := by
  have h := Certificate.checked middle_checked (show k-3 < 13 by omega)
  rw [Nat.sub_add_cancel hk] at h
  let x := (19-40*p)/(40*p-16)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have ha : lin x (19,16) = p*lin x (40,40) := by
    have hpos : 0 < 40*p-16 := by linarith
    norm_num [lin,x]
    field_simp
    ring
  have hb : lin x (21,24) = (1-p)*lin x (40,40) := by
    norm_num [lin] at ha ⊢
    linarith
  have he := compare_eval hx (by decide : 0 < 40) hk ha hb h
  have hs : 24*slope k ≤ 1280 := by have := slope_le k; omega
  have hu : lin x (1280-24*slope k,1280+24*slope k) = (32-tilt k p)*lin x (40,40) := by
    norm_num [lin,tilt,Nat.cast_sub hs] at ha ⊢
    linarith only [congrArg (fun z : ℝ => (slope k : ℝ)*z) ha]
  have hv : lin x (1280+24*slope k,1280-24*slope k) = (32+tilt k p)*lin x (40,40) := by
    norm_num [lin,tilt,Nat.cast_sub hs] at ha ⊢
    linarith only [congrArg (fun z : ℝ => (slope k : ℝ)*z) ha]
  have hw : lin x (40+2*k,40+8*k) = (1+k*(1-2*p))*lin x (40,40) := by
    norm_num [lin] at ha ⊢
    linarith only [congrArg (fun z : ℝ => (k : ℝ)*z) ha]
  rw [hu,hv,hw] at he
  have hd : 0 < lin x (40,40) := by norm_num [lin]; positivity
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (lin x (40,40)))
  linarith only [he]
end CrossBiased.Poly
