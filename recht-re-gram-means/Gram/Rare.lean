module

public import Gram.Fresh

@[expose] public section

set_option linter.unusedSectionVars false
open Real
noncomputable section
namespace Gram.Rare
open Strings.Pair

structure Size (N m : ℕ) : Prop where
  two : 2 ≤ m
  small : 262144 * m^2 ≤ N

variable {N m : ℕ}
def H (N : ℕ) := √N / 64
def W (N m k : ℕ) : ℝ := if k = 0 then 64 else if k < m then 1 else 1 / (2*H N)
def c (m : ℕ) := 1 + 1/(2*(m:ℝ))
def growth (m l : ℕ) := 1 + (l:ℝ)/m

namespace Size
variable (s : Size N m)
include s

lemma big : 4096 ≤ N := by nlinarith [s.two,s.small]
lemma pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := s.big; omega)
lemma mp : (2:ℝ) ≤ m := by exact_mod_cast s.two
lemma mn : m ≤ N := by nlinarith [s.two,s.small]
lemma small' : 262144 * (m:ℝ)^2 ≤ N := by exact_mod_cast s.small
lemma H1 : 1 ≤ H N := by
  have e : (4096:ℝ) ≤ N := by exact_mod_cast s.big
  unfold H
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N),Real.sqrt_nonneg (N:ℝ)]
lemma wp (k : ℕ) : 0 < W N m k := by
  have hp : 0 < H N := by linarith [s.H1]
  unfold W; split_ifs <;> positivity
lemma w64 (k : ℕ) : W N m k ≤ 64 := by
  unfold W
  split_ifs <;> norm_num1
  all_goals rw [div_le_iff₀ (by linarith [s.H1] : 0 < 2*H N)]; linarith [s.H1]
lemma w1 {k : ℕ} (hk : k < m) : 1 ≤ W N m k := by
  unfold W; split_ifs <;> norm_num
lemma c1 : 1 ≤ c m := by unfold c; exact le_add_of_nonneg_right (by positivity)
lemma c2 : c m ≤ 2 := by
  unfold c
  have hp := s.mp
  have e : 1/(2*(m:ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith
lemma growth2 {l : ℕ} (hl : l ≤ m) : growth m l ≤ 2 := by
  have hp : (0:ℝ) < m := by linarith [s.mp]
  unfold growth
  linarith [(div_le_one hp).mpr (by exact_mod_cast hl : (l:ℝ) ≤ m)]
lemma grows {l : ℕ} (hl : l ≤ m) : growth m l * c m ≤ growth m (l+1) := by
  have hp : (0:ℝ) < m := by linarith [s.mp]
  unfold c
  rw [mul_add, mul_one]
  have e : growth m (l+1) = growth m l + 1/(m:ℝ) := by
    unfold growth; push_cast; ring
  rw [e]
  apply add_le_add_right
  field_simp
  linarith [s.growth2 hl]

def params : Params where
  a k := if k+1 = m then 1/8 else 1/(8*(m:ℝ))
  u k := if k = 0 then 64 else if k+1 = m then H N else 1
  ap k := by have hp : (0:ℝ) < m := by linarith [s.mp]
             split <;> positivity
  up k := by have hp : 0 < H N := by linarith [s.H1]
             split_ifs <;> positivity

lemma ratio : 40000*(m:ℝ)/N ≤ 1/(4*(m:ℝ)) := by
  have hp := s.pos
  have hm : (0:ℝ) < m := by linarith [s.mp]
  field_simp
  nlinarith [s.small']

lemma earlier {k : ℕ} (hk : k+1 ≠ m) :
    s.params.u k ≤ 64 ∧ s.params.a k = 1/(8*(m:ℝ)) := by
  simp only [params,hk,ite_false]
  split <;> norm_num

lemma incoming {k : ℕ} (hk : k < m) :
    prev (inc s.params (W N m)) k / N ≤ 40000 * (m:ℝ)/N * W N m k := by
  have hN := s.pos
  have hm := s.mp
  cases k with
  | zero => rw [prev,zero_div]; exact mul_nonneg (by positivity) (s.wp _).le
  | succ k =>
    obtain ⟨hu,ha⟩ := s.earlier (show k+1 ≠ m by omega)
    rw [prev, inc, ha, div_mul_eq_mul_div _ (N:ℝ)]
    apply div_le_div_of_nonneg_right _ hN.le
    have h1 := mul_le_mul hu (s.w64 k) (s.wp k).le (by norm_num)
    have hu2 : s.params.u k ^ 2 ≤ 4096 := by nlinarith [s.params.up k]
    have hw := s.w1 hk
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu2
      (show 0 ≤ 8*(m:ℝ) by linarith)) (s.wp (k+1)).le
    rw [one_div, div_inv_eq_mul]
    nlinarith [le_mul_of_one_le_right (show 0 ≤ (m:ℝ) by positivity) hw]

lemma send {k : ℕ} (hk : k < m) :
    out s.params (W N m) k ≤ (1 + 1/(8*(m:ℝ))) * W N m k := by
  have hm := s.mp
  have hp : 0 < H N := by linarith [s.H1]
  by_cases he : k+1 = m
  · have hk' : k ≠ 0 := by have := s.two; omega
    simp only [out,params,he, hk',hk, W,ite_false,ite_true, show m ≠ 0 by omega,lt_self_iff_false]
    have hh : H N * (1/(2*H N)) = 1/2 := by field_simp
    linarith [s.two,show 0 ≤ 1/(8*(m:ℝ)) by positivity]
  · have hl : k+1 < m := by omega
    simp only [out,params,he, hk, hl, W,ite_false,ite_true,Nat.succ_ne_zero]
    split <;> exact le_of_eq (by ring)

lemma incoming_top {k : ℕ} (hk : m ≤ k) :
    prev (inc s.params (W N m)) k / N ≤ W N m k := by
  have hN := s.pos
  have hm := s.mp
  have hp : 0 < H N := by linarith [s.H1]
  have ht := s.two
  cases k with
  | zero => omega
  | succ k =>
    have hk' : k ≠ 0 := by omega
    rw [prev,inc,div_le_iff₀ hN]
    by_cases he : k+1 = m
    · have hl : k < m := by omega
      simp only [params,W,hk',hl,ite_false,ite_true, show m ≠ 0 by omega,he,lt_self_iff_false]
      have e : H N ^ 2 = N / (4096 : ℝ) := by
        unfold H; rw [div_pow, sq_sqrt (by positivity)]; norm_num
      field_simp
      nlinarith
    · have hl : ¬k < m := by omega
      simp only [params,W,hk',hl,ite_false,Nat.succ_ne_zero,he,not_lt.mpr hk]
      field_simp
      nlinarith [s.small']


lemma row (k : ℕ) :
    update s.params N m (W N m) k ≤ c m * W N m k := by
  rw [update]
  split
  next hk =>
    have hr : ((N-k : ℕ) : ℝ)/N ≤ 1 := (div_le_one s.pos).mpr
      (by exact_mod_cast Nat.sub_le N k)
    have h1 := mul_le_mul hr (s.send hk)
      (add_nonneg (mul_nonneg (s.params.ap _).le (s.wp _).le)
        (mul_nonneg (s.params.up _).le (s.wp _).le)) zero_le_one
    have h2 := (s.incoming hk).trans
      (mul_le_mul_of_nonneg_right s.ratio (s.wp k).le)
    refine (add_le_add h1 h2).trans ?_
    rw [one_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (s.wp _).le
    unfold c
    have hm : 0 < (m:ℝ) := by linarith [s.mp]
    field_simp
    linarith
  next hk =>
    rw [zero_add]
    exact (s.incoming_top (le_of_not_gt hk)).trans (le_mul_of_one_le_left (s.wp k).le s.c1)

lemma propagate (l k : ℕ) {b : ℝ}
    (h : ∀ j ≤ k+1, R s.params N m l j ≤ b * W N m j) :
    R s.params N m (l+1) k ≤ b * update s.params N m (W N m) k := by
  rw [R,update,update,mul_add]
  apply add_le_add
  · split
    · rw [mul_left_comm b]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold out
      rw [mul_add,mul_left_comm b,mul_left_comm b (s.params.u k)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h k (by omega)) (s.params.ap _).le)
        (mul_le_mul_of_nonneg_left (h _ le_rfl) (s.params.up _).le)
    · simp
  · cases k with
    | zero => simp [prev]
    | succ k =>
      rw [prev,prev,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ s.pos.le
      unfold inc
      rw [mul_add,mul_left_comm b,mul_left_comm b (_ / _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h k (by omega)) (s.params.up _).le)
        (mul_le_mul_of_nonneg_left (h (k+1) (by omega))
          (div_nonneg (sq_nonneg _) (s.params.ap _).le))

lemma local_bound {l k : ℕ} (hl : l ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (h0 : ∀ j ≤ k+l, 1 ≤ b * W N m j) :
    R s.params N m l k ≤ b * growth m l * W N m k := by
  induction l generalizing k with
  | zero => simpa [R,growth] using h0 k le_rfl
  | succ l ih =>
    have hp : 0 ≤ growth m l := by unfold growth; positivity
    refine (s.propagate l k (b := b*growth m l)
      (fun j hj => ih (by omega) (fun a ha => h0 a (by omega)))).trans ?_
    refine (mul_le_mul_of_nonneg_left (s.row k) (mul_nonneg hb hp)).trans ?_
    rw [← mul_assoc, mul_assoc b]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (s.grows (by omega)) hb) (s.wp _).le

lemma short {l k : ℕ} (hl : k+l < m) :
    R s.params N m l k ≤ 2 * W N m k := by
  have e := s.local_bound (l := l) (k := k) (by omega) 1 zero_le_one
    (fun j hj => by rw [one_mul]; exact s.w1 (by omega))
  rw [one_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right (s.growth2 (by omega)) (s.wp _).le)

lemma nonroot {k : ℕ} (hk : k ≠ 0) : R s.params N m m k ≤ 4*H N := by
  have hp : 1 ≤ 2*H N := by linarith [s.H1]
  have e (j : ℕ) : 1 ≤ 2 * H N * W N m j := by
    unfold W; split_ifs <;> first | linarith | rw [mul_one_div_cancel (by linarith)]
  have hw : W N m k ≤ 1 := by
    unfold W; split_ifs <;> first | contradiction | exact le_rfl | exact (div_le_one (by linarith)).mpr hp
  refine (s.local_bound le_rfl _ (by linarith : 0 ≤ 2*H N) (fun j _ => e j)).trans ?_
  have hp' : 0 ≤ 2*H N := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (s.growth2 le_rfl) hp') hw (s.wp k).le
    (by linarith)).trans ?_
  linarith
end Size
end Gram.Rare
