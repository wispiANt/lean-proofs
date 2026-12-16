module

public import Gram.Rare

@[expose] public section

open Real
noncomputable section
namespace Gram.Rare
open Strings.Pair

variable {N m : ℕ}
def prob (N k : ℕ) := ((N-k : ℕ) : ℝ)/N
def Z (N m k : ℕ) := if k = m then 1 else W N m k * H N
def eps (N m : ℕ) := 100000 * (m:ℝ)/N
def err (N m l : ℕ) := eps N m*l*growth m l

namespace Size
variable (s : Size N m)
include s

lemma prob_eq {k : ℕ} (hk : k ≤ m) : prob N k = 1 - (k:ℝ)/N := by
  have := s.pos
  unfold prob
  rw [Nat.cast_sub (hk.trans s.mn)]
  field_simp

lemma prob_le (k : ℕ) : prob N k ≤ 1 :=
  (div_le_one s.pos).mpr (by exact_mod_cast Nat.sub_le N k)

lemma sendZ {k : ℕ} (hk : k < m) : s.params.u k * Z N m (k+1) = Z N m k := by
  have ht := s.two
  by_cases he : k+1 = m
  · simp [params,Z,W,he,hk.ne,hk,show k ≠ 0 by omega]
  · simp [params,Z,W,he,hk.ne,hk,show k+1 < m by omega]

lemma Dpos (l k : ℕ) : 0 ≤ D s.params N m l k := by
  induction l generalizing k with
  | zero => exact zero_le_one
  | succ l ih =>
    rw [D]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (s.params.ap _).le (ih _))
      (mul_nonneg (s.params.up _).le (ih _)))

lemma all_up {k l : ℕ} (hl : k+l = m) :
    (1-l*((m:ℝ)/N))*Z N m k ≤ D s.params N m l k := by
  induction l generalizing k with
  | zero =>
    have hk : k = m := by omega
    simp [hk,Z,D]
  | succ l ih =>
    have hk : k < m := by omega
    have hz : 0 < Z N m k := by
      rw [Z,ite_eq_right hk.ne]; exact mul_pos (s.wp k) (by linarith [s.H1])
    rw [D,show m-(l+1) = k by omega]
    change _ ≤ prob N k * _
    have h1 := mul_le_mul_of_nonneg_left (ih (k := k+1) (by omega)) (s.params.up k).le
    rw [mul_left_comm, s.sendZ hk] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h1.trans (le_add_of_nonneg_left (mul_nonneg (s.params.ap k).le (s.Dpos l k))))
      (by unfold prob; positivity : 0 ≤ prob N k))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hz.le
    rw [s.prob_eq hk.le,Nat.cast_succ]
    have e : (k:ℝ)/N ≤ m/N := div_le_div_of_nonneg_right (by exact_mod_cast hk.le) s.pos.le
    linarith [show 0 ≤ (k:ℝ)/N * (l*((m:ℝ)/N)) by positivity]

lemma bigD : 32*H N ≤ D s.params N m m 0 := by
  have e := s.all_up (k := 0) (l := m) (by omega)
  have ht := s.two
  have hm : (m:ℝ)*(m/N) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ s.pos]
    nlinarith [s.small']
  simp only [Z,W,show 0 ≠ m by omega,ite_false,ite_true] at e
  exact le_trans (by nlinarith [s.H1]) e

lemma fresh_error {k l : ℕ} (hk : k+(l+1) ≤ m) :
    (prob N k - prob N (m-(l+1))) * out s.params (R s.params N m l) k ≤
      4*((m:ℝ)/N)*W N m k := by
  have hw := s.wp k
  rcases hk.eq_or_lt with he|he
  · rw [show m-(l+1) = k by omega, sub_self,zero_mul]
    positivity
  have e : out s.params (R s.params N m l) k ≤ 2 * out s.params (W N m) k := by
    unfold out
    rw [mul_add 2, mul_left_comm 2,mul_left_comm 2 (s.params.u k)]
    exact add_le_add (mul_le_mul_of_nonneg_left (s.short (by omega)) (s.params.ap _).le)
      (mul_le_mul_of_nonneg_left (s.short (by omega)) (s.params.up _).le)
  have a : 1 + 1/(8*(m:ℝ)) ≤ 2 := by
    have hp := s.mp
    linarith [(div_le_one (by linarith : (0:ℝ) < 8*m)).mpr (by linarith : (1:ℝ) ≤ 8*m)]
  have ho : out s.params (R s.params N m l) k ≤ 4*W N m k := by
    linarith [(s.send (k := k) (by omega)).trans (mul_le_mul_of_nonneg_right a hw.le)]
  have h1 : prob N k - prob N (m-(l+1)) ≤ (m:ℝ)/N := by
    rw [s.prob_eq (k := m-(l+1)) (by omega)]
    linarith [s.prob_le k,div_le_div_of_nonneg_right
      (show (↑(m-(l+1) : ℕ):ℝ) ≤ m by exact_mod_cast Nat.sub_le _ _) s.pos.le]
  have ho' : 0 ≤ out s.params (R s.params N m l) k :=
    add_nonneg (mul_nonneg (s.params.ap _).le (Rpos _ _ _))
      (mul_nonneg (s.params.up _).le (Rpos _ _ _))
  exact (mul_le_mul h1 ho ho' (by positivity)).trans_eq (by ring)

lemma back_error {k l : ℕ} (hk : k+(l+1) ≤ m) :
    prev (inc s.params (R s.params N m l)) k / N ≤
      2*(40000*(m:ℝ)/N)*W N m k := by
  have e := mul_le_mul_of_nonneg_left (s.incoming (k := k) (by omega)) (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc 2, ← mul_div_assoc 2] at e
  refine le_trans ?_ e
  apply div_le_div_of_nonneg_right _ s.pos.le
  cases k with
  | zero => simp [prev]
  | succ k =>
    rw [prev,prev,inc,inc,mul_add 2,mul_left_comm 2,mul_left_comm 2 (_ / _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (s.short (by omega)) (s.params.up _).le)
      (mul_le_mul_of_nonneg_left (s.short (by omega))
        (div_nonneg (sq_nonneg _) (s.params.ap _).le))
lemma err_step {l : ℕ} (hl : l < m) :
    err N m l * c m + eps N m ≤ err N m (l+1) := by
  unfold err
  rw [mul_assoc _ (growth m l)]
  have hp : 0 ≤ eps N m := by unfold eps; positivity
  have hg : 1 ≤ growth m (l+1) := by unfold growth; exact le_add_of_nonneg_right (by positivity)
  have e := mul_le_mul_of_nonneg_left (s.grows hl.le)
    (show 0 ≤ eps N m * l by positivity)
  rw [Nat.cast_succ]
  linarith [le_mul_of_one_le_right hp hg]

/-- At full speed the fresh coefficients agree. With any slack the
final boost is unreachable, so every one-step loss has bounded size. -/
lemma compare {l k : ℕ} (hl : k+l ≤ m) :
    R s.params N m l k ≤ D s.params N m l k + err N m l * W N m k := by
  induction l generalizing k with
  | zero => simp [R,D,err]
  | succ l ih =>
    have hw := s.wp k
    have hd : 0 ≤ err N m l := by unfold err eps growth; positivity
    have h1 : out s.params (R s.params N m l) k ≤ out s.params (D s.params N m l) k +
        err N m l * out s.params (W N m) k := by
      have a := mul_le_mul_of_nonneg_left (ih (k := k) (by omega)) (s.params.ap k).le
      have b := mul_le_mul_of_nonneg_left (ih (k := k+1) (by omega)) (s.params.up k).le
      unfold out; linarith
    have e := mul_le_mul_of_nonneg_left h1 (show 0 ≤ prob N (m-(l+1)) by unfold prob; positivity)
    have h2 : prob N (m-(l+1)) * out s.params (W N m) k ≤ c m * W N m k := by
      have ho : 0 ≤ out s.params (W N m) k :=
        add_nonneg (mul_nonneg (s.params.ap _).le (s.wp k).le)
          (mul_nonneg (s.params.up _).le (s.wp _).le)
      refine (mul_le_of_le_one_left ho (s.prob_le _)).trans
        ((s.send (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hw.le))
      have hm : (0:ℝ) < m := by linarith [s.mp]
      unfold c
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by linarith)) _
    have he : 4*((m:ℝ)/N)*W N m k + 2*(40000*(m:ℝ)/N)*W N m k ≤ eps N m * W N m k := by
      unfold eps
      simp only [div_eq_mul_inv]
      linarith [show 0 ≤ (m:ℝ)*(N:ℝ)⁻¹*W N m k by positivity]
    rw [R,update,ite_eq_left (by omega : k < m),D]
    change prob N k * _ + _ ≤ prob N (m-(l+1)) * _ + _
    linarith only [e,he,s.fresh_error hl,s.back_error hl,
      mul_le_mul_of_nonneg_left h2 hd,
      mul_le_mul_of_nonneg_right (s.err_step (l := l) (by omega)) hw.le]

lemma all_rows (k : ℕ) : R s.params N m m k ≤
    D s.params N m m 0 + 12800000 * ((m:ℝ)^2 / N) := by
  by_cases hk : k = 0
  · subst k
    refine (s.compare (by omega : 0+m ≤ m)).trans (add_le_add_right ?_ _)
    rw [err, W, ite_eq_left rfl]
    have hp : 0 ≤ eps N m * m := by unfold eps; positivity
    have ht := mul_le_mul_of_nonneg_left (s.growth2 le_rfl) hp
    unfold eps at *
    simp only [div_eq_mul_inv] at ht ⊢
    linarith
  exact (s.nonroot hk).trans ((show 4*H N ≤ D s.params N m m 0 by
    linarith [s.bigD,s.H1]).trans (le_add_of_nonneg_right (by positivity)))
end Size
end Gram.Rare
