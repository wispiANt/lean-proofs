module

public import EF.WeightedBall
public import EF.Steps

@[expose] public section
open Finset
noncomputable section
namespace EF.Weighted
variable {n a d j r t : ℕ} {q : ℝ} (hq : 0 < q) (hw : 1 ≤ q)
include hq hw

theorem successive {H : ℕ} (hn : 3*a+2 ≤ d)
    (coef : H*(a+1)+2*j*a+4 ≤ 2*(d-a)) :
    z q (d+1) (a+1)*(1-z q (d+1) (a+1))^(H+1)*(1-z q (d+1) a)^j <
      z q d (a+1)*(1-z q d (a+1))^H*(1-z q d a)^(j+1) := by
  have dp : 0 < d := by omega
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have ad : (a:ℝ) < d := by exact_mod_cast (show a < d by omega)
  have h := z_delta hq hw hn
  have gap : 0 < z q d (a+1)-z q d a := by
    exact pos_of_mul_pos_left (by linarith : 0 < (z q d (a+1)-z q d a)*d) dr.le
  have ep : 0 < z q (d+1) (a+1) :=
    pos_of_mul_pos_left ((z_count hq d a).trans_gt (mul_pos hq (S_pos hq _ _))) (S_pos hq _ _).le
  have hf : 0 ≤ z q d a-z q (d+1) a ∧ z q d a-z q (d+1) a ≤ 2*z q (d+1) a*(z q d (a+1)-z q d a) := by
    cases a with
    | zero => simp
    | succ a =>
      have h1 := z_mix hq dp a
      have h2 := z_delta hq hw (show 3*a+2 ≤ d by omega)
      have lo : 0 ≤ z q d (a+1)-z q d a := by nlinarith
      have hi : z q d (a+1)-z q d a ≤ 2*(z q d (a+1+1)-z q d (a+1)) := by
        apply le_of_mul_le_mul_right _ dr
        linarith
      exact ⟨by linarith only [h1,mul_nonneg (z_nonneg hq (d+1) (a+1)) lo],
        by linarith only [h1,mul_le_mul_of_nonneg_left hi (z_nonneg hq (d+1) (a+1))]⟩
  refine Steps.scalar ep (by linarith [z_half hq (show 2*(a+1) ≤ d+1 by omega) (by omega)])
    (by linarith [z_half hq (show 2*a ≤ d+1 by omega) (by omega)])
    (Nat.cast_nonneg a) (sub_pos.mpr ad)
    (by linarith [z_half hq (show 2*(a+1) ≤ d by omega) dp]) gap h.2 ?_ hf.1 hf.2 ?_ ?_ ?_
  · linarith only [z_mix hq dp a]
  · simpa using z_bound hq (Nat.succ_pos d) (a+1)
  · simpa using z_bound hq (Nat.succ_pos d) a
  · rw [← Nat.cast_sub (show a ≤ d by omega)]
    exact_mod_cast coef

omit hw hq in
def val (q : ℝ) (r t a j : ℕ) :=
  let m := t+r*(a+1)-j
  ((1+q)^r)^j * S q m a ^ j * S q m (a+1) ^ (r-j)

omit hw hq in
def ratio (q : ℝ) (r t a j : ℕ) :=
  let m := t+r*(a+1)-j
  z q m (a+1)*(1-z q m (a+1))^(r-j-1)*(1-z q m a)^j

omit hw in
theorem val_pos (r t a j : ℕ) : (0:ℝ) < val q r t a j := by
  unfold val
  dsimp only
  have hp := S_pos hq (t+r*(a+1)-j) a
  have hq := S_pos hq (t+r*(a+1)-j) (a+1)
  positivity

omit hw in
theorem transition (hj : j < r) :
    (val q r t a (j+1):ℝ) = val q r t a j * ((1+q)^r/q * ratio q r t a j) := by
  let m := t+r*(a+1)-(j+1)
  have eq : t+r*(a+1)-j = m+1 := by unfold m;rw [Nat.mul_add,Nat.mul_one];omega
  unfold val ratio
  dsimp only
  rw [eq,show t+r*(a+1)-(j+1) = m from rfl]
  let h := r-j-1
  have ej : r-(j+1) = h := by unfold h;omega
  have e : S q m a = (z q (m+1) (a+1)*S q (m+1) (a+1))/q := by
    rw [z_count hq,mul_div_cancel_left₀ _ hq.ne']
  rw [ej,pow_succ (S q m a),← z_avoid hq m (a+1),
    show r-j = h+1 by unfold h;omega,show h+1-1 = h by omega,
    pow_succ ((1+q)^r),mul_pow,pow_succ _ h]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    rw [e]
  rw [← z_avoid hq m a,mul_pow]
  ring

theorem ratios_increase (hr : 3 ≤ r) (ht : 1 ≤ t) (hj : j+2 ≤ r) :
    ratio q r t a j < ratio q r t a (j+1) := by
  let d := t+r*(a+1)-(j+1)
  let H := r-j-2
  have hd : d = t+r*a+H+1 := by unfold d H; rw [Nat.mul_add,Nat.mul_one];omega
  have he : t+r*(a+1)-j = d+1 := by rw [hd,Nat.mul_add,Nat.mul_one];unfold H;omega
  have hn : 3*a+2 ≤ d := by have := Nat.mul_le_mul_right a hr;omega
  have hcoef : H*(a+1)+2*j*a+4 ≤ 2*(d-a) := by
    have h : r*a = H*a+j*a+2*a := by
      rw [← Nat.add_mul,← Nat.add_mul,show H+j+2 = r by unfold H;omega]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    have := Nat.mul_le_mul_left H (show 0 ≤ a by omega)
    omega
  unfold ratio
  dsimp only
  rw [he,show r-j-1 = H+1 by unfold H;omega,
    show r-(j+1)-1 = H by unfold H;omega]
  exact successive hq hw hn hcoef

theorem interior (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : 0 < j) (hj : j < r)
    (h : val q r t a (j-1) ≤ val q r t a j) : val q r t a j < val q r t a (j+1) := by
  have he := transition hq (a := a) (t := t) (show j-1 < r by omega)
  rw [Nat.sub_add_cancel hp] at he
  have h1 : (1:ℝ) ≤ (1+q)^r/q * ratio q r t a (j-1) := by
    apply le_of_mul_le_mul_left _ (val_pos hq r t a (j-1))
    rw [mul_one,← he]
    exact_mod_cast h
  have hh := ratios_increase hq hw (a := a) hr ht (show j-1+2 ≤ r by omega)
  rw [Nat.sub_add_cancel hp] at hh
  have h2 := h1.trans_lt (mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ) < (1+q)^r/q))
  have h3 := lt_mul_of_one_lt_right (val_pos hq r t a j) h2
  rw [← transition hq hj] at h3
  exact_mod_cast h3

theorem endpoints (hr : 3 ≤ r) (ht : 1 ≤ t) (hj : j ≤ r) :
    val q r t a j ≤ max (val q r t a 0) (val q r t a r) := by
  obtain ⟨k,hk,hh⟩ := exists_max_image (range (r+1)) (val q r t a) ⟨0,by simp⟩
  rw [mem_range] at hk
  apply le_trans (hh j (mem_range.mpr (by omega)))
  by_cases hz : k = 0
  · rw [hz]; exact le_max_left _ _
  by_cases he : k = r
  · rw [he]; exact le_max_right _ _
  exact False.elim ((hh (k+1) (mem_range.mpr (by omega))).not_gt
    (interior hq hw hr ht (by omega) (by omega) (hh (k-1) (mem_range.mpr (by omega)))))

end EF.Weighted
