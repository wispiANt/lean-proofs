module

-- Adapted from erdos-frankl-cross EF.WeightedBall (Apache-2.0). Local dependencies and above-half scope.
public import Many.WeightedSlots

@[expose] public section

-- Weighted adaptation of ThreeWise.BallStats and Successive.
open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {n a : ℕ}

def z (q : ℝ) (n a : ℕ) := moment q n a 1 / (n * S q n a)

theorem S_succ (n a : ℕ) : S q n (a+1) = S q n a + n.choose (a+1)*q^(a+1) :=
  sum_range_succ _ _

variable (hq : 0 < q)
include hq
theorem S_pos (n a : ℕ) : 0 < S q n a := by
  induction a with
  | zero => simp [S]
  | succ a ih => rw [S_succ]; positivity

theorem z_nonneg (n a : ℕ) : 0 ≤ z q n a := by
  unfold z moment S
  positivity

theorem z_bound (hn : 0 < n) (a : ℕ) : z q n a * n ≤ a := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos hq n a
  unfold z
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_left_comm (a:ℝ),mul_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_right _ nn.le
  unfold moment S
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_one,mul_comm (a:ℝ)]
  exact mul_le_mul_of_nonneg_left (by rw [mem_range] at hi; exact_mod_cast
    (show i ≤ a by omega)) (by positivity)

theorem z_lt (hn : a < n) : z q n a < 1 := by
  have := z_bound hq (show 0 < n by omega) a
  have : (a:ℝ) < n := by exact_mod_cast hn
  nlinarith

theorem z_mono (hn : 0 < n) : Monotone (z q n) := by
  apply monotone_nat_of_le_succ
  intro a
  have h := z_bound hq hn a
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos hq n a
  have add : moment q n (a+1) 1 = moment q n a 1 + n.choose (a+1)*q^(a+1)*((a:ℝ)+1) := by
    unfold moment
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,pow_one]
  have he : z q n a * (n*S q n a:ℝ) = moment q n a 1 := div_mul_cancel₀ _ (by positivity)
  unfold z at ⊢
  rw [le_div_iff₀ (mul_pos nn (S_pos hq _ _)),add,S_succ]
  change z q n a * _ ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right (h.trans (show (a:ℝ) ≤ a+1 by linarith))
    (show (0:ℝ) ≤ n.choose (a+1)*q^(a+1) by positivity)]

omit hq in
@[simp] theorem z_zero (n : ℕ) : z q n 0 = 0 := by simp [z,moment]

theorem z_step (hn : 0 < n) (ha : a < n) :
    z q n (a+1)*a ≤ z q n a*((a:ℝ)+1) := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos hq n a
  have hT := S_pos hq n (a+1)
  unfold z
  field_simp
  linarith only [slot_deletion q hq ha]

omit hq in
theorem S_pascal (n a : ℕ) : S q (n+1) (a+1) = S q n (a+1)+q*S q n a := by
  induction a with
  | zero => simp [S,sum_range_succ]; ring
  | succ i ih =>
    rw [S_succ (n+1),ih,Nat.choose_succ_succ,S_succ n (i+1),S_succ n i,Nat.cast_add,
      pow_succ q (i+1)]
    ring

theorem z_count (n a : ℕ) : z q (n+1) (a+1)*S q (n+1) (a+1) = q*S q n a := by
  have he : moment q (n+1) (a+1) 1 = ((n:ℝ)+1)*(q*S q n a) := by
    unfold moment S
    rw [sum_range_succ' _ (a+1)]
    simp only [pow_one,Nat.cast_zero,mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e : ((n:ℝ)+1)*n.choose i = ((n+1).choose (i+1):ℝ)*(i+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n i
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linear_combination -q^i*q*e
  have hp := S_pos hq (n+1) (a+1)
  unfold z
  rw [he,Nat.cast_add,Nat.cast_one]
  field_simp

theorem z_avoid (n a : ℕ) : (1-z q (n+1) a)*S q (n+1) a = S q n a := by
  obtain _|i := a
  · simp [S]
  rw [sub_mul,one_mul,z_count hq,S_pascal,add_sub_cancel_right]

theorem z_identity (hn : 0 < n) (a : ℕ) :
    z q n (a+1)*S q n (a+1) = q*((1-z q n a)*S q n a) := by
  obtain _|n := n
  · omega
  rw [z_count hq,z_avoid hq]

theorem z_mix (hn : 0 < n) (a : ℕ) :
    z q (n+1) (a+1)*(1+z q n (a+1)-z q n a) = z q n (a+1) := by
  apply mul_right_cancel₀ (S_pos hq n (a+1)).ne'
  have hh : (1+z q n (a+1)-z q n a)*S q n (a+1) = S q (n+1) (a+1) * (1-z q n a) := by
    rw [S_pascal]
    linarith only [z_identity hq hn a]
  rw [mul_assoc,hh,← mul_assoc,z_count hq,z_identity hq hn]
  ring

omit hq in
def RangeOK (w : ℝ) (r : ℕ) := 0 < w ∧ 2 ≤ w*((r:ℝ)-1)

theorem z_upper (hn : 0 < n) (ha : a < n) :
    (z q n (a+1)-z q n a)*n ≤ 1 := by
  have h := z_bound hq hn a
  by_cases he : a = 0
  · subst a
    simpa using z_bound hq hn 1
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ) by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right (z_step hq hn ha) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem z_increment (hn : 0 < n) (a : ℕ) :
    (z q n (a+1)-z q n a)*n =
      ((n.choose (a+1):ℝ)*q^(a+1) / S q n (a+1)) * (a+1-z q n a*n) := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have id (i : ℕ) : z q n i * (n*S q n i:ℝ) = moment q n i 1 :=
    div_mul_cancel₀ _ (mul_pos nn (S_pos hq n i)).ne'
  have he : moment q n (a+1) 1 = moment q n a 1 + n.choose (a+1)*q^(a+1)*((a:ℝ)+1) := by
    unfold moment
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,pow_one]
  rw [div_mul_eq_mul_div,eq_div_iff (S_pos hq _ _).ne']
  linarith only [id a,id (a+1),he,congrArg (fun x : ℝ => z q n a*n*x) (S_succ (q := q) n a)]

theorem z_gap (hn : a < n) : 0 < z q n (a+1)-z q n a := by
  have hp : 0 < n := by omega
  have hw : (0:ℝ) < n.choose (a+1) := by exact_mod_cast Nat.choose_pos hn
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [z_increment hq hp]
  exact mul_pos (div_pos (by positivity) (S_pos hq _ _)) (by linarith [z_bound hq hp a])

-- Clearing denominators in f_prev/f_next = f_prev + w_prev/w_next.
omit hq in
theorem fraction_ratio {u v s : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) :
    (u/s)/(v/(s+v)) = u/s + u/v := by field_simp; ring

theorem delta_compare {r : ℕ} (hw : RangeOK q r) (hn : r*(a+1)+2 ≤ n)
    (ha : a+1 < n) :
    z q n (a+1)-z q n a ≤ 2*(z q n (a+1+1)-z q n (a+1)) := by
  have np : 0 < n := by omega
  let u := (n.choose (a+1):ℝ)*q^(a+1)
  let v := (n.choose (a+1+1):ℝ)*q^(a+1+1)
  have hu : 0 < u := mul_pos (by exact_mod_cast Nat.choose_pos ha.le) (by positivity)
  have hv : 0 < v := mul_pos (by exact_mod_cast Nat.choose_pos ha) (by positivity)
  have uv : u ≤ v := by
    have hc : (n.choose (a+1+1):ℝ)*((a:ℝ)+1+1) =
        (n.choose (a+1):ℝ)*((n:ℝ)-(a+1)) := by
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← Nat.cast_add,← Nat.cast_sub ha.le]
      exact_mod_cast Nat.choose_succ_right_eq n (a+1)
    have hb : (r:ℝ)*(a+1)+2 ≤ n := by exact_mod_cast hn
    have hle : (a:ℝ)+1+1 ≤ q*(n-(a+1:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left hb hq.le,
        mul_le_mul_of_nonneg_right hw.2 (show (0:ℝ) ≤ a+1 by positivity),
        (Nat.cast_nonneg a : (0:ℝ) ≤ a), hq]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < a+1+1 by positivity)
    have e : v*((a:ℝ)+1+1) = u*(q*(n-(a+1:ℝ))) := by
      unfold v u
      rw [pow_succ q (a+1),mul_right_comm, hc]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hle hu.le
  have hS := S_pos hq n (a+1)
  have hf : u/S q n (a+1) ≤ 2*(v/S q n (a+1+1)) := by
    rw [S_succ n (a+1)]
    change u/_ ≤ 2*(v/(S q n (a+1)+v))
    rw [← div_le_iff₀ (div_pos hv (add_pos hS hv)),fraction_ratio hu hv hS]
    have h1 : u/S q n (a+1) ≤ 1 := by
      rw [div_le_iff₀ hS,one_mul,S_succ]
      exact le_add_of_nonneg_left (S_pos hq n a).le
    linarith [(div_le_one hv).mpr uv]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  rw [mul_assoc 2,z_increment hq np,z_increment hq np,← mul_assoc 2]
  exact mul_le_mul hf (by push_cast; linarith [z_upper hq np (show a < n by omega)])
    (by linarith [z_bound hq np a]) (mul_nonneg (by norm_num) (div_pos hv (S_pos hq _ _)).le)

theorem z_half (h : 2*a ≤ n) (hn : 0 < n) : z q n a ≤ 1/2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast hn)
  linarith only [z_bound hq hn a,show 2*(a:ℝ) ≤ n by exact_mod_cast h]
end EF.Weighted
