module

public import Myers.ContinuumRadius
public import Myers.ContinuumBeta

@[expose] public section

/-! Normalizing the total area. Pairing the two outer factors leaves
the same product at (s-1,h+1), preserving the central parameter N. -/
noncomputable section
namespace Myers.K7.Limit
open Finset

def shift (o : Bool) (j : ℕ) : ℝ := j + (1+(o.toNat:ℝ))/2

def product (o : Bool) (n : ℝ) (s : ℕ) :=
  ∏ j ∈ range s, (1-(shift o j)^2/n^2)

theorem asc_pair (k h : ℕ) :
    (h+1).ascFactorial (k+2) = (h+1+k+1)*(h+1)*(h+2).ascFactorial k := by
  rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,← Nat.succ_ascFactorial,
    show h+1+(k+1)=h+1+k+1 by omega,mul_assoc]

theorem product_exact (o : Bool) (s h : ℕ) :
    (((h+1).ascFactorial (2*s+o.toNat)):ℝ) =
    (N o s h:ℝ)^(2*s+o.toNat) * product o (N o s h) s := by
  induction s generalizing h with
  | zero =>
    cases o <;> simp [product,N,Nat.ascFactorial]
  | succ s ih =>
    have hn := norm_pos o (s+1) h
    have hN : (N o s (h+1):ℝ) = N o (s+1) h := by rw [norm_eq,norm_eq];push_cast;ring
    rw [show 2*(s+1)+o.toNat=2*s+o.toNat+2 by omega,asc_pair,Nat.cast_mul,ih (h+1),hN,pow_add,
      product,product,prod_range_succ]
    have he : (((h+1+(2*s+o.toNat)+1)*(h+1):ℕ):ℝ) =
        (N o (s+1) h:ℝ)^2-shift o s^2 := by
      rw [norm_eq,shift];push_cast;ring
    rw [he]
    field_simp
    ring

def sumSq (o : Bool) (s : ℕ) : ℝ :=
  if o then (s:ℝ)*(s+1)*(2*s+1)/6 else (s:ℝ)*(4*(s:ℝ)^2-1)/12

theorem sumSq_step (o : Bool) (s : ℕ) : sumSq o (s+1) = sumSq o s + shift o s^2 := by
  cases o <;> simp [sumSq,shift] <;> ring

theorem product_ge (o : Bool) (s : ℕ) {n : ℝ} (hn : 0 < n) (hs : shift o s ≤ n) :
    1-sumSq o s/n^2 ≤ product o n s ∧ product o n s ≤ 1 := by
  induction s with
  | zero => cases o <;> simp [product,sumSq]
  | succ s ih =>
    have h : shift o s ≤ n := by unfold shift at *;push_cast at *;linarith
    have h0 : 0 ≤ shift o s := by unfold shift;positivity
    have he : shift o s ^ 2 / n^2 ≤ 1 := (div_le_one (by positivity)).mpr (by gcongr)
    have h1 : 0 ≤ shift o s ^ 2 / n^2 := by positivity
    obtain ⟨ha,hb⟩ := ih h
    rw [sumSq_step,add_div,product,prod_range_succ]
    unfold product at ha hb
    constructor
    · linarith only [ha,mul_le_mul_of_nonneg_right hb h1]
    · exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr he)).trans (by linarith)

theorem total_mul (o : Bool) (s h : ℕ) :
    (w (2*s+o.toNat+1) h:ℝ) / ((X o s h:ℝ)*Y o s h) =
      D0 o s * product o (N o s h) s := by
  have hn := norm_pos o s h
  let t := s+o.toNat
  have hk : s+t=2*s+o.toNat := by unfold t;omega
  have e := product_exact o s h
  rw [← hk,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul] at e
  have hm : ((s+t).choose s:ℝ) * s.factorial * t.factorial = (s+t).factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s t)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast he
  rw [castX,castY,← hk,w_choose]
  change _ / (scale _ s * scale _ t) = total s t * _
  have ha : 0 < ((s+t).choose s:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  have hb : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 < (t.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold scale total
  rw [← hm,pow_add] at e
  rw [div_pow,div_pow]
  field_simp
  rw [pow_add]
  linear_combination (2:ℝ)^s*2^t*e

theorem total_bound (o : Bool) (s h : ℕ) :
    D0 o s - delta1 o s (N o s h) ≤
      (w (2*s+o.toNat+1) h:ℝ) / ((X o s h:ℝ)*Y o s h) := by
  rw [total_mul]
  have hh : shift o s ≤ (N o s h:ℝ) := by rw [shift,norm_eq];linarith [Nat.cast_nonneg (α:=ℝ) h]
  have he := mul_le_mul_of_nonneg_left (product_ge o s (norm_pos o s h) hh).1
    (show 0 ≤ D0 o s from (total_pos _ _).le)
  refine le_trans (le_of_eq ?_) he
  cases o <;> simp only [delta1,sumSq,Bool.false_eq_true,ite_false,ite_true] <;> ring

end Myers.K7.Limit
end
