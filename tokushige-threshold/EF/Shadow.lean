module

public import EF.Assembly

@[expose] public section

/-! Generalized from the verified layer sum in ThreeWise.Frequency.
Keep the frequency cutoff as a parameter and clear the denominator. -/
open Finset EMC
namespace ThreeWise.General
variable {n d k : ℕ} {E : Family n} {p : Fin n}

theorem shadow_bound (hr : Right E) (hp : ∀ i, i ≤ p)
    (hc : Cap E d k) (hk : d*k < n) {ρ : ℝ} (hf : (degree E p : ℝ) ≤ ρ*E.card) :
    (1-d*ρ) * relative E k ≤ 1 - d*z n k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS := S_pos n k
  have h1 (i : ℕ) (hi : i ≤ k) :
      (n:ℝ)*(count E i - (d:ℝ)*degree (layer i univ ∩ E) p) ≤
        bin n i * (n-(d:ℝ)*i) := by
    have h := total_degree (layer_right hr i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*degree (layer i univ ∩ E) p := by
      exact_mod_cast h
    have h2 : 0 ≤ (n:ℝ)-d*i := sub_nonneg.mpr
      (by exact_mod_cast (Nat.mul_le_mul_left d hi).trans hk.le)
    linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right (count_le E i) h2]
  have h2 (i : ℕ) (hi : k < i) :
      (count E i:ℝ) - d*degree (layer i univ ∩ E) p ≤ 0 := by
    apply sub_nonpos.mpr
    have he := nonsparse_degree (d := d) (layer_right hr i) hp (by
      intro X hx hs
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      have := hc X hx hs
      rw [(mem_powersetCard.mp h).2] at this
      omega)
    exact_mod_cast he
  have hh : (n:ℝ)*(E.card-d*(degree E p:ℝ)) ≤ n*(S n k:ℝ)-d*moment n k 1 := by
    rw [size_layers E (show n ≤ k+n by omega),degree_layers E p (show n ≤ k+n by omega),
      Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib,mul_sum,
      show range (k+n+1) = range (k+1+n) by rw [show k+n+1 = k+1+n by omega],
      sum_range_add]
    refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos hn.le (h2 _ (by omega)))
    unfold S moment
    rw [Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => (h1 i (by rw [mem_range] at hi; omega)).trans_eq ?_
    unfold bin
    ring
  unfold relative z
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left hf
    (mul_nonneg hn.le (Nat.cast_nonneg (α := ℝ) d))]

def width (r : ℕ) := 2*(r-1)
noncomputable def scale (r : ℕ) : ℝ := 3*2^(r-2)
noncomputable def base (r : ℕ) : ℝ := 1 - (width r:ℝ) / scale r

theorem scale_pos (r : ℕ) : 0 < scale r := by unfold scale;positivity

theorem scale_succ {r : ℕ} (hr : 4 ≤ r) : scale (r+1) = 2 * scale r := by
  unfold scale
  rw [show r+1-2 = r-2+1 by omega,pow_succ]
  ring

theorem scale_bound {r : ℕ} (hr : 4 ≤ r) : 2 * (width r : ℝ) ≤ scale r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num [scale,width]
  | succ r hr ih =>
    have h : (width (r+1):ℝ) ≤ 2*(width r:ℝ) := by
      exact_mod_cast (show width (r+1) ≤ 2*width r by unfold width;omega)
    rw [scale_succ hr]
    linarith

theorem base_ge {r : ℕ} (hr : 4 ≤ r) : 1/2 ≤ base r := by
  unfold base
  have : (width r:ℝ) / scale r ≤ 1/2 := (div_le_iff₀ (scale_pos r)).mpr (by linarith [scale_bound hr])
  linarith

theorem base_pow {r : ℕ} (hr : 4 ≤ r) : 1/16 ≤ base r ^ r := by
  by_cases h : r < 7
  · have : r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [base,width,scale]
  have aux (m : ℕ) (hm : 7 ≤ m) : 8*(m:ℝ)*width m ≤ 7*scale m := by
    induction m,hm using Nat.le_induction with
    | base => norm_num [width,scale]
    | succ m hm ih =>
      rw [scale_succ (by omega),Nat.cast_add,Nat.cast_one]
      have hw : (width (m+1):ℝ) = 2*(m:ℝ) := by
        exact_mod_cast (show width (m+1) = 2*m by unfold width;omega)
      have hw' : (width m:ℝ) = 2*((m:ℝ)-1) := by
        unfold width
        rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m)]
        norm_num
      rw [hw]
      rw [hw'] at ih
      have hh : (7:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have h1 := base_ge hr
  have h2 := one_add_mul_sub_le_pow (a := base r) (by linarith) r
  have h3 : (r:ℝ) * ((width r:ℝ)/scale r) ≤ 7/8 := by
    rw [← mul_div_assoc,div_le_iff₀ (scale_pos _)]
    linarith [aux r (by omega)]
  unfold base at *
  linarith
end ThreeWise.General
