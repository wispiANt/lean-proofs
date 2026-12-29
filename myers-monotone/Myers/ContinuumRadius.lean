module

public import Myers.ContinuumBase
public import Myers.ScalarTail

@[expose] public section

/-! Both arithmetic-geometric mean estimates follow by pairing reflected
factors. The first also gives the slope bound and the vanishing criterion. -/
noncomputable section
namespace Myers.K7.Limit
open Finset

def scale (n : ℝ) (s : ℕ) := (n/2)^s / (s.factorial:ℝ)

theorem scale_pos {n : ℝ} (hn : 0 < n) (s : ℕ) : 0 < scale n s := by
  have := Nat.factorial_pos s
  unfold scale; positivity

theorem norm_pos (o : Bool) (s h : ℕ) : (0:ℝ) < N o s h := by
  unfold N; positivity

theorem castX (o : Bool) (s h : ℕ) : (X o s h : ℝ) = scale (N o s h) s := by
  simp [X,scale]

theorem castY (o : Bool) (s h : ℕ) : (Y o s h : ℝ) = scale (N o s h) (s+o.toNat) := by
  simp [Y,scale]

def endpointR (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => R s i

theorem endpoint_monoR (s i : ℕ) : endpointR s i ≤ endpointR s (i+1) := by
  cases i with
  | zero => simp [endpointR]
  | succ i => simpa only [endpointR,Nat.cast_le] using R_mono s (Nat.le_succ i)

theorem factR (s i : ℕ) : (s.factorial : ℝ) * R s i = (i+1).ascFactorial s := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  simp [R,w_choose]

theorem mean_le (s i : ℕ) : (s.factorial : ℝ) * R s i ≤ (i+(s+1)/2:ℝ)^s := by
  rw [factR,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  let f (j : ℕ) := ((i+1+j : ℕ) : ℝ)
  have he := prod_range_reflect f s
  have h : (∏ j ∈ range s, f j) * (∏ j ∈ range s, f j) ≤
      (i+(s+1)/2:ℝ)^s * (i+(s+1)/2:ℝ)^s := by
    conv_lhs => rhs; rw [← he]
    rw [← prod_mul_distrib,← mul_pow]
    have hp (x : ℝ) : x^s = ∏ _ ∈ range s, x := by simp
    rw [hp]
    apply Finset.prod_le_prod₀
    · intro j _; unfold f; positivity
    intro j hj
    have hj' := mem_range.mp hj
    unfold f
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    nlinarith [sq_nonneg ((j:ℝ)+1-(s+1)/2)]
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [sq,f] using h

theorem mid_fact (s i : ℕ) :
    ((s+1).factorial:ℝ) * ((endpointR (s+1) i + endpointR (s+1) (i+1))/2) =
    ((i:ℝ)+(s+1)/2) * (s.factorial * (R s i : ℝ)) := by
  rw [← mul_div_assoc,mul_add,show endpointR (s+1) (i+1) = R (s+1) i by rfl,factR,factR,Nat.ascFactorial_succ]
  cases i with
  | zero =>
    rw [endpointR]
    push_cast;ring
  | succ i =>
    rw [endpointR,factR,Nat.ascFactorial_succ,← Nat.succ_ascFactorial]
    push_cast;ring

theorem mid_le {s : ℕ} (hs : 0 < s) (i : ℕ) :
    (s.factorial:ℝ) * ((endpointR s i + endpointR s (i+1))/2) ≤ ((i:ℝ)+s/2)^s := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [mid_fact,pow_succ',Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (mean_le _ _) (by positivity)

theorem scaled_le {n : ℝ} (hn : 0 < n) {s : ℕ} {x r : ℝ}
    (hx : (s.factorial:ℝ)*x ≤ r^s) : x/scale n s ≤ (2*r/n)^s := by
  rw [show 2*r/n = r/(n/2) by ring,div_pow,scale,div_div_eq_mul_div,mul_comm x]
  exact div_le_div_of_nonneg_right hx (by positivity)

theorem rt_le_of_pow {s : ℕ} (hs : 0 < s) {x a : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (he : x ≤ a^s) : rt s x ≤ a := by
  simpa only [Real.pow_rpow_inv_natCast ha hs.ne',rt] using
    Real.rpow_le_rpow hx he (show 0 ≤ (s:ℝ)⁻¹ by positivity)

theorem rank_le (s i : ℕ) {n : ℝ} (hn : 0 < n) :
    (R s i:ℝ)/scale n s ≤ ((2*i+s+1)/n)^s := by
  rw [show (2*(i:ℝ)+s+1)=2*(i+(s+1)/2:ℝ) by ring]
  exact scaled_le hn (mean_le s i)

theorem radius (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x : ℚ} (hx : 0 ≤ x)
    (i : ℕ) (hi : x ≤ R s i) : rt s (x / (X o s h : ℝ)) ≤ (2*i+s+1)/(N o s h:ℝ) := by
  have hn := norm_pos o s h
  have hp := scale_pos hn s
  rw [castX]
  exact rt_le_of_pow (by omega) (by positivity) (by positivity)
    ((div_le_div_of_nonneg_right (show (x:ℝ) ≤ R s i by exact_mod_cast hi) hp.le).trans (rank_le s i hn))


theorem norm_eq (o : Bool) (s h : ℕ) :
    (N o s h : ℝ) = h+s+(1+(o.toNat:ℝ))/2 := by simp [N]

theorem slope_bound (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x : ℚ} (hx : 0 ≤ x) :
    (slope o s h x : ℝ)/(Y o s h : ℝ) ≤
      ellPlus o s (N o s h) (x / (X o s h : ℝ)) := by
  have hn := norm_pos o s h
  obtain ⟨i,hi⟩ := step_exists s h x
  rw [slope_step o s h hi,Myers.Rect.Q,castY]
  split_ifs with he
  · rw [Rat.cast_natCast]
    apply (rank_le _ _ hn).trans
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (le_max_right _ _)
    have hr := radius o s h hs hx i (hi.2.2 i le_rfl he).le
    apply (div_le_iff₀ hn).mpr
    rw [add_mul,one_div,inv_mul_cancel₀ hn.ne',sub_mul]
    have hh := norm_eq o s h
    rw [Nat.cast_add,Nat.cast_sub he]
    linarith only [hh,(le_div_iff₀ hn).mp hr]
  · simp only [Nat.cast_zero,Rat.cast_zero,zero_div,ellPlus]
    apply pow_nonneg
    exact le_max_left _ _

theorem vanishing (o : Bool) (s h : ℕ) (hs : 2 ≤ s)
    {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 2 + (1-(o.toNat:ℝ))/(N o s h : ℝ) <
      rt s (x / (X o s h : ℝ)) + rt s (y / (X o s h : ℝ))) :
    A o s h x y = f o s h y := by
  obtain ⟨i,hi⟩ := step_exists s h x
  obtain ⟨j,hj⟩ := step_exists s h y
  apply A_tail o s h hi hj
  by_contra! hle
  have hh := (Nat.cast_le (α := ℝ)).mpr hle
  rw [Nat.cast_add] at hh
  have ht := he.trans_le (add_le_add (radius o s h hs hx i (hi.2.2 i le_rfl (by omega)).le)
    (radius o s h hs hy j (hj.2.2 j le_rfl (by omega)).le))
  rw [← add_div,lt_div_iff₀ (norm_pos o s h),add_mul,div_mul_cancel₀ _ (norm_pos o s h).ne'] at ht
  linarith only [ht,hh,norm_eq o s h]

end Myers.K7.Limit
end
