module

public import Myers.ContinuumMid
public import Myers.ContinuumStrips
public import Myers.ContinuumProduct

@[expose] public section

/-! Sum the midpoint estimates on clipped strips, then exchange the two
exponents and apply the dual estimate to obtain the lower bound. -/
noncomputable section
namespace Myers.K7.Limit
open Finset

theorem end_nonneg (s i : ℕ) : 0 ≤ endpointR s i := by
  cases i <;> simp [endpointR]

theorem width_equality (s : ℕ) {x : ℚ} (hx : 0 ≤ x) (i : ℕ) :
    (dl s x i:ℝ) = min (x:ℝ) (endpointR s (i+1)) - min (x:ℝ) (endpointR s i) := by
  cases i <;> simp [dl,endpointR,min_eq_right (show (0:ℝ) ≤ x by exact_mod_cast hx)]

def clipped (s : ℕ) (x n : ℝ) (i : ℕ) := min x (endpointR s i)/scale n s

theorem strip_le {s t h : ℕ} (hs : 0 < s) (ht : 0 < t)
    {n : ℝ} (hn : 0 < n) (hn' : 2*n=2*h+s+t+1)
    {x : ℚ} (hx : 0 ≤ x) {i : ℕ} (hi : i ≤ h) :
    ((dl s x i:ℝ)*R t (h-i))/(scale n s * scale n t) ≤
      area s t (clipped s x n (i+1)) - area s t (clipped s x n i) := by
  let a := clipped s x n i
  let b := clipped s x n (i+1)
  have hp := scale_pos hn s
  have ha : 0 ≤ a := div_nonneg (le_min (by positivity) (end_nonneg _ _)) hp.le
  have hb : a ≤ b := div_le_div_of_nonneg_right (min_le_min_left _ (endpoint_monoR s i)) hp.le
  have he : (a+b)/2 ≤ ((endpointR s i + endpointR s (i+1))/2)/scale n s := by
    unfold a b clipped
    rw [← add_div,div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (min_le_right _ _) (min_le_right _ _)) (by norm_num)) hp.le
  have hmid := rt_le_of_pow hs (show 0 ≤ (a+b)/2 by have := ha.trans hb;positivity)
    (by positivity) (he.trans (scaled_le hn (mid_le hs i)))
  have hg : (R t (h-i):ℝ)/scale n t ≤ grad s t ((a+b)/2) := by
    refine (rank_le _ _ hn).trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_max_right _ _)) _)
    rw [Nat.cast_sub hi]
    linarith only [hmid,show (2*(h-i:ℝ)+t+1)/n+2*(i+s/2:ℝ)/n = 2 by
      rw [← add_div,div_eq_iff hn.ne'];linarith only [hn']]
  rw [← div_mul_div_comm,width_equality s hx,sub_div]
  exact (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb)).trans (area_mid hs ht ha hb)

theorem strips_upper {s t h : ℕ} (hs : 0 < s) (ht : 0 < t)
    {n : ℝ} (hn : 0 < n) (hn' : 2*n=2*h+s+t+1) {x : ℚ} (hx : 0 ≤ x) :
    (strips s t h x:ℝ)/(scale n s * scale n t) ≤ area s t (x / scale n s) := by
  rw [strips,Rat.cast_sum,sum_div]
  let f := fun i => area s t (clipped s x n i)
  have he : ∑ i ∈ range (h+1), (f (i+1)-f i) = f (h+1)-f 0 := sum_range_sub f _
  have h₀ : f 0 = 0 := by
    simp [f,clipped,endpointR,min_eq_right (show (0:ℝ) ≤ x by exact_mod_cast hx),area_zero hs]
  rw [h₀,sub_zero] at he
  have hp := scale_pos hn s
  refine le_trans ?_ (show f (h+1) ≤ area s t (x / scale n s) from area_mono hs ht
    (div_nonneg (le_min (by positivity) (end_nonneg _ _)) hp.le)
    (div_le_div_of_nonneg_right (min_le_left _ _) hp.le))
  rw [← he]
  apply sum_le_sum
  intro i hi
  rw [Rat.cast_mul,Rat.cast_natCast]
  exact strip_le hs ht hn hn' hx (Nat.le_of_lt_succ (mem_range.mp hi))

theorem U_sharp (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x : ℚ} (hx : 0 ≤ x) :
    U0 o s (x / (X o s h : ℝ)) - delta1 o s (N o s h) ≤
      (U o s h x : ℝ) / ((X o s h:ℝ) * Y o s h) ∧
    (U o s h x : ℝ) / ((X o s h:ℝ) * Y o s h) ≤ U0 o s (x / (X o s h : ℝ)) := by
  have hn := norm_pos o s h
  have hn' : 2*(N o s h:ℝ) = 2*h+s+((s+o.toNat:ℕ):ℝ)+1 := by
    rw [norm_eq,Nat.cast_add];ring
  have hs' : 0 < s := by omega
  have ht : 0 < s + o.toNat := by omega
  rw [U_strips,U0,castX,castY]
  refine ⟨?_,strips_upper hs' ht hn hn' hx⟩
  obtain ⟨y,hy,he⟩ := strips_dual s (s+o.toNat) h x
  rw [← U_strips,top_eq] at he
  have hE := congrArg (fun r : ℚ => (r:ℝ)) he
  simp only [Rat.cast_sub,Rat.cast_natCast,Rat.cast_mul] at hE
  have hu := strips_upper (h:=h) ht hs' hn (by linarith only [hn']) hy
  have hl := total_bound o s h
  rw [castX,castY,D0] at hl
  have hm := area_dual hs' ht (div_nonneg (show (0:ℝ) ≤ x by exact_mod_cast hx) (scale_pos hn s).le)
    (div_nonneg (show (0:ℝ) ≤ y by exact_mod_cast hy) (scale_pos hn (s+o.toNat)).le)
  rw [div_mul_div_comm] at hm
  have hE' := congrArg (fun r => r/(scale (N o s h) s * scale (N o s h) (s+o.toNat))) hE
  simp only [sub_div] at hE'
  rw [mul_comm (scale _ (s+o.toNat))] at hu
  linarith only [hE',hl,hu,hm]

theorem delta_ge (o : Bool) (s : ℕ) (n : ℝ) : delta1 o s n ≤ delta o s n := by
  unfold delta
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  · by_cases hn : 0 ≤ n
    · positivity
    have he : 2*s-2=2*(s-1) := by omega
    rw [he,mul_comm 2 (s-1),pow_mul]
    positivity

theorem U_bounds (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x : ℚ} (hx : 0 ≤ x) :
    U0 o s (x / (X o s h : ℝ)) - delta o s (N o s h) ≤
      (U o s h x : ℝ) / ((X o s h:ℝ) * Y o s h) ∧
    (U o s h x : ℝ) / ((X o s h:ℝ) * Y o s h) ≤ U0 o s (x / (X o s h : ℝ)) := by
  have hu := U_sharp o s h hs hx
  exact ⟨(sub_le_sub_left (delta_ge _ _ _) _).trans hu.1,hu.2⟩

end Myers.K7.Limit
end
