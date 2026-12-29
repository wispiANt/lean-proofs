module

public import Myers.SparseSize

@[expose] public section

namespace Myers.K7.Spr
open Finset Rect
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)

theorem utangent {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u o s h m y ≤ u o s h m x + sl o s h m x * (y-x) := by
  have hw := Wpos s m
  have hv := Vpos o s m
  have e := (props o s h).U_tan (x*W s m) (y*W s m) (by positivity) (by positivity)
  unfold u sl
  field_simp
  rw [mul_comm x (W s m)] at e
  linarith

theorem umono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) : u o s h m x ≤ u o s h m y :=
  div_le_div_of_nonneg_right ((props o s h).U_mono _ _ (mul_nonneg hx (Wpos _ _).le)
    (mul_le_mul_of_nonneg_right hxy (Wpos _ _).le)) (area_pos _ _ _).le

include c

theorem center_I : u o s h m 1 = (I o s h m : ℚ)/(W s m*V o s m) + l o s h m := by
  have h1 := c.lo
  have h2 := c.hm
  have hi : I o s h (m+1) = I o s h m + R s m * w (s+o.toNat) (h-m) :=
    sum_range_succ _ _
  have he : R (s+o.toNat) (h-m) = R (s+o.toNat) (h-(m+1)) + w (s+o.toNat) (h-m) := by
    have e := R_sub (s+o.toNat) (h-(m+1))
    rwa [show h-(m+1)+1=h-m by omega] at e
  rw [u,one_mul,U_step o s h (x:=W s m) (step_R s h m c.s1 c.sm),hi,Q,ite_eq_left (by omega),
      l,show B (s+o.toNat) (h-m) = (R (s+o.toNat) (h-m):ℚ) from rfl,he]
  push_cast
  have hw := Wpos s m
  have hv := Vpos o s m
  field_simp
  unfold W B
  ring

theorem u_middle {x : ℚ} (hx : B s (m-1) ≤ x * W s m) (hx' : x ≤ 1) :
    u o s h m x = u o s h m 1 - (1-x)*l o s h m := by
  by_cases he : x=1
  · simp [he]
  have hw := Wpos s m
  have hv := Vpos o s m
  have h1 := c.sm
  have hs : Step s h (x*W s m) m := by
    refine ⟨by omega,fun i hi => ?_,fun i hi _ => ?_⟩
    · exact le_trans (by unfold B; exact_mod_cast R_mono s (show i ≤ m-1 by omega)) hx
    · refine lt_of_lt_of_le (mul_lt_of_lt_one_left hw (lt_of_le_of_ne hx' he)) ?_
      unfold W B; exact_mod_cast R_mono s hi
  rw [center_I c o,u,U_step o s h hs,Q,ite_eq_left h1,l]
  field_simp
  unfold B
  ring

theorem u_min {x : ℚ} (hx : 1/17 ≤ x) :
    u o s h m 1 - (1-min x 1)*l o s h m ≤ u o s h m x := by
  have hw := Wpos s m
  rcases le_total x 1 with he|he
  · have hh : B s (m-1) ≤ x*W s m :=
      (prev c).trans (by linarith [mul_le_mul_of_nonneg_right hx hw.le])
    rw [min_eq_left he,u_middle c o hh he]
  rw [min_eq_right he,sub_self,zero_mul,sub_zero]
  exact umono o (by norm_num) he

theorem sl_middle {x : ℚ} (hx : B s (m-1) ≤ x * W s m) : sl o s h m x ≤ l o s h m := by
  have h1 := c.hm
  have h2 := c.sm
  have e := (props o s h).l_anti (R s (m-1)) (x*W s m) (by positivity) hx
  rw [slope_step o s h (step_R s h (m-1) c.s1 (by omega)),
    show m-1+1=m by omega,Q,ite_eq_left h2] at e
  exact div_le_div_of_nonneg_right e (Vpos _ _ _).le

theorem sl_top {x : ℚ} (hx : 1 ≤ x) :
    sl o s h m x ≤ (if h=2*m then 1/17 else 1) := by
  have h1 := c.hm
  have h2 := c.lo
  have h3 := c.hi
  have hw := Wpos s m
  have hv := Vpos o s m
  have e := (props o s h).l_anti (R s m) (x*W s m) hw.le (le_mul_of_one_le_left hw.le hx)
  rw [slope_step o s h (step_R s h m c.s1 c.sm),Q,ite_eq_left (by omega)] at e
  refine le_trans (div_le_div_of_nonneg_right e hv.le) ?_
  split
  · rw [show h-(m+1)=m-1 by omega]
    have e' := prev (s:=s+o.toNat) (h:=h) (m:=m) ⟨by have := c.hs; omega,
      c.hm,by have := c.big; omega,c.lo,c.hi⟩
    rw [div_le_iff₀ hv]
    exact e'.trans (le_of_eq (by unfold V W; ring))
  · rw [show h-(m+1)=m by omega,div_le_iff₀ hv,one_mul]
    exact le_rfl

theorem u_top {x : ℚ} (hx : 0 ≤ x) {k : ℚ} (hk : 1 ≤ k) (hxk : x ≤ k) :
    u o s h m x ≤ u o s h m 1 + (if h=2*m then 1/17 else 1)*(k-1) := by
  refine (umono o hx hxk).trans ?_
  refine (utangent (s:=s) (h:=h) (m:=m) (x:=1) o (by norm_num) (by linarith : 0 ≤ k)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (sl_top c o le_rfl) (sub_nonneg.mpr hk)) _

theorem T_top : T s h (W s m) ≤ (if h=2*m then 1/17 else 1) * W s m := by
  have h1 := c.hm
  have h2 := c.lo
  have h3 := c.hi
  rw [(formula false s h).T_step (W s m) _ (Wpos _ _).le (step_R s h m c.s1 c.sm),ite_eq_left (by omega)]
  split
  · rw [show h-(m+1)=m-1 by omega]
    exact (prev c).trans (le_of_eq (by ring))
  · rw [show h-(m+1)=m by omega,one_mul]
    exact le_rfl

end Myers.K7.Spr
