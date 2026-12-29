module

public import Myers.ScalarSteps
public import Myers.ScalarReduce
public import Myers.RectRegion

@[expose] public section

/-! Tail of the kernel. A single tangent at b-e suffices in the third
case of the tail estimate, retaining the dependence of f(a) on u. -/
namespace Myers.K7
open Rect
variable (o : Bool) (s h : ℕ)

theorem step_exists (x : ℚ) : ∃ i, Step s h x i := by
  have hex : ∃ i, h < i ∨ x < R s i := ⟨h+1,Or.inl (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl (Nat.lt_succ_self _)), ?_, ?_⟩
  · intro p hp
    exact le_of_not_gt fun he => Nat.find_min hex hp (.inr he)
  · intro p hp hp'
    have hle := hp.trans hp'
    exact lt_of_lt_of_le ((Nat.find_spec hex).resolve_left (not_lt.mpr hle))
      (by exact_mod_cast R_mono s hp)

def f (x : ℚ) := (I o s h (h+1) : ℚ) - U o s h x

theorem f_nonneg (x : ℚ) : 0 ≤ f o s h x := by
  rw [f,← U_top,sub_nonneg,U,U,Z_symm o s h x,← Z_cap o s h _ x]
  exact Z_mono o s h (by positivity) (min_le_right _ _)

theorem A_sat {x y : ℚ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (ht : T s h y ≤ x) :
    A o s h x y = f o s h y := by
  obtain ⟨i,hi⟩ := step_exists s h x
  obtain ⟨j,hj⟩ := step_exists s h y
  apply A_tail o s h hi hj
  by_contra! hn
  rw [(formula o s h).T_step y j hy hj,ite_eq_left (by omega)] at ht
  exact (hi.2.2 (h-j) (by omega) (by omega)).not_ge ht

theorem A_scale {x y d : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x ≤ d)
    (hd' : 0 < d) (ht : T s h y ≤ d) :
    x * f o s h y ≤ d * A o s h x y := by
  have hp := props o s h
  have he := hp.A_chord y hy 0 d (x/d) le_rfl hd'.le (div_nonneg hx hd'.le)
    ((div_le_one hd').mpr hd)
  have h0 : A o s h 0 y = 0 := by rw [A,hp.U_zero,hp.Z_zero y hy,sub_zero]
  simp only [mix,h0,mul_zero,zero_add,div_mul_cancel₀ x hd'.ne',A_sat o s h hd'.le hy ht] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ hd',mul_comm _ d] at he
  exact he

theorem win_b {u b : ℚ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (he : U o s h (u+b+b) ≤ U o s h u + A o s h b u) : Good o s h (u+b) b := by
  refine ⟨b,hb,le_rfl,by linarith,?_⟩
  rw [F,add_sub_cancel_right,sub_self,A,A,Z_zero,(props o s h).U_zero,
    Z_symm o s h u b]
  unfold A at he
  linarith

theorem win_zero {u b : ℚ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (ht : T s h u ≤ b ∨ T s h b ≤ u) : Good o s h (u+b) b := by
  apply win_b o s h hu hb
  have hn := f_nonneg o s h (u+b+b)
  rw [f] at hn
  rcases ht with ht|ht
  · rw [A_sat o s h hb hu ht,f]
    linarith
  · have he := A_sat o s h hu hb ht
    rw [A,Z_symm o s h u b,f] at he
    rw [A]
    linarith

theorem win_far {u b : ℚ} (hu : 0 ≤ u) (hb : 0 < b)
    (he : 2*T s h u * slope o s h u ≤ f o s h u) : Good o s h (u+b) b := by
  by_cases hs : T s h u ≤ b
  · exact win_zero o s h hu hb.le (.inl hs)
  have hd := lt_of_not_ge hs
  have ht := (props o s h).U_tan u (u+b+b) hu (by linarith)
  apply win_b o s h hu hb.le
  have hc := A_scale o s h hb.le hu hd.le (hb.trans hd) le_rfl
  have hk : 2*b*slope o s h u ≤ A o s h b u := by
    apply le_of_mul_le_mul_left _ (hb.trans hd)
    linarith [mul_le_mul_of_nonneg_left he hb.le]
  linarith

theorem ratio_bound {d e u v w z : ℚ} (hd : 0 < d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (heq : d = u+e) (hw : 0 ≤ w)
    (ht : 5*d*(v-w) ≤ 2*e*v) (ha : 5*d*(w-z) ≤ 2*u*w) :
    d*(v-w) ≤ e*z := by
  have hq : 0 < 5*d-2*e := by linarith
  have hk : 2*d*w ≤ (5*d-2*e)*z := by
    apply le_of_mul_le_mul_left _ (show 0 < 5*d by positivity)
    have hpos : 0 ≤ (5*d^2+4*e*u)*w := by positivity
    rw [show u = d-e by linarith] at ha hpos
    linarith only [mul_le_mul_of_nonneg_left ha hq.le,hpos]
  apply le_of_mul_le_mul_left _ hq
  linarith only [mul_le_mul_of_nonneg_left ht hd.le,mul_le_mul_of_nonneg_left hk he]

theorem win_close {u b e : ℚ} (hu : 0 ≤ u) (hb : 0 ≤ b) (he : 0 < e)
    (heb : e ≤ b) (heq : T s h b = u+e)
    (ht : 5*T s h b*slope o s h (b-e) ≤ 2*f o s h (b-e))
    (ha : 5*T s h b*slope o s h b ≤ 2*f o s h b) : Good o s h (u+b) b := by
  have hp := formula o s h
  have hd : 0 < T s h b := by linarith
  have hab := add_nonneg hu hb
  have ht' := hp.U_tan (b-e) b (sub_nonneg.mpr heb) hb
  have ha' := hp.U_tan b (u+b) hb hab
  have hk : T s h b*(f o s h (b-e)-f o s h b) ≤ e*f o s h (u+b) := by
    apply ratio_bound hd he.le hu heq (f_nonneg o s h b)
    · unfold f at *
      linarith only [mul_le_mul_of_nonneg_left ht' hd.le,mul_le_mul_of_nonneg_left ht he.le]
    · unfold f at *
      linarith only [mul_le_mul_of_nonneg_left ha' hd.le,mul_le_mul_of_nonneg_left ha hu]
  have hc := A_scale o s h he.le hab (by linarith : e ≤ T s h b) hd
    (hp.T_anti b (u+b) hb (by linarith))
  have hm := le_of_mul_le_mul_left (hk.trans hc) hd
  refine ⟨b-e,sub_nonneg.mpr heb,by linarith,by linarith,?_⟩
  rw [F,show u+b-(b-e)=u+e by ring,show b-(b-e)=e by ring,
    A_sat o s h (add_nonneg hu he.le) hb heq.le]
  have hn := f_nonneg o s h (u+b+b)
  unfold f at hm hn ⊢
  linarith
