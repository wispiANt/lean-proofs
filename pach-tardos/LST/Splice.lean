module

public import LST.Arc

@[expose] public section

namespace LST
noncomputable section

structure Splice (a b l r w n k z : ℝ) : Prop where
  ap : 0 < a
  bp : 0 < b
  au : a < 1
  bu : b < 1
  az : a ≤ z
  bz : b ≤ z
  lp : 0 < l
  lc : l < a*b
  rp : 0 < r
  rc : r ≤ a*b
  np : 0 < n
  wu : w < 1
  weight : w = a*n
  loss : k = b*(1-w)
  bound : n+k ≤ 1

namespace Splice
variable {a b l r w n k z x y u v t : ℝ} (h : Splice a b l r w n k z)
include h
theorem cp : 0 < a*b := mul_pos h.ap h.bp
theorem cu : a*b < 1 := (mul_lt_of_lt_one_right h.ap h.bu).trans h.au
theorem zp : 0 < z := h.ap.trans_le h.az
theorem wp : 0 < w := h.weight.symm ▸ mul_pos h.ap h.np
theorem kp : 0 < k := h.loss.symm ▸ mul_pos h.bp (sub_pos.mpr h.wu)

theorem west (hu : 0 ≤ u) (hu' : u ≤ 1) :
    n*backArc b u ≤ 1-arc (a*b) (w*(1-u))-k := by
  have hu0 := sub_nonneg.mpr hu'
  have hu1 : 1-u ≤ 1 := by linarith
  have ha := arcDen_pos h.cp h.cu.le (mul_nonneg h.wp.le hu0)
  have hb := arcDen_pos h.bp h.bu.le hu0
  have ht : 0 ≤ 1-n-k := by linarith only [h.bound]
  have e : (1-k)*arcDen (a*b) (w*(1-u)) - w*arcDen b (1-u) =
      (1-n-k)*a*(u*b+(1-u)*k) := by
    unfold arcDen
    rw [h.loss,h.weight]; ring
  have e' := h.ap
  have e'' := h.bp
  have ek := h.kp
  have he : arc (a*b) (w*(1-u)) ≤ (1-k)*arc b (1-u) := by
    unfold arc
    rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
    have e1 : 0 ≤ (1-k)*arcDen (a*b) (w*(1-u)) - w*arcDen b (1-u) := by rw [e]; positivity
    linarith only [mul_nonneg hu0 e1]
  unfold backArc
  linarith only [he,mul_nonneg ht (sub_nonneg.mpr (arc_unit h.bp h.bu.le hu0 hu1).2)]

theorem east (hv : 0 ≤ v) (hv' : v ≤ 1) :
    -(k*arc a v) ≤ 1-arc (a*b) (w+(1-w)*v)-k := by
  have hs := sub_pos.mpr h.wu
  have ha := arcDen_pos h.cp h.cu.le (add_nonneg h.wp.le (mul_nonneg hs.le hv))
  have hb := arcDen_pos h.ap h.au.le hv
  have ht : 0 ≤ 1-n-k := by linarith only [h.bound]
  have e : arcDen a v - arcDen (a*b) (w+(1-w)*v) = a*(1-n-k)*(1-v) := by
    unfold arcDen; rw [h.loss,h.weight]; ring
  have h0 := sub_nonneg.mpr hv'
  have e1 := h.ap
  have e2 := h.kp
  have he : k*(1-arc a v) ≤ 1-arc (a*b) (w+(1-w)*v) := by
    have hh : w+(1-w)*v ≤ 1 := by linarith only [mul_nonneg hs.le h0]
    have f (d X : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (hx : 0 ≤ X) :
        1-arc d X = d*(1-X)/arcDen d X := by
      simpa [backArc] using backArc_eq hd hd' (sub_le_self 1 hx)
    rw [f a _ h.ap h.au.le hv, f _ _ h.cp h.cu.le (add_nonneg h.wp.le (mul_nonneg hs.le hv)),
      ← mul_div_assoc,div_le_div_iff₀ hb ha,show a*b*(1-(w+(1-w)*v)) = k*(a*(1-v)) by rw [h.loss];ring]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (by rw [e]; positivity)) (by positivity)
  linarith only [he]

theorem left (hx : 0 ≤ x) (hxy : x ≤ y) (he : u = y+z*x) (hu : u ≤ 1) :
    n*backArc l y + n/z*backArc l x ≤ 1-arc (a*b) (w*(1-u))-k ∧
    (n*backArc l y + n/z*backArc l x = 1-arc (a*b) (w*(1-u))-k →
      x = 0 ∧ (u = 0 ∨ u = 1)) := by
  have hz := h.zp
  have hn := h.np
  have hu0 := add_nonneg (hx.trans hxy) (mul_nonneg hz.le hx)
  rw [← he] at hu0
  obtain ⟨b1,e1⟩ := left_mix hz h.bp h.bu h.lp
    (h.lc.trans (mul_lt_of_lt_one_left h.bp h.au))
    (h.lc.trans_le (mul_le_mul_of_nonneg_right h.az h.bp.le))
    (h.lc.trans_le (by rw [sq]; exact mul_le_mul h.az h.bz h.bp.le hz.le)) hx hxy he hu
  have b2 := h.west hu0 hu
  rw [show n*backArc l y + n/z*backArc l x = n/z*(z*backArc l y + backArc l x) by field_simp]
  have h1 := div_pos hn hz
  have h2 : n/z*(z*backArc b u) = n*backArc b u := by field_simp
  exact ⟨(mul_le_mul_of_nonneg_left b1 h1.le).trans (h2.le.trans b2),fun eq =>
    e1 (le_antisymm b1 ((mul_le_mul_iff_right₀ h1).mp (by rw [eq,h2];exact b2)))⟩

theorem right (hx : 0 ≤ x) (hxy : x ≤ y) (he : v = y+x/z) (hv : v ≤ 1) :
    -(k*arc r y + z*k*arc r x) ≤ 1-arc (a*b) (w+(1-w)*v)-k ∧
    (-(k*arc r y + z*k*arc r x) = 1-arc (a*b) (w+(1-w)*v)-k →
      (x = 0 ∧ (v = 0 ∨ v = 1)) ∨ (x = y ∧ r = a*b)) := by
  have hz := h.zp
  have ek := h.kp
  have hv0 := add_nonneg (hx.trans hxy) (div_nonneg hx hz.le)
  rw [← he] at hv0
  have m1 : a*b ≤ z*a := by rw [mul_comm z]; exact mul_le_mul_of_nonneg_left h.bz h.ap.le
  have m2 : a*b ≤ z^2 := by rw [sq];exact mul_le_mul h.az h.bz h.bp.le hz.le
  obtain ⟨b1,e1⟩ := right_mix hz h.ap h.au h.rp
    (h.rc.trans_lt (mul_lt_of_lt_one_right h.ap h.bu)) (h.rc.trans m1) (h.rc.trans m2) hx hxy he hv
  have b2 := h.east hv0 hv
  have b3 := mul_le_mul_of_nonneg_left b1 ek.le
  refine ⟨by linarith only [b2,b3], fun eq => ?_⟩
  rcases e1 (le_antisymm b1 ((mul_le_mul_iff_right₀ ek).mp (by linarith only [eq,b2]))) with e|⟨e,f⟩
  · exact .inl e
  · exact .inr ⟨e,le_antisymm h.rc (f.elim (fun g => g.symm ▸ m1) (fun g => g.symm ▸ m2))⟩


theorem across (hu : 0 < u) (hv : 0 < v) (huv : u+v ≤ 1)
    (ht : t = w*(1-u)+(1-w)*v) :
    n*backArc l u - k*arc r v < 1-arc (a*b) t-k := by
  have hw := h.wp
  have hs := sub_pos.mpr h.wu
  have hn := h.np
  have hk := h.kp
  have ht0 : 0 < t := by linarith only [ht,mul_pos hw (show 0 < 1-u by linarith),mul_pos hs hv]
  have ht1 : t < 1 := by linarith only [ht,mul_pos hw hu,mul_pos hs (show 0 < 1-v by linarith)]
  have hu' : u ≤ 1-t := by linarith only [ht,mul_nonneg hs.le (sub_nonneg.mpr huv)]
  have hv' : v ≤ t := by linarith only [ht,mul_nonneg hw.le (sub_nonneg.mpr huv)]
  let C := 1-arc (a*b) t-k
  have edge : n*backArc l (1-t) - k*arc r t < C := by
    obtain ⟨e,f⟩ := arc_compare h.lp h.lc.le h.cu.le ht0.le ht1.le
    have ee := lt_of_le_of_ne e (fun g => by rcases f g with g|g|g <;> linarith [h.lc])
    have er := (arc_compare h.rp h.rc h.cu.le ht0.le ht1.le).1
    have eb := (arc_unit h.cp h.cu.le ht0.le ht1.le).2
    rw [backArc,sub_sub_cancel]
    unfold C
    linarith only [mul_lt_mul_of_pos_left ee hn,mul_le_mul_of_nonneg_left er hk.le,
      mul_nonneg (sub_nonneg.mpr h.bound) (sub_nonneg.mpr eb)]
  suffices ∃ d X Y : ℝ, 0 < d ∧ d ≤ 1 ∧ X ≤ 1 ∧ 0 ≤ Y ∧
      u = blend d X (1-t) ∧ v = blend d Y t ∧ n*backArc l X-k*arc r Y ≤ C by
    obtain ⟨d,X,Y,hd,hd',hx,hy,ex,ey,hc⟩ := this
    rw [ex,ey]
    have hl := backArc_chord h.lp (h.lc.trans h.cu) hx (sub_le_self 1 ht0.le) hd.le hd'
    have hr := (arc_chord h.rp (h.rc.trans_lt h.cu) hy ht0.le hd.le hd').1
    change _ < C
    have e := mul_le_mul_of_nonneg_left hl hn.le
    have f := mul_le_mul_of_nonneg_left hr hk.le
    conv_rhs at e => rhs; unfold blend
    conv_lhs at f => rhs; unfold blend
    linarith only [e,f,mul_lt_mul_of_pos_left edge hd,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hd')]
  rcases le_total t w with htw|htw
  · let X := 1-t/w
    have hx : 0 ≤ X := sub_nonneg.mpr ((div_le_one hw).mpr htw)
    have hx' : X ≤ 1 := sub_le_self _ (div_nonneg ht0.le hw.le)
    refine ⟨v/t,X,0,div_pos hv ht0,(div_le_one ht0).mpr hv',hx',le_rfl,?_,?_,?_⟩
    · unfold blend X; field_simp; linear_combination t*ht
    · simp [blend,div_mul_cancel₀ _ ht0.ne']
    · have hl := (h.left (le_refl (0:ℝ)) hx (by ring : X = X+z*0) hx').1
      rw [show w*(1-X) = t by unfold X;field_simp;ring] at hl
      simpa [C] using hl
  · let Y := (t-w)/(1-w)
    have hy : 0 ≤ Y := div_nonneg (sub_nonneg.mpr htw) hs.le
    have hy' : Y ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hp := sub_pos.mpr ht1
    refine ⟨u/(1-t),0,Y,div_pos hu hp,(div_le_one hp).mpr hu',zero_le_one,hy,?_,?_,?_⟩
    · simp [blend,div_mul_cancel₀ _ hp.ne']
    · unfold blend Y; field_simp; linear_combination (t-1)*ht
    · have hr := (h.right (le_refl (0:ℝ)) hy (by simp : Y = Y+0/z) hy').1
      rw [show w+(1-w)*Y = t by unfold Y;field_simp;ring] at hr
      simpa [C] using hr
end Splice
end
end LST
