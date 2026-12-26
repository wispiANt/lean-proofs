module

public import LST.Bands

@[expose] public section

namespace LST
noncomputable section

def arcDen (c x : ℝ) := c + (1-c)*x
def arc (c x : ℝ) := x / arcDen c x
def backArc (c x : ℝ) := 1 - arc c (1-x)

variable {c d x y t z U : ℝ}

theorem arcDen_pos (hc : 0 < c) (hc' : c ≤ 1) (hx : 0 ≤ x) : 0 < arcDen c x :=
  add_pos_of_pos_of_nonneg hc (mul_nonneg (sub_nonneg.mpr hc') hx)

@[simp] theorem arc_zero (c : ℝ) : arc c 0 = 0 := by simp [arc]
@[simp] theorem arc_one (c : ℝ) : arc c 1 = 1 := by simp [arc,arcDen]
@[simp] theorem backArc_zero (c : ℝ) : backArc c 0 = 0 := by simp [backArc]
@[simp] theorem backArc_one (c : ℝ) : backArc c 1 = 1 := by simp [backArc]

theorem arc_unit (hc : 0 < c) (hc' : c ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ arc c x ∧ arc c x ≤ 1 := by
  have hd := arcDen_pos hc hc' hx
  exact ⟨div_nonneg hx hd.le,(div_le_one hd).mpr (by
    unfold arcDen; linarith only [mul_nonneg hc.le (sub_nonneg.mpr hx')])⟩

theorem arc_compare (hc : 0 < c) (h : c ≤ d) (hd : d ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    arc d x ≤ arc c x ∧ (arc d x = arc c x → c = d ∨ x = 0 ∨ x = 1) := by
  unfold arc
  have a := arcDen_pos hc (h.trans hd) hx
  have b := arcDen_pos (hc.trans_le h) hd hx
  rw [div_le_div_iff₀ b a,div_eq_div_iff b.ne' a.ne']
  have e : x * arcDen d x - x * arcDen c x = (d-c)*x*(1-x) := by unfold arcDen;ring
  refine ⟨sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hx)
    (sub_nonneg.mpr hx')), fun he => ?_⟩
  rw [he,sub_self] at e
  rcases mul_eq_zero.mp e.symm with h1|h1
  · exact (mul_eq_zero.mp h1).imp (fun k => (sub_eq_zero.mp k).symm) Or.inl
  · exact .inr (.inr (sub_eq_zero.mp h1).symm)

theorem arc_chord (hc : 0 < c) (hc' : c < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    blend t (arc c x) (arc c y) ≤ arc c (blend t x y) ∧
    (blend t (arc c x) (arc c y) = arc c (blend t x y) → t = 0 ∨ t = 1 ∨ x = y) := by
  have a := arcDen_pos hc hc'.le hx
  have b := arcDen_pos hc hc'.le hy
  have h1 := sub_nonneg.mpr ht'
  have k := sub_pos.mpr hc'
  have m := arcDen_pos hc hc'.le (show 0 ≤ blend t x y by unfold blend; positivity)
  have e : arc c (blend t x y) - blend t (arc c x) (arc c y) =
      c*(1-c)*t*(1-t)*(x-y)^2 / (arcDen c x * arcDen c y * arcDen c (blend t x y)) := by
    unfold arc
    conv_lhs => rhs; unfold blend
    field_simp
    unfold arcDen blend; ring
  refine ⟨sub_nonneg.mp (by rw [e]; positivity),fun h => ?_⟩
  by_contra! hn
  have h2 := lt_of_le_of_ne ht (Ne.symm hn.1)
  have h3 := sub_pos.mpr (lt_of_le_of_ne ht' hn.2.1)
  have h4 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2.2)
  exact (sub_pos.mp (show 0 < _ by rw [e]; positivity)).ne h

theorem backArc_chord (hc : 0 < c) (hc' : c < 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    backArc c (blend t x y) ≤ blend t (backArc c x) (backArc c y) := by
  have he := (arc_chord hc hc' (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) ht ht').1
  rw [show blend t (1-x) (1-y) = 1-blend t x y by unfold blend; ring] at he
  unfold backArc blend
  unfold blend at he
  linarith only [he]

theorem backArc_eq (hc : 0 < c) (hc' : c ≤ 1) (hx : x ≤ 1) :
    backArc c x = c*x / arcDen c (1-x) := by
  have h := arcDen_pos hc hc' (sub_nonneg.mpr hx)
  unfold backArc arc
  field_simp
  unfold arcDen; ring

theorem diagonal_right (hz : 0 < z) (hc : 0 < c) (hc' : c < 1)
    (hd : 0 < d) (hd' : d < 1) (h : d ≤ z*c) (h' : d ≤ z^2)
    (hu : 0 < U) (hu' : U ≤ 1) :
    arc c U ≤ (1+z)*arc d (z*U/(1+z)) ∧
    (arc c U = (1+z)*arc d (z*U/(1+z)) → d = z*c ∨ d = z^2) := by
  have hp : 0 < 1+z := by positivity
  have a := arcDen_pos hc hc'.le hu.le
  have b := arcDen_pos hd hd'.le (show 0 ≤ z*U/(1+z) by positivity)
  have e : ((1+z)*arc d (z*U/(1+z)) - arc c U) =
      U*((1-U)*(1+z)*(z*c-d)+U*(z^2-d)) /
      ((1+z)*arcDen c U*arcDen d (z*U/(1+z))) := by
    unfold arc; field_simp; unfold arcDen; field_simp; ring
  have h1 := sub_nonneg.mpr hu'
  have h2 := sub_nonneg.mpr h
  have h3 := sub_nonneg.mpr h'
  refine ⟨sub_nonneg.mp (by rw [e]; positivity),fun he => ?_⟩
  right
  by_contra hn
  have := sub_pos.mpr (lt_of_le_of_ne h' hn)
  exact (sub_pos.mp (show 0 < _ by rw [e]; positivity)).ne he

theorem diagonal_left (hz : 0 < z) (hc : 0 < c) (hc' : c < 1)
    (hd : 0 < d) (hd' : d < 1) (h : d < z*c) (h' : d < z^2)
    (hu : 0 < U) (hu' : U ≤ 1) :
    (1+z)*backArc d (U/(1+z)) < z*backArc c U := by
  have hp : 0 < 1+z := by positivity
  have hl : U/(1+z) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have a := arcDen_pos hc hc'.le (sub_nonneg.mpr hu')
  have b := arcDen_pos hd hd'.le (sub_nonneg.mpr hl)
  have e : z*backArc c U - (1+z)*backArc d (U/(1+z)) =
      U*((1-U)*(1+z)*(z*c-d)+U*c*(z^2-d)) /
      ((1+z)*arcDen c (1-U)*arcDen d (1-U/(1+z))) := by
    rw [backArc_eq hc hc'.le hu',backArc_eq hd hd'.le hl]
    generalize eq : arcDen d (1-U/(1+z)) = D at b ⊢
    field_simp; rw [← eq]; unfold arcDen; field_simp; ring
  have h1 := sub_nonneg.mpr hu'
  have h2 := sub_pos.mpr h
  have h3 := sub_pos.mpr h'
  exact sub_pos.mp (by rw [e]; positivity)


theorem right_mix (hz : 0 < z) (hc : 0 < c) (hc' : c < 1)
    (hd : 0 < d) (hdc : d < c) (h : d ≤ z*c) (h' : d ≤ z^2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (he : U = y+x/z) (hu' : U ≤ 1) :
    arc c U ≤ arc d y + z*arc d x ∧
    (arc c U = arc d y + z*arc d x → (x = 0 ∧ (U = 0 ∨ U = 1)) ∨
      (x = y ∧ (d = z*c ∨ d = z^2))) := by
  have hy := hx.trans hxy
  have hu : 0 ≤ U := by rw [he]; positivity
  rcases hu.eq_or_lt with h0|hu
  · have h1 : y = 0 := by linarith [div_nonneg hx hz.le]
    have h2 : x = 0 := by linarith
    simp [h1,h2,← h0]
  let a := z*U/(1+z)
  have ha : 0 < a := by unfold a; positivity
  have ea : a*(1+z) = z*U := div_mul_cancel₀ _ (by positivity)
  have eu : z*U = z*y+x := by rw [he]; field_simp
  have hxa : x ≤ a := (le_div_iff₀ (by positivity : 0 < 1+z)).mpr
    (by linarith only [eu,mul_le_mul_of_nonneg_left hxy hz.le])
  let t := x/a
  have ht : 0 ≤ t := div_nonneg hx ha.le
  have ht' : t ≤ 1 := (div_le_one ha).mpr hxa
  have ex : blend t 0 a = x := by simp [blend,t,div_mul_cancel₀ _ ha.ne']
  have ey : blend t U a = y := by
    unfold blend at *
    apply mul_left_cancel₀ hz.ne'
    have et : t*a = x := div_mul_cancel₀ _ ha.ne'
    linear_combination eu + t*ea - et
  have hd' := hdc.trans hc'
  obtain ⟨bx,_⟩ := arc_chord hd hd' (le_refl (0:ℝ)) ha.le ht ht'
  obtain ⟨by',sy⟩ := arc_chord hd hd' hu.le ha.le ht ht'
  rw [ex,arc_zero] at bx
  rw [ey] at by' sy
  obtain ⟨hl,sl⟩ := arc_compare hd hdc.le hc'.le hu.le hu'
  obtain ⟨hr,sr⟩ := diagonal_right hz hc hc' hd hd' h h' hu hu'
  change arc c U ≤ (1+z)*arc d a at hr
  have hb : arc c U ≤ blend t (arc d U) (arc d a) + z*blend t 0 (arc d a) := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hr ht]
  have bz := mul_le_mul_of_nonneg_left bx hz.le
  refine ⟨hb.trans (add_le_add by' bz),fun eq => ?_⟩
  rcases sy (by linarith only [hb,bz,by',eq]) with h0|h1|h2
  · simp [h0,blend] at ex ey
    subst x y; simp at eq
    exact .inl ⟨rfl,(sl eq).resolve_left hdc.ne⟩
  · simp [h1,blend] at ex ey
    subst x y
    exact .inr ⟨rfl,sr (by rw [eq];ring)⟩
  · rw [h2] at ea
    linarith

theorem left_mix (hz : 0 < z) (hc : 0 < c) (hc' : c < 1)
    (hd : 0 < d) (hdc : d < c) (h : d < z*c) (h' : d < z^2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (he : U = y+z*x) (hu' : U ≤ 1) :
    z*backArc d y + backArc d x ≤ z*backArc c U ∧
    (z*backArc d y + backArc d x = z*backArc c U → x = 0 ∧ (U = 0 ∨ U = 1)) := by
  have hy := hx.trans hxy
  have hu : 0 ≤ U := by rw [he]; positivity
  rcases hu.eq_or_lt with h0|hu
  · have h1 : y = 0 := by linarith [mul_nonneg hz.le hx]
    have h2 : x = 0 := by linarith
    simp [h1,h2,← h0]
  let a := U/(1+z)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < 1+z)).mpr (by linarith)
  have ea : a*(1+z) = U := div_mul_cancel₀ _ (by positivity)
  have hxa : x ≤ a := (le_div_iff₀ (by positivity : 0 < 1+z)).mpr (by linarith)
  let t := x/a
  have ht : 0 ≤ t := div_nonneg hx ha.le
  have ht' : t ≤ 1 := (div_le_one ha).mpr hxa
  have ex : blend t 0 a = x := by simp [blend,t,div_mul_cancel₀ _ ha.ne']
  have ey : blend t U a = y := by
    unfold blend
    have et : t*a = x := div_mul_cancel₀ _ ha.ne'
    linear_combination he + t*ea - z*et
  have hd' := hdc.trans hc'
  have bx := backArc_chord hd hd' zero_le_one ha' ht ht'
  have by' := backArc_chord hd hd' hu' ha' ht ht'
  rw [ex,backArc_zero] at bx
  rw [ey] at by'
  obtain ⟨hl,sl⟩ := arc_compare hd hdc.le hc'.le (sub_nonneg.mpr hu') (sub_le_self 1 hu.le)
  have bl : backArc d U ≤ backArc c U := sub_le_sub_left hl _
  have hr : (1+z)*backArc d a < z*backArc c U := diagonal_left hz hc hc' hd hd' h h' hu hu'
  rcases ht.eq_or_lt with h0|ht
  · simp [← h0,blend] at ex ey
    subst x y
    rw [backArc_zero,add_zero,mul_le_mul_iff_right₀ hz,mul_right_inj' hz.ne']
    refine ⟨bl,fun eq => ⟨rfl, .inr ?_⟩⟩
    unfold backArc at eq
    rcases sl (by linarith only [eq]) with k|k|k <;> linarith
  · unfold blend at bx by'
    have lt : z*backArc d y + backArc d x < z*backArc c U := by
      linarith only [mul_le_mul_of_nonneg_left by' hz.le,bx,
        mul_le_mul_of_nonneg_left bl (mul_nonneg hz.le (sub_nonneg.mpr ht')),
        mul_lt_mul_of_pos_left hr ht]
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩
end
end LST
