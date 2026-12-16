module

public import EK.FiniteMark

@[expose] public section


namespace EK.Finite.Mark
noncomputable section

private lemma spos : 0 < (S : ℝ) := by unfold S; positivity

private theorem boxes {t : Params} {dep a b c d : Nat} {x y : ℝ}
    (h : tree t dep a b c d = true)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d)
    (hd' : d ≤ S) :
    ∃ i j u v : Nat, i ≤ x ∧ x ≤ j ∧ u ≤ y ∧ y ≤ v ∧ v ≤ S ∧ leaf t i j u v = true := by
  induction dep generalizing a b c d with
  | zero => exact ⟨a,b,c,d,ha,hb,hc,hd,hd',h⟩
  | succ dep ih =>
    rw [tree] at h
    split at h
    · exact ⟨a,b,c,d,ha,hb,hc,hd,hd',by assumption⟩
    split at h <;> rw [Bool.and_eq_true] at h
    · rcases le_total x (↑((a+b)/2 : Nat)) with hx | hx
      · exact ih h.1 ha hx hc hd hd'
      · exact ih h.2 hx hb hc hd hd'
    · have hcd : c ≤ d := by exact_mod_cast hc.trans hd
      rcases le_total y (↑((c+d)/2 : Nat)) with hy | hy
      · exact ih h.1 ha hb hc hy (by omega)
      · exact ih h.2 ha hb hy hd hd'

def val (a : Nat) : ℝ := a / (S : ℝ)

private theorem posVal (a : Nat) : 0 ≤ val a := by
  unfold val
  positivity

private theorem valS (a : Nat) : val a * S = (a : ℝ) :=
  div_mul_cancel₀ _ spos.ne'

private theorem cutoff {t : Params} {a d : Nat}
    (hg : t.g ≤ t.p) (hd : d ≤ S)
    (h : val a * (21/20*(1-val d)+val t.p*val d) ≤ val t.p-val t.g) :
    ¬ 20*(t.p-t.g)*S*S < a*(21*S*(S-d)+20*t.p*d) := by
  intro hh
  have h' := (Nat.cast_lt (α := ℝ)).mpr hh
  push_cast [Nat.cast_sub hg, Nat.cast_sub hd] at h'
  unfold val at h
  have := spos
  field_simp at h
  linarith

private def floorX (t : Params) (a d : Nat) :=
  (5*(a*(3*S*(S-d)+2*t.p*d)-2*(t.p-t.g)*S*S))/(6*a*S)

private theorem floor_le {t : Params} {a d : Nat} {X : ℝ} (hx : 0 ≤ X)
    (hg : t.g ≤ t.p) (hd : d ≤ S)
    (h : val a * (3/2*(1-val d)+val t.p*val d-3/5*X) ≤ val t.p-val t.g) :
    val (floorX t a d) ≤ X := by
  by_cases ha : a = 0
  · simpa [ha, val, floorX] using hx
  by_cases he : a*(3*S*(S-d)+2*t.p*d) < 2*(t.p-t.g)*S*S
  · simpa [val, floorX, Nat.sub_eq_zero_of_le he.le] using hx
  have hfloor : floorX t a d * (6*a*S) ≤
      5*(a*(3*S*(S-d)+2*t.p*d)-2*(t.p-t.g)*S*S) := Nat.div_mul_le_self _ _
  have hf := (Nat.cast_le (α := ℝ)).mpr hfloor
  push_cast [Nat.cast_sub (not_lt.mp he), Nat.cast_sub hg, Nat.cast_sub hd] at hf
  have hs := spos
  unfold val at h ⊢
  field_simp at h
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 6*a*S by positivity)
  linarith

private theorem nonnegV {a c d x : Nat} (hc : c ≤ S) (hd : d ≤ S)
    (hv : 0 ≤ 3/2*(1-val c)*(1-3/2*val a*(1-val d))-val x) :
    4*S*S*x ≤ 3*(S-c)*(2*S*S-3*a*(S-d)) := by
  have hs := spos
  unfold val at hv
  field_simp at hv
  by_cases h : 3*a*(S-d) ≤ 2*S*S
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub h, Nat.cast_sub hc, Nat.cast_sub hd]
    linarith
  · have hh := (Nat.cast_lt (α := ℝ)).mpr (lt_of_not_ge h)
    push_cast [Nat.cast_sub hd] at hh
    have hc' : (c : ℝ) ≤ S := by exact_mod_cast hc
    have he : x = 0 := by
      by_contra hn
      have hp : (0 : ℝ) < (S : ℝ)*S*x := by positivity
      linarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hh.le)]
    simp [he]

private theorem radical {e f u w : Nat} {E F U W : ℝ}
    (he : (e : ℝ) = (2*(S : ℝ)^4)^2 * E)
    (hf : (f : ℝ) = (2*(S : ℝ)^4)^2 * F)
    (hu : (u : ℝ) = (2*(S : ℝ)^4) * U)
    (hw : (w : ℝ) = (2*(S : ℝ)^4) * W)
    (h : below e f (S*S*S*S-u-w) = true) :
    U + Real.sqrt E + (W + Real.sqrt F) < 1/2 := by
  have hh := below_sound h
  have hp : 0 < S*S*S*S-u-w := by
    exact_mod_cast (show (0 : ℝ) < ↑(S*S*S*S-u-w : Nat) from
      lt_of_le_of_lt (by positivity) hh)
  rw [Nat.sub_sub] at hh
  push_cast [Nat.cast_sub (show u+w ≤ S*S*S*S by omega)] at hh
  rw [he,hf,hu,hw,Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by have := spos; positivity)] at hh
  have := spos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(S : ℝ)^4 by positivity)
  linarith

set_option maxHeartbeats 1000000 in
private theorem box_bound {t : Params} {a b c d : Nat}
    (hg : t.g ≤ t.p) (ha : 2*a ≤ S) (hc : c ≤ S) (hd : d ≤ S)
    (hcut : val a * (21/20*(1-val d)+val t.p*val d) ≤ val t.p-val t.g)
    (hv : 0 ≤ 3/2*(1-val c)*(1-3/2*val a*(1-val d))-val (floorX t a d))
    (h : leaf t a b c d = true) :
    val t.A*(3/2*val b*(1-val c)) +
    Real.sqrt (val t.B2*((1-val a)*(3/2*(1-val c)*(1-3/2*val a*(1-val d))-val (floorX t a d)))) +
    min (val t.z*val d/2)
      (val t.C*val t.z*val b*val d/2 + Real.sqrt (val t.D2*((1-val a)*val t.z*val d)/4))
    < 1/2 := by
  let x := floorX t a d
  let V := 3*(S-c)*(2*S*S-3*a*(S-d))-4*S*S*x
  let e := t.B2*((S-a)*V)*S*S*S
  let f := t.D2*(S-a)*t.z*d*S*S*S*S
  let u := 3*t.A*b*(S-c)*S
  have hs := spos
  have hx : 4*S*S*x ≤ 3*(S-c)*(2*S*S-3*a*(S-d)) := nonnegV hc hd hv
  have h1 : ¬ 3*(S-a)*(S-c)*(2*S*S-3*a*(S-d)) < 4*(S-a)*S*S*x := by
    linarith [Nat.mul_le_mul_left (S-a) hx]
  have h2 : 3*a*(S-d) ≤ 2*S*S := by
    nlinarith [Nat.mul_le_mul_left (3*a) (Nat.sub_le S d),Nat.mul_le_mul_right S ha]
  have hh : below e 0 (S*S*S*S-u-t.z*d*S*S) = true ∨
      below e f (S*S*S*S-u-t.C*t.z*b*d) = true := by
    unfold x floorX at h1
    simp only [leaf, cutoff hg hd hcut, ite_false, h1, Bool.or_eq_true] at h
    exact h
  have he : (e : ℝ) = (2*(S : ℝ)^4)^2 *
      (val t.B2*((1-val a)*(3/2*(1-val c)*(1-3/2*val a*(1-val d))-val x))) := by
    unfold e V val
    push_cast [Nat.cast_sub hx,Nat.cast_sub h2,Nat.cast_sub hc,Nat.cast_sub hd,
      Nat.cast_sub (show a ≤ S by omega)]
    field_simp
    ring
  have hu : (u : ℝ) = (2*(S : ℝ)^4) * (val t.A*(3/2*val b*(1-val c))) := by
    unfold u val
    push_cast [Nat.cast_sub hc]
    field_simp
  rcases hh with h3|h3
  · have hw : (↑(t.z*d*S*S : Nat) : ℝ) = (2*(S : ℝ)^4) * (val t.z*val d/2) := by
      unfold val
      push_cast
      field_simp
    have hn := radical he (f := 0) (F := 0) (by simp) hu hw h3
    simp only [Real.sqrt_zero, add_zero] at hn
    exact lt_of_le_of_lt (add_le_add_right (min_le_left _ _) _) hn
  · have hf : (f : ℝ) = (2*(S : ℝ)^4)^2 * (val t.D2*((1-val a)*val t.z*val d)/4) := by
      unfold f val
      push_cast [Nat.cast_sub (show a ≤ S by omega)]
      field_simp
      ring
    have hw : (↑(t.C*t.z*b*d : Nat) : ℝ) = (2*(S : ℝ)^4) * (val t.C*val t.z*val b*val d/2) := by
      unfold val
      push_cast
      field_simp
    exact lt_of_le_of_lt (add_le_add_right (min_le_right _ _) _) (radical he hf hu hw h3)

private theorem val_le {a : Nat} (h : a ≤ S) : val a ≤ 1 :=
  (div_le_one spos).mpr (by exact_mod_cast h)

private theorem corner {a L y d P G m w : ℝ} (ha : 0 ≤ a) (hal : a ≤ L)
    (hd : y ≤ d) (hpm : P ≤ m) (hpg : G ≤ P)
    (h : L*(m*(1-y)+P*y-w) ≤ P-G) :
    a*(m*(1-d)+P*d-w) ≤ P-G := by
  by_cases hn : m*(1-d)+P*d-w ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos ha hn).trans (sub_nonneg.mpr hpg)
  have hdy : m*(1-d)+P*d-w ≤ m*(1-y)+P*y-w := by
    linarith [mul_nonneg (sub_nonneg.mpr hpm) (sub_nonneg.mpr hd)]
  exact (mul_le_mul hal hdy (le_of_not_ge hn) (ha.trans hal)).trans h

private theorem rad_le {L f x : ℝ}
    (hl : 0 < L) (hf : L ≤ f) (hx : 0 ≤ x) :
    (1/f-1)*x ≤ (1-L)*(x/L) := by
  calc
    _ ≤ (1/L-1)*x := mul_le_mul_of_nonneg_right (by gcongr) hx
    _ = _ := by field_simp

/-- The density and spectral hypotheses of (7), with coefficients rounded
outwards according to the rank enclosures. The split parameter in the
table (t/b) is independent of the mark parameter y. -/
structure Densities (t : Params) (L y f h p r x : ℝ) : Prop where
  fpos : 0 < f
  ell : 0 ≤ L
  fle : L ≤ f
  y0 : 0 ≤ y
  y1 : y ≤ 1
  rdef : r = 3/2*L*(1-y)
  h0 : 0 ≤ h
  hle : h ≤ val t.z*L*y
  ple : p ≤ val t.p*(1-L*y)
  x0 : 0 ≤ x
  xle : x ≤ r/2
  variance : 0 ≤ r-r^2-x
  spectral : 1/2 ≤ val t.A*r + Real.sqrt (val t.B2*((1/f-1)*(r-r^2-x))) +
    min (h/f/2) (val t.C*h/2 + Real.sqrt (val t.D2*((1/f-1)*h)/4))

private theorem ell_pos {t : Params} {L y f h p r x : ℝ} (H : Densities t L y f h p r x) :
    0 < L := by
  rcases H.ell.eq_or_lt with hl|hl
  · have hr := H.rdef
    have hh := H.hle
    rw [← hl] at hr hh
    have hr0 : r = 0 := by simpa using hr
    have hh0 : h = 0 := le_antisymm (by simpa using hh) H.h0
    have hx0 : x = 0 := by linarith [H.x0,H.xle]
    have := H.spectral
    norm_num [hr0,hh0,hx0] at this
  exact hl

private theorem p_bounds (k : Nat) (y : Rat) :
    val (params k y).p ≤ 3/4 ∧ val (params k y).p/2 ≤ val (params k y).g := by
  unfold params val
  split_ifs <;>
    norm_num [S,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]

set_option maxHeartbeats 1200000 in
private theorem contradiction_box {t : Params} {L y f h p r x : ℝ}
    (H : Densities t L y f h p r x) (hg : t.g ≤ t.p)
    (hP : val t.p ≤ 3/4) (hl : L ≤ 1/2)
    (fail : val t.g < p-r+3/5*x)
    {a b c d : Nat} (ha : val a ≤ L) (hb : L ≤ val b)
    (hc : val c ≤ y) (hd : y ≤ val d) (hd' : d ≤ S)
    (hit : leaf t a b c d = true) : False := by
  have hL := ell_pos H
  have hy := H.y0
  have hy' := H.y1
  have hpg : val t.g ≤ val t.p := by unfold val; gcongr
  have hcut : val a * (21/20*(1-val d)+val t.p*val d) ≤ val t.p-val t.g := by
    simpa only [sub_zero] using corner (posVal a) ha hd (show val t.p ≤ 21/20 by linarith)
      hpg (w:=0) (by linarith [H.rdef,H.xle,H.ple])
  have hxx : val (floorX t a d) ≤ x/L := by
    apply floor_le (div_nonneg H.x0 hL.le) hg hd'
    apply corner (posVal a) ha hd (by linarith) hpg
    have hxe : L*(x/L) = x := by field_simp
    linarith [H.rdef,H.ple,congrArg (fun w : ℝ => 3/5*w) hxe]
  have hr0 : 0 ≤ r := by linarith [H.xle,H.x0]
  have hr1 : r ≤ 1 := by nlinarith [H.rdef]
  have hrc : 3/2*val a*(1-val d) ≤ r := by
    rw [H.rdef]
    have := posVal a
    have := val_le hd'
    gcongr
  have hrd : r ≤ 3/2*val b*(1-val c) := by
    rw [H.rdef]
    have := posVal b
    gcongr
  have hvc : (r-r^2-x)/L ≤
      3/2*(1-val c)*(1-3/2*val a*(1-val d))-val (floorX t a d) := by
    calc
      _ = 3/2*(1-y)*(1-r)-x/L := by
        rw [H.rdef]; field_simp
      _ ≤ _ := by have := sub_nonneg.mpr (hc.trans hy'); gcongr
  have hvc0 := (div_nonneg H.variance hL.le).trans hvc
  have h2 : 2*a ≤ S := by
    have hl' := (div_le_iff₀ spos).mp (ha.trans hl : val a ≤ 1/2)
    exact_mod_cast (show 2*(a : ℝ) ≤ S by linarith)
  have hc' : c ≤ S := by
    exact_mod_cast (div_le_one spos).mp (hc.trans hy' : val c ≤ 1)
  have hbound := box_bound hg h2 hc' hd' hcut hvc0 hit
  apply (not_lt_of_ge H.spectral)
  refine lt_of_le_of_lt ?_ hbound
  have hA := posVal t.A
  have hB := posVal t.B2
  have hC := posVal t.C
  have hD := posVal t.D2
  have hZ := posVal t.z
  have hd0 := posVal d
  have hb0 := posVal b
  have hh : h/L ≤ val t.z*val d := by
    rw [div_le_iff₀ hL]
    exact H.hle.trans (by nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hZ hL.le)])
  have hhh : h ≤ val t.z*val b*val d := H.hle.trans (by gcongr)
  have hhv : (1/f-1)*h ≤ (1-val a)*val t.z*val d := by
    rw [mul_assoc]
    exact (rad_le hL H.fle H.h0).trans (mul_le_mul (sub_le_sub_left ha 1) hh (div_nonneg H.h0 hL.le) (by linarith))
  have hvv := (rad_le hL H.fle H.variance).trans
    (mul_le_mul (sub_le_sub_left ha 1) hvc (div_nonneg H.variance hL.le) (by linarith))
  have hhf : h/f ≤ val t.z*val d := le_trans (by have := H.h0; have := H.fle; gcongr) hh
  rw [show val t.C*val t.z*val b*val d = val t.C*(val t.z*val b*val d) by ring]
  gcongr

/-- Any verified branch tree gives a two-mark bound. -/
theorem bound_of_tree {t : Params} (ht : run t = true) (hp : val t.p ≤ 3/4)
    (hg : val t.p/2 ≤ val t.g) (hgp : t.g ≤ t.p)
    {L y f h p r x : ℝ} (H : Densities t L y f h p r x) :
    p-r+3/5*x ≤ val t.g := by
  by_contra! fail
  have hL := ell_pos H
  have hy := H.y1
  have hl : L ≤ 1/2 := by
    have hv : L*(21/20*(1-y)+val t.p*y) < val t.p-val t.g := by
      have hple : p ≤ val t.p*(1-L*y) := H.ple
      linarith [H.xle,H.rdef,hple]
    have hpp : val t.p ≤ 3/4 := hp
    have hgg : val t.p/2 ≤ val t.g := hg
    have hm : val t.p ≤ 21/20*(1-y)+val t.p*y := by
      nlinarith
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hm hL.le,
      mul_le_mul_of_nonneg_right h.le (posVal t.p)]
  have hs := spos
  obtain ⟨a,b,c,d,ha,hb',hc,hd,hd',hit⟩ := boxes ht
    (x := L*S) (y := y*S) (by simp; positivity)
    (by rw [show (↑(S/2 : Nat) : ℝ) = (1/2 : ℝ)*S by norm_num [S]]; gcongr)
    (by have := H.y0; simp; positivity) (by simpa using mul_le_mul_of_nonneg_right hy hs.le)
    le_rfl
  exact contradiction_box H hgp hp hl fail ((div_le_iff₀ hs).mpr ha)
    ((le_div_iff₀ hs).mpr hb') ((div_le_iff₀ hs).mpr hc)
    ((le_div_iff₀ hs).mpr hd) hd' hit

/-- The finite-rank two-mark inequality under (7) and the density constraints. -/
theorem marked_bound (k : Nat) (hk : 4 ≤ k) (_hz : k ≤ 63) (yTable : Rat)
    {L y f h p r x : ℝ} (H : Densities (params k yTable) L y f h p r x) :
    p-r+3/5*x ≤ (g k yTable : ℝ) := by
  let t := params k yTable
  obtain ⟨hgp,ht⟩ := enclosure k yTable
  have heg : (g k yTable : ℝ) = val t.g := by
    unfold t val g params
    split_ifs <;> first | omega | norm_num [S,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  rw [heg]
  obtain ⟨hp,hg⟩ := p_bounds k yTable
  exact bound_of_tree ht hp hg hgp H

end
end EK.Finite.Mark
