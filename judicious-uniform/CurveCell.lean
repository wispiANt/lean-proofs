module

public import OddsChord

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
open Large
variable {r h : ℕ} {a b d w p v l u t : ℝ} (P : Data r a b d w)
include P

lemma curve_der (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (tau0 r a b) (tau0 r a b p * (r/p - rate0 r a b p)) p := by
  have ha := P.ha
  have hd := P.toSplit.den_pos r hp.2
  have hq := sub_pos.mpr hp.2
  have hp0 := hp.1
  have he : HasDerivAt (fun x : ℝ => (x/a)^r) ((p/a)^r * (r/p)) p := by
    have hn := P.rank
    refine (((hasDerivAt_id' p).div_const a).pow r).congr_deriv ?_
    conv_rhs => rw [show r = r-1+1 by omega, pow_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    field_simp
  refine (he.div (P.toSplit.den_der r hp.2) hd.ne').congr_deriv ?_
  change _ = (p/a)^r / Large.den r a b p * _
  unfold rate0
  field_simp

lemma near_le (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (side : (p ≤ v ∧ v ≤ a) ∨ (a ≤ v ∧ v ≤ p)) :
    tau0 r a b p ≤ tau0 r a b v := by
  rcases side with ⟨h,g⟩|⟨g,h⟩
  · have sub := Icc_subset_Ioo hp.1 hv.2
    have H (y) (hy : y ∈ Icc p v) := P.curve_der (sub hy)
    apply monotoneOn_of_deriv_nonneg (convex_Icc p v)
      (fun y hy => (H y hy).continuousAt.continuousWithinAt)
      (fun y hy => (H y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro y hy
    have hy' := interior_subset hy
    have gy := hy'.2.trans g
    rw [(H y hy').deriv]
    exact mul_nonneg (budget0 P.ha P.hb P.sum P.lo (sub hy') r).1.le (sub_nonneg.mpr
      ((P.rate_mono (sub hy') P.ap gy).trans (P.at_a.le.trans
      (div_le_div_of_nonneg_left P.rank_pos.le (sub hy').1 gy))))
  · have sub := Icc_subset_Ioo hv.1 hp.2
    have H (y) (hy : y ∈ Icc v p) := P.curve_der (sub hy)
    apply antitoneOn_of_deriv_nonpos (convex_Icc v p)
      (fun y hy => (H y hy).continuousAt.continuousWithinAt)
      (fun y hy => (H y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro y hy
    have hy' := interior_subset hy
    have gy := g.trans hy'.1
    rw [(H y hy').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (budget0 P.ha P.hb P.sum P.lo (sub hy') r).1.le
      (sub_nonpos.mpr ((div_le_div_of_nonneg_left P.rank_pos.le P.ha gy).trans
        (P.at_a.ge.trans (P.rate_mono P.ap (sub hy') gy))))

/-- On a canonical cell, use the endpoint nearest the split. At that
position check only the highest rank and both reciprocal odds endpoints. -/
theorem curve_cell {s : ℝ} (hh : r ≤ h) (hp : p ∈ Ioo (0:ℝ) 1) (hd : d ≤ p)
    (hv : v ∈ Ioo (0:ℝ) 1) (side : (p ≤ v ∧ v ≤ a) ∨ (a ≤ v ∧ v ≤ p))
    (hs : coord r a b v = s) (hu : b/a ∈ Icc l u)
    (hl : 0 ≤ 1+s*l/h) (hr : 0 ≤ 1+s*u/h)
    (left : scaled h (s*l) ≤ t*(1-l+l/scaled h (-s)))
    (right : scaled h (s*u) ≤ t*(1-u+u/scaled h (-s))) :
    P.clock.τ p ≤ t := by
  have ha := P.ha
  have hb := P.hb
  have hr' := P.rank_pos
  have h0 := div_pos hb ha
  have h1 : b/a < 1 := (div_lt_one ha).mpr (by linarith [(le_div_iff₀ hb).mp P.lo])
  have h2 : s < r := by
    have he := (P.coord_eq v).1
    rw [Q,hs] at he
    exact (div_lt_one hr').mp (by linarith [div_pos (sub_pos.mpr hv.2) hb])
  have h3 : -(r:ℝ) < s*(b/a) := by
    rw [← hs,coord]
    field_simp
    linarith [hv.1]
  have hh' : (r:ℝ) ≤ h := by exact_mod_cast hh
  have h4 : 0 < scaled h (-s) := pow_pos (Bounded.base_pos (hr'.trans_le hh') (by linarith)) _
  change tau r a b d p ≤ t
  rw [tau,ite_eq_right (not_lt.mpr hd)]
  apply (P.near_le hp hv side).trans
  rw [P.curve_eq hv.2,hs]
  exact (curve_rank (by have := P.rank; omega) hh h0 h1 h2 h3).trans
    (curve_chord hu h0 h1 h4 hl hr left right)

end AllColours.Bounded.Data
