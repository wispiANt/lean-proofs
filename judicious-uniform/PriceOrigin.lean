module

public import Grid

@[expose] public section

/-! A uniform rational test for the origin of a zero-slack price tree.
The two secant curvatures use divided differences of geometric sums. -/
namespace TwoColours.Reduced.Fr

def center (m : ℕ) := ((nat m).sub (nat 1)).div (nat 2)
def minusSlope (m : ℕ) (d : Fr) := (((nat 1).sub d).geom m).div (nat m)
def minusCurve (m : ℕ) (d : Fr) := ((nat 1).sub (minusSlope m d)).div d
def plusCurve (m : ℕ) (d : Fr) :=
  (((((nat 1).add d).geom m).div (nat m)).sub (nat 1)).div d

variable {m : ℕ} {d l r K z : Fr}

lemma vcenter (hm : 0 < m) : (center m).val = curve m 0 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  simp only [center,vdiv,vsub,vnat,Nat.cast_one,Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr h),curve_zero hm]

lemma vminusSlope (hd : d.val ≤ 1) : (minusSlope m d).val = slope m (-d.val) := by
  simp only [minusSlope,vdiv,vgeom,vnat,vsub,Nat.cast_one,slope,sub_eq_add_neg,
    max_eq_right (show 0 ≤ 1 + -d.val by linarith)]

lemma vminusCurve (hm : 0 < m) (hd : 0 < d.val) (hle : d.val ≤ 1) :
    (minusCurve m d).val = curve m (-d.val) := by
  rw [minusCurve,vdiv,vsub,vnat,Nat.cast_one,vminusSlope hle,
    slope_eq hm (by linarith),show 1-(1+-d.val*curve m (-d.val)) = d.val*curve m (-d.val) by ring,
    max_eq_right (mul_nonneg hd.le (curve_nn _ _)),mul_div_cancel_left₀ _ hd.ne']

lemma vplusCurve (hm : 0 < m) (hd : 0 < d.val) :
    (plusCurve m d).val = curve m d.val := by
  simp only [plusCurve,vdiv,vsub,vgeom,vadd,vnat,Nat.cast_one]
  change max 0 (slope m d.val-1)/d.val = _
  rw [slope_eq hm (by positivity),add_sub_cancel_left,
    max_eq_right (mul_nonneg hd.le (curve_nn _ _)),mul_div_cancel_left₀ _ hd.ne']

/-- d bounds both displacements and z is a lower square-root witness. -/
def originTest (m : ℕ) (l r K d z : Fr) : Bool :=
  let o := nat 1
  let h := ratio m o d d
  let j := ratio (m+1) r d d
  let u := o.sub (r.mul d)
  let v := j.mul h
  let w := (u.add v).add ((nat 2).mul z)
  let a := o.add (minusCurve m d)
  let b := h.mul ((o.add d).inv.add (center m))
  let D := ((plusCurve m d).add (r.mul (center (m+1)))).sub l
  let S := ((center m).add (r.mul (plusCurve (m+1) (r.mul d)))).sub (l.mul (minusSlope m d))
  !(d.le (nat 0)) && d.le o && (r.mul d).le o &&
    (z.pow 2).le (u.mul v) && (D.pow 2).le ((K.mul w).mul (j.mul b)) &&
    (S.pow 2).le ((K.mul w).mul a)

theorem origin_ok (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
    (ok : originTest m l r K d z = true) :
    Box.Valid ⟨0,d.val,0,d.val⟩ m l.val r.val 0 K.val := by
  simp only [originTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hp,hd⟩,hu⟩,hw⟩,ha⟩,hb⟩ := ok
  have hp' : 0 < d.val := by
    by_contra! h
    have h' : d.le (nat 0) = true := by simpa using h
    simp [h'] at hp
  have ht : 0 < (r.mul d).val := by rw [vmul]; positivity
  simp only [vle,vnat,Nat.cast_one,vmul] at hd hu
  simp only [vle,vpow,vmul,vsub,vadd,vinv,vratio,vnat,Nat.cast_one,Nat.cast_ofNat,
    vcenter hm,vcenter (Nat.succ_pos m),vminusSlope hd,vminusCurve hm hp' hd,
    vplusCurve hm hp',vplusCurve (Nat.succ_pos m) ht,max_eq_right (sub_nonneg.mpr hu)] at hw ha hb
  apply Partition.sound (P := .zero z.val) hm hl hr K.nn
  simp only [Partition.accept,one_div]
  exact ⟨True.intro,hp'.le,hu,hw,ha,hb⟩

end TwoColours.Reduced.Fr
