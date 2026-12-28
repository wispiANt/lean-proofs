module

public import SingleScan

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

namespace Data
variable {r : ℕ} {a b d w v p : ℝ} (P : Data r a b d w)

lemma h_floor (v : ℝ) : 4/7 ≤ P.clock.h v := by
  rcases le_total v a with g|g
  · change _ ≤ ramp a w v
    rw [(P.left g).1]
    linarith [P.toSplit.floor,P.wp]
  exact (P.toSplit.floor.trans g).trans (P.above v)

lemma unit_F (hv : v ∈ Ioo (0:ℝ) 1) (he : eta P.clock v ≤ 1/4) : P.F v = 1 := by
  have h := P.h_floor v
  have h1 : eta P.clock v/P.clock.h v ≤ 1/2 :=
    (div_le_iff₀ (P.clock.hpos (Ioo_subset_Icc_self hv))).mpr (by linarith)
  apply max_eq_left
  rw [div_le_iff₀ (by linarith : 0 < 3*(1-eta P.clock v/P.clock.h v))]
  linarith

lemma terminal_simple (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : v ≤ p) (hw : a+w ≤ 3/4) :
    P.terminal (Large.price P.clock) p v ≤ 2*eta P.clock v*(1+3*(↑(r-1:ℕ):ℝ)) := by
  have hn := P.en hv
  rw [terminal]
  split
  · positivity
  next ha =>
    have g := le_of_not_ge ha
    have ht := P.toSplit.tilt_ge r hv g
    have hr := P.toSplit.tilt_ge r hp (g.trans h)
    have h1 : Large.tilt0 r a b p / Large.tilt0 r a b v ≤ 2 :=
      (div_le_self (by linarith) ht).trans ((P.toSplit.tilt_le r hp).trans P.hi)
    have h2 := pow_le_one₀ (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hv.2)).le
      ((div_le_one (sub_pos.mpr hv.2)).mpr (sub_le_sub_left h _)) (n := 2)
    have h3 := P.ea (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) h
    have h4 : Large.price P.clock p ≤ 3*(↑(r-1:ℕ):ℝ) := by
      rw [Large.price,mul_comm]
      split
      next he =>
        have hl : p < a+w := lt_of_not_ge (fun g => he.ne (P.right g).1.symm)
        have hb : p/(1-p) ≤ 3 := (div_le_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith)
        apply (Large.entropy_bounds _ _ (P.clock.budget p hp)).2.1.trans
        exact mul_le_mul_of_nonneg_left (max_le (by norm_num) hb) (by positivity)
      positivity
    exact mul_le_mul (mul_le_mul ((mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)).trans_eq
      (mul_one _)) h3 (P.en hp) (by norm_num)) (add_le_add le_rfl h4)
      (add_nonneg zero_le_one (Large.price_nn _ hp)) (by positivity)

end Data

namespace Costs
def zHi (c : Costs) := c.hi.mul ((nat 7).div (nat 4))
def manyLo (c : Costs) := c.late.mul c.zHi
def manyHi (c : Costs) (h : ℕ) (s : Fr) :=
  let ac := (nat h).mul (c.cp.sub c.cm)
  let ext := ((nat 2).mul c.hi).mul ((nat 1).add ((nat 3).mul (nat h)))
  let body := (c.hi.add ((ac.mul (c.hi.pow 2)).div (nat 2))).add (s.mul ext)
  (((nat 7).div (nat 2)).mul c.B).mul body

variable {r h : ℕ} {a b d w v p : ℝ} {P : Data r a b d w} {C : Costs} {s : Fr}

lemma many_low (e : C.Covers P (Large.price P.clock) v) (hv : v ∈ Ioo (0:ℝ) 1) :
    P.low (Large.price P.clock) v ≤ C.manyLo.val := by
  have h := P.h_floor v
  have hp : 0 < P.clock.h v := by linarith
  have hz := div_nonneg (P.en hv) hp.le
  rw [Data.low,sq,← mul_assoc,manyLo,zHi,vmul,vmul,vdiv,vnat,vnat]
  apply mul_le_mul e.late _ hz C.late.nn
  norm_num
  rw [div_le_iff₀ hp]
  nlinarith [C.hi.nn,e.hi]

lemma many_high (e : C.Covers P (Large.price P.clock) v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p) (hw : a+w ≤ 3/4)
    (hs : slope a w v ≤ s.val) (hh : r-1 ≤ h) (he : eta P.clock v ≤ 1/4) :
    P.high (Large.price P.clock) p v ≤ (C.manyHi h s).val := by
  have hy := P.en hv
  have hh' : (↑(r-1:ℕ):ℝ) ≤ h := by exact_mod_cast hh
  have hr : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by have := P.rank; omega)
  have hc : max 0 (P.signed v) ≤ h*(C.cp.sub C.cm).val := by
    rw [vsub]
    apply max_le (by positivity)
    apply ((div_le_iff₀' hr).mp e.sign).trans
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le).trans
      (mul_le_mul_of_nonneg_right hh' (le_max_left _ _))
  have h1 : 2*P.pref v*P.F v/P.clock.h v ≤ 7/2*C.B.val := by
    rw [P.unit_F hv he,mul_one,div_le_iff₀ (P.clock.hpos (Ioo_subset_Icc_self hv))]
    nlinarith [P.h_floor v,C.B.nn,e.pref]
  have h2 : P.A v * eta P.clock v * (1-eta P.clock v) ≤ C.hi.val :=
    (mul_le_of_le_one_right (mul_nonneg (P.an hv) hy) (sub_le_self _ hy)).trans
      ((mul_le_of_le_one_left hy (P.a_le hv)).trans e.hi)
  have h3 := P.terminal_simple hv hp hle hw
  have ht := (P.terminal_bound (Large.price P.clock) (by decide : 2 ≤ 2) hv hp hle
    (Large.price_nn _ hp) (by linarith) 0).1
  have h4 := mul_le_mul (mul_le_mul_of_nonneg_left e.hi (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 3)))
    (by positivity) (mul_nonneg (by norm_num) C.hi.nn)
  simp only [Data.high,manyHi,vmul,vpow,vdiv,vnat,vadd,Nat.cast_ofNat,Nat.cast_one]
  have hz := C.hi.nn
  have hb := C.B.nn
  have hd := (C.cp.sub C.cm).nn
  refine mul_le_mul h1
    (add_le_add (add_le_add h2 (div_le_div_of_nonneg_right
      (mul_le_mul hc (pow_le_pow_left₀ hy e.hi 2) (sq_nonneg _) (by positivity)) (by norm_num)))
      (mul_le_mul hs (h3.trans h4) ht s.nn)) ?_ (by positivity)
  have := P.an hv
  have := (P.sn v).1
  have : 0 ≤ 1-eta P.clock v := by linarith
  positivity

end Costs
end AllColours.Bounded
