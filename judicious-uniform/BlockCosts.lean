module

public import BinomialBlock
public import TransferScan

@[expose] public section

/-! Bounds on the single-intersection coefficients for all ranks in a block.
The trial count n is r-1. The two endpoints L and H are inclusive. -/
open Set
namespace TwoColours.Cells
open Reduced

structure Box where
  qlo : Fr
  qhi : Fr
  lo : Fr
  hi : Fr
  slo : Fr
  shi : Fr
  blo : Fr
  bhi : Fr
  late : Fr

namespace Box

variable {r L H j : ℕ} {x : Box} {C : Clock r} {R dh dy m : ℝ → ℝ} {v : ℝ}

structure Covers (x : Box) (C : Clock r) (R dh m : ℝ → ℝ) (v : ℝ) : Prop where
  pos : 0 < x.qlo.val
  q : 1-v ∈ Icc x.qlo.val x.qhi.val
  y : eta C v ∈ Icc x.lo.val x.hi.val
  top : x.hi.val ≤ 1
  slope : dh v ∈ Icc x.slo.val x.shi.val
  scale : scaleB C m 1 v ∈ Icc x.blo.val x.bhi.val
  f : ratio C v / C.h v * (R v * eta C v) ≤ x.late.val

def common (x : Box) (L H j prec : ℕ) (d : Fr) :=
  let p := Fr.massHi (L-1) (H-1) j prec x.lo x.hi
  let c := (Fr.nat (L+1)).div (Fr.nat L)
  x.bhi.mul ((d.mul p).add (c.mul (Fr.tailHi H j prec x.hi)))

def diag (x : Box) (L H j prec : ℕ) :=
  x.common L H j prec ((Fr.nat 1).sub x.lo)

def off (x : Box) (L H j prec : ℕ) :=
  x.common L H j prec (((Fr.nat 1).sub x.lo).sub x.slo)

def w (x : Box) (H j : ℕ) :=
  (x.qhi.pow (j+1)).mul (((Fr.nat H).mul x.hi).pow j)

def t (x : Box) (L H j prec : ℕ) :=
  let a := ((Fr.nat 1).sub x.lo).upperPow (L-1-j) prec
  ((((x.bhi.mul x.shi).mul (Fr.chooseFr (H-1) j)).div
    ((Fr.nat L).pow j)).mul a).div (x.qlo.pow (j+1))

def tZero (x : Box) (H prec : ℕ) :=
  ((x.blo.mul x.slo).mul (((Fr.nat 1).sub x.hi).powFloor (H-1) prec)).div x.qhi

def lateCost (x : Box) (L H j prec : ℕ) :=
  x.late.mul (Fr.massHi (L-1) (H-1) j prec x.lo x.hi)

variable (e : x.Covers C R dh m v) (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (hj : j < r-1)
include e hu

lemma w_ok (j : ℕ) : singleW C j v ≤ (x.w H j).val := by
  have hq := e.pos.trans_le e.q.1
  have := x.qhi.nn
  have := x.hi.nn
  have hy := x.lo.nn.trans e.y.1
  simp only [w,Fr.vmul,Fr.vpow,Fr.vnat,singleW]
  gcongr <;> first | exact e.q.2 | exact e.y.2

include hl hj

lemma late_ok (prec : ℕ) :
    ratio C v / C.h v * (R v * eta C v) * Binomial.prob (r-1-1) j (eta C v) ≤
      (x.lateCost L H j prec).val := by
  rw [lateCost,Fr.vmul]
  have hy := e.y.2.trans e.top
  exact mul_le_mul e.f (Fr.massHi_ok (n := L-1) (N := H-1) j prec (by omega) (by omega) e.y.1 e.y.2 hy)
    (Binomial.nn _ _ ⟨x.lo.nn.trans e.y.1,hy⟩) x.late.nn

include hL

private lemma common_ok (prec : ℕ) {a : ℝ} {d : Fr} (ha : a ≤ d.val) :
    scaleB C m 1 v * (a * Binomial.prob (r-1-1) j (eta C v) +
      (r:ℝ)/(↑(r-1:ℕ):ℝ)*Binomial.tail (r-1) j (eta C v)) ≤
      (x.common L H j prec d).val := by
  have hy := e.y.2.trans e.top
  have hy0 := x.lo.nn.trans e.y.1
  have hn := x.blo.nn.trans e.scale.1
  have hq : (r:ℝ)/(↑(r-1:ℕ):ℝ) ≤ ((L+1:ℕ):ℝ)/L := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < r-1 by omega))
      (by exact_mod_cast (show 0 < L by omega)),Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
    have h : (L:ℝ) ≤ (r:ℝ)-1 := by exact_mod_cast (show (L:ℤ) ≤ r-1 by omega)
    nlinarith
  simp only [common,Fr.vmul,Fr.vadd,Fr.vdiv,Fr.vnat]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ha (Fr.massHi_ok (n := L-1) (N := H-1) j prec (by omega) (by omega) e.y.1 e.y.2 hy)
      (Binomial.nn _ _ ⟨hy0,hy⟩) d.nn)
    (mul_le_mul hq (Fr.tailHi_ok prec hj hu hy0 e.y.2 e.top)
      (Six.tail_nn hj ⟨hy0,hy⟩) (by positivity))) hn) ?_
  exact mul_le_mul_of_nonneg_right e.scale.2 (add_nonneg (mul_nonneg d.nn (Fr.nn _))
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Fr.nn _)))

lemma diag_ok (prec : ℕ) : singleM C m j v ≤ (x.diag L H j prec).val := by
  refine common_ok e hL hl hu hj prec ?_
  rw [Fr.vsub,Fr.vnat,Nat.cast_one]
  exact le_max_of_le_right (sub_le_sub_left e.y.1 _)

lemma off_ok (prec : ℕ) : singleD C dh m j v ≤ (x.off L H j prec).val := by
  have hq := e.pos.trans_le e.q.1
  have := x.qhi.nn
  have := x.hi.nn
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  apply le_trans _ (common_ok e hL hl hu hj prec (a := 1-eta C v-dh v)
    (d := ((Fr.nat 1).sub x.lo).sub x.slo) (by
      rw [Fr.vsub,Fr.vsub,Fr.vnat,Nat.cast_one]
      exact le_max_of_le_right (sub_le_sub
        (le_max_of_le_right (sub_le_sub_left e.y.1 _)) e.slope.1)))
  apply le_of_eq
  unfold singleD singleM singleW singleT Binomial.prob
  rw [show r-1-j-1 = r-1-1-j by omega,mul_pow (↑(r-1:ℕ):ℝ)]
  field_simp
  ring

lemma t_ok (prec : ℕ) : singleT C dh m j v ≤ (x.t L H j prec).val := by
  have hlo := x.lo.nn
  have hq := e.pos
  have hs := x.slo.nn.trans e.slope.1
  have hb := x.blo.nn.trans e.scale.1
  have := x.shi.nn
  have := x.bhi.nn
  have hh := sub_nonneg.mpr (e.y.2.trans e.top)
  have hy := hlo.trans e.y.1
  have hn : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he : ((Fr.nat 1).sub x.lo).val = 1-x.lo.val := by
    simp [max_eq_right (sub_nonneg.mpr (e.y.1.trans (e.y.2.trans e.top)))]
  have hc := Fr.upperPow_ok (show ((Fr.nat 1).sub x.lo).val ≤ 1 by rw [he]; linarith)
    (L-1-j) prec
  rw [he] at hc
  have hz := (pow_le_pow_of_le_one hh (sub_le_self _ hy)
    (show L-1-j ≤ r-1-j-1 by omega)).trans
    ((pow_le_pow_left₀ hh (sub_le_sub_left e.y.1 _) _).trans hc)
  have hch := Nat.choose_le_choose j (show r-1-1 ≤ H-1 by omega)
  simp only [singleT,t,Fr.vdiv,Fr.vmul,Fr.chooseFr_val,Fr.vpow,Fr.vnat]
  have := (((Fr.nat 1).sub x.lo).upperPow (L-1-j) prec).nn
  gcongr <;> first | exact e.q.1 | exact e.scale.2 | exact e.slope.2

omit hL hl hj in
lemma tZero_ok (prec : ℕ) : (x.tZero H prec).val ≤ singleT C dh m 0 v := by
  have hb := x.blo.nn
  have hs := x.slo.nn
  have hq := e.pos.trans_le e.q.1
  have hy := x.lo.nn.trans e.y.1
  have hh := sub_nonneg.mpr (e.y.2.trans e.top)
  have he : ((Fr.nat 1).sub x.hi).val = 1-x.hi.val := by
    simp [max_eq_right (sub_nonneg.mpr e.top)]
  have hc := Fr.powFloor_le ((Fr.nat 1).sub x.hi) (H-1) prec
  rw [he] at hc
  have hz := (hc.trans (pow_le_pow_left₀ (sub_nonneg.mpr e.top)
    (sub_le_sub_left e.y.2 _) _)).trans (pow_le_pow_of_le_one hh (sub_le_self _ hy)
      (show r-1-1 ≤ H-1 by omega))
  simp only [singleT,tZero,Fr.vdiv,Fr.vmul,Nat.choose_zero_right,Nat.cast_one,
    mul_one,pow_zero,div_one,Nat.sub_zero,zero_add,pow_one]
  have := Fr.nn (((Fr.nat 1).sub x.hi).powFloor (H-1) prec)
  have := hs.trans e.slope.1
  have := hb.trans e.scale.1
  gcongr <;> first | exact e.q.2 | exact e.scale.1 | exact e.slope.1

lemma transfer_ok (prec : ℕ) {d D : ℝ} (hd : mu C m v ∈ Icc d D) :
    TransferRow.covers ⟨(x.off L H j prec).val,(x.t L H j prec).val,d,D⟩ C dh m j v :=
  ⟨off_ok e hL hl hu hj prec,t_ok e hL hl hu hj prec,hd⟩

end Box
end TwoColours.Cells
