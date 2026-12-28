module

public import SignedBox

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

structure Right where
  cost : Costs
  dh : Fr
  Hlo : Fr
  Hhi : Fr
  qlo : Fr
  qhi : Fr
  price : Fr

namespace Right
variable {r i l h : ℕ} {a b d w v p : ℝ} {P : Data r a b d w} {R : ℝ → ℝ} {C : Right}
structure Covers (C : Right) (P : Data r a b d w) (R : ℝ → ℝ) (v : ℝ) : Prop where
  cost : C.cost.Covers P R v
  slope : slope a w v ≤ C.dh.val
  Hpos : 0 < C.Hlo.val
  H : Large.tilt0 r a b v ∈ Icc C.Hlo.val C.Hhi.val
  qpos : 0 < C.qlo.val
  q : (1-v)/b ∈ Icc C.qlo.val C.qhi.val
  price : R v ≤ C.price.val

def x (C : Right) (l h i prec : ℕ) :=
  let pow := ((nat 1).sub C.cost.lo).upperPow (l-1-i) prec
  ((((C.cost.B.mul C.dh).mul (chooseFr (h-1) i)).mul pow)).div (C.Hlo.mul (C.qlo.pow (i+1)))

def multV (C : Right) (i : ℕ) :=
  (C.Hhi.mul (C.qhi.pow (i+1))).mul (C.cost.hi.pow i)

def terminal (C : Right) (i : ℕ) :=
  if i ≤ 1 then C.multV i else (C.multV i).mul ((nat 1).add C.price)

lemma x_box (e : C.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hl : l ≤ r-1) (hu : r-1 ≤ h) (i prec : ℕ) :
    P.X i v ∈ Icc 0 (C.x l h i prec).val := by
  have hy := e.cost.lo.trans (e.cost.hi.trans e.cost.one)
  have he := P.en hv
  have hz := sub_nonneg.mpr (e.cost.hi.trans e.cost.one)
  have hc : ((nat 1).sub C.cost.lo).val = 1-C.cost.lo.val := by
    simp [max_eq_right (sub_nonneg.mpr hy)]
  have hb := upperPow_ok (show ((nat 1).sub C.cost.lo).val ≤ 1 by
    rw [hc]; exact sub_le_self _ C.cost.lo.nn) (l-1-i) prec
  rw [hc] at hb
  have hm := (pow_le_pow_of_le_one hz (sub_le_self _ he)
    (Nat.sub_le_sub_right (Nat.sub_le_sub_right hl 1) i)).trans
    ((pow_le_pow_left₀ hz (sub_le_sub_left e.cost.lo _) _).trans hb)
  have ht := e.Hpos.trans_le e.H.1
  have hq := e.qpos.trans_le e.q.1
  have hs := (P.sn v).1
  have hw := P.pn hv
  simp only [Data.X,x,vdiv,vmul,vpow,chooseFr_val]
  constructor
  · positivity
  have hp := e.Hpos
  have hq0 := e.qpos
  have hn : ((r-1-1).choose i:ℝ) ≤ (h-1).choose i := by
    exact_mod_cast Nat.choose_le_choose i (Nat.sub_le_sub_right hu 1)
  apply div_le_div₀ _ _ (mul_pos hp (pow_pos hq0 _))
    (mul_le_mul e.H.1 (pow_le_pow_left₀ hq0.le e.q.1 _) (by positivity) ht.le)
  · exact mul_nonneg (mul_nonneg (mul_nonneg C.cost.B.nn C.dh.nn) (by positivity)) (Fr.nn _)
  exact mul_le_mul (mul_le_mul (mul_le_mul e.cost.pref e.slope hs C.cost.B.nn) hn
    (by positivity) (mul_nonneg C.cost.B.nn C.dh.nn)) hm (by positivity)
    (mul_nonneg (mul_nonneg C.cost.B.nn C.dh.nn) (by positivity))

lemma v_box (e : C.Covers P R p) (i : ℕ) :
    P.V i p ∈ Icc 0 (C.multV i).val := by
  have ht := e.Hpos.trans_le e.H.1
  have hq := e.qpos.trans_le e.q.1
  have he := C.cost.lo.nn.trans e.cost.lo
  simp only [Data.V,multV,vmul,vpow]
  constructor
  · positivity
  exact mul_le_mul (mul_le_mul e.H.2 (pow_le_pow_left₀ hq.le e.q.2 _) (by positivity) C.Hhi.nn)
    (pow_le_pow_left₀ he e.cost.hi _) (by positivity) (mul_nonneg C.Hhi.nn (pow_nonneg C.qhi.nn _))

lemma terminal_box (e : C.Covers P R p) (ha : a ≤ v) (hv : v ≤ 1)
    (i : ℕ) : P.V i p * P.fee R i p v ≤ (C.terminal i).val := by
  unfold terminal
  split
  next h => rw [P.fee_one R h ha hv,mul_one]; exact (v_box e i).2
  rw [vmul,vadd,vnat,Nat.cast_one]
  have h : P.fee R i p v ≤ 1+C.price.val := by
    unfold Data.fee; split <;> exact add_le_add le_rfl (by first | exact e.price | exact C.price.nn)
  exact (mul_le_mul_of_nonneg_left h (v_box e i).1).trans
    (mul_le_mul_of_nonneg_right (v_box e i).2 (add_nonneg zero_le_one C.price.nn))

end Right
end AllColours.Bounded
