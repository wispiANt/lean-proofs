module

public import RampEnclose

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded.Block

def powTop (x : Fr) (l h : ℕ) := if x.le (nat 1) then x.pow l else x.pow h

lemma powTop_ok {l h n : ℕ} (x : Fr) (hl : l ≤ n) (hh : n ≤ h) :
    x.val^n ≤ (powTop x l h).val := by
  unfold powTop
  split <;> rename_i hu <;> simp only [vle,vnat,Nat.cast_one,not_le] at hu <;> rw [vpow]
  · exact pow_le_pow_of_le_one x.nn hu hl
  · exact pow_le_pow_right₀ hu.le hh

def lateBound (B : Block) (c : Costs) (q : Fr) :=
  let t := ((nat 1).sub (B.e.div ((nat 2).mul (nat B.h)))).div q
  c.late.mul (powTop t (B.l-1-1) (B.h-1-1))

lemma late_bound_for {R : ℝ → ℝ} {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {c : Costs} {q : Fr} (e : B.Fits P) (hv : v ∈ Ioo (0:ℝ) 1)
    (ec : c.Covers P R v)
    (hp : 0 < q.val) (hq : q.val ≤ (1-v)/b) :
    P.late R 1 0 v ≤ (B.lateBound c q).val := by
  have hb := P.hb
  have hr := P.rank_pos
  have h1 := sub_pos.mpr hv.2
  have hx : 0 ≤ (1-P.clock.h a)/(1-v) := by
    rw [show P.clock.h a = a+w/2 from (P.left le_rfl).1]
    exact div_nonneg (by linarith [P.endpt,P.wp]) h1.le
  rw [P.late_zero,lateBound,vmul]
  apply mul_le_mul ec.late _ (pow_nonneg hx _) c.late.nn
  refine le_trans (pow_le_pow_left₀ hx ?_ _) (powTop_ok _
    (Nat.sub_le_sub_right (Nat.sub_le_sub_right e.rank.1 1) 1)
    (Nat.sub_le_sub_right (Nat.sub_le_sub_right e.rank.2 1) 1))
  rw [show (1-P.clock.h a)/(1-v) = ((1-P.clock.h a)/b)/((1-v)/b) by field_simp,vdiv]
  apply div_le_div₀ (Fr.nn _) _ hp hq
  rw [vsub,vnat,Nat.cast_one,show P.clock.h a = a+w/2 from (P.left le_rfl).1,
    e.width,vdiv,vmul,vnat,vnat,Nat.cast_ofNat]
  apply le_trans _ (le_max_right _ _)
  rw [show (1-(a+b*B.e.val/r/2))/b = 1-B.e.val/(2*r) by
    field_simp; nlinarith [congrArg (fun x : ℝ => x*r) P.sum]]
  exact sub_le_sub_left (div_le_div_of_nonneg_left B.e.nn (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e.rank.2) (by norm_num))) _

lemma late_bound {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Block}
    {c : Costs} {q : Fr} (e : B.Fits P) (hv : v ∈ Ioo (0:ℝ) 1)
    (ec : c.Covers P (Large.price P.clock) v)
    (hp : 0 < q.val) (hq : q.val ≤ (1-v)/b) :
    P.late (Large.price P.clock) 1 0 v ≤ (B.lateBound c q).val :=
  late_bound_for e hv ec hp hq

end AllColours.Bounded.Block
