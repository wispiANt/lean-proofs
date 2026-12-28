module

public import FlatBlock
public import LeastPrice

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

variable {r : ℕ} {a b d w v p : ℝ} {P : Data r a b d w}

lemma Block.height_lower {B : Block} (e : B.Fits P) (ok : B.valid) (v : ℝ) :
    B.height.lo.val ≤ P.clock.h v := by
  rcases le_total v a with h|h
  · exact (Block.height_mem e ok h).1
  exact (Block.height_mem e ok (le_refl a)).1.trans (P.hm h)

namespace LowMany

/-- The first term uses the reduced left coefficient or the complement of
the lower displacement on the right. The last term includes the slope. -/
def check (h : ℕ) (H δ E L : Fr) (c : Costs) (base mult : Fr) :=
  let z := c.hi.div H
  let f := (nat 1).hi ((nat 1).div ((nat 3).mul ((nat 1).sub z)))
  let ac := (nat h).mul (c.cp.sub c.cm)
  let body := ((base.mul c.hi).add ((ac.mul (c.hi.pow 2)).div (nat 2))).add mult
  c.hi.le δ && !( (nat 1).le z) && (c.late.mul z).le L &&
    (((((nat 2).mul c.B).mul f).div H).mul body).le E

def payload (c : Right) := (c.multV 1).mul ((nat 1).add c.price)
def extra (c : Right) (cap : Fr) := c.dh.mul (cap.div (c.Hlo.mul (c.qlo.pow 2)))

/-- Scan from the right, retaining just one upper bound on H Q² η (1+R). -/
def scan (h : ℕ) (H δ E L : Fr) : List Right → Bool × Fr
  | [] => (true,nat 0)
  | c::cs =>
    let y := scan h H δ E L cs
    let z := (payload c).hi y.2
    (y.1 && check h H δ E L c.cost ((nat 1).sub c.cost.lo) (extra c z), z)

def total (h : ℕ) (δ E L : Fr) :=
  let q := E.add L
  !( (nat 1).le δ) && q.le (nat 1) &&
    ((((nat (h-2)).mul δ).div ((nat 1).sub δ)).mul (q.pow 2)).le (((nat 1).sub q).pow 2)

variable {h : ℕ} {H δ E L base mult : Fr} {C : Costs} {c : Right} {cs : List Right}
local notation "R" => least P.clock

lemma total_ok (hu : r-1 ≤ h) (ok : total h δ E L) :
    δ.val < 1 ∧ (1+Real.sqrt ((↑(r-1-2:ℕ):ℝ)*δ.val/(1-δ.val)))*(E.val+L.val) ≤ 1 := by
  simp only [total,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    vle,not_le,vnat,Nat.cast_one,vadd,vpow,vmul,vdiv,Fr.vsub] at ok
  obtain ⟨⟨hd,hq⟩,hi⟩ := ok
  rw [max_eq_right (sub_nonneg.mpr hd.le),max_eq_right (sub_nonneg.mpr hq)] at hi
  have hm := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hu 2)) δ.nn) (sub_nonneg.mpr hd.le))
    (sq_nonneg (E.val+L.val))
  refine ⟨hd,?_⟩
  rw [add_mul,one_mul,add_comm,← le_sub_iff_add_le]
  have := E.nn
  have := L.nn
  have := δ.nn
  apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hq)).mp
  rw [mul_pow,Real.sq_sqrt (by have := sub_pos.mpr hd; positivity)]
  exact hm.trans hi

lemma check_ok (e : C.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hle : v ≤ p) (hu : r-1 ≤ h) (hh : 0 < H.val) (height : H.val ≤ P.clock.h v)
    (hd : δ.val < 1) (hb : P.A v*(1-eta P.clock v) ≤ base.val)
    (hx : slope a w v * P.terminal R p v ≤ mult.val)
    (ok : check h H δ E L C base mult) :
    eta P.clock v ≤ δ.val ∧ P.low R v ≤ L.val ∧ P.high R p v ≤ E.val := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    vle,not_le,vnat,Nat.cast_one] at ok
  obtain ⟨⟨⟨hz,ht⟩,hl⟩,he⟩ := ok
  have z := e.hi.trans hz
  have hn := P.en hv
  have hq := P.clock.hpos (Ioo_subset_Icc_self hv)
  have hy : eta P.clock v/P.clock.h v ≤ (C.hi.div H).val := by
    rw [vdiv]
    exact div_le_div₀ C.hi.nn e.hi hh height
  refine ⟨z,?_,?_⟩
  · rw [Data.low,sq,← mul_assoc]
    rw [vmul] at hl
    exact (mul_le_mul e.late hy (div_nonneg hn hq.le) C.late.nn).trans hl
  let f := (nat 1).hi ((nat 1).div ((nat 3).mul ((nat 1).sub (C.hi.div H))))
  have hf : P.F v ≤ f.val := by
    have ht' := sub_pos.mpr ht
    simp only [Data.F,f,vhi,vnat,Nat.cast_one,Nat.cast_ofNat,vdiv,vmul,Fr.vsub] at *
    rw [max_eq_right ht'.le]
    exact max_le_max le_rfl (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hy _) (by norm_num)))
  have ha : 2*P.pref v*P.F v/P.clock.h v ≤ ((((nat 2).mul C.B).mul f).div H).val := by
    rw [vdiv,vmul,vmul,vnat,Nat.cast_ofNat]
    have := C.B.nn
    have := f.nn
    exact div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left e.pref (by norm_num))
      hf (zero_le_one.trans (le_max_left _ _)) (by positivity)) hh height
  have hc : max 0 (P.signed v) ≤ ((nat h).mul (C.cp.sub C.cm)).val := by
    apply max_le (Fr.nn _)
    have hr : 0 < (↑(r-1:ℕ):ℝ) :=
      by exact_mod_cast (show 0 < r-1 by have := P.rank; omega)
    rw [vmul,vnat]
    refine ((div_le_iff₀' hr).mp e.sign).trans ?_
    exact (mul_le_mul_of_nonneg_left (show C.cp.val-C.cm.val ≤ (C.cp.sub C.cm).val from
      by rw [Fr.vsub]; exact le_max_right _ _) hr.le).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Fr.nn _))
  have ht' := (P.terminal_bound R (le_refl 2) hv hp hle (least_nn _ hp) (z.trans_lt hd) 0).1
  have hm := P.an hv
  have hs := (P.sn v).1
  have hi := sub_nonneg.mpr (z.trans hd.le)
  apply le_trans _ he
  rw [Data.high,vmul]
  apply mul_le_mul ha _ (by positivity) (Fr.nn _)
  rw [vadd,vadd,vmul,vdiv,vmul,vpow,vnat,Nat.cast_ofNat]
  exact add_le_add (add_le_add (by rw [mul_right_comm]; exact mul_le_mul hb e.hi hn base.nn)
    (div_le_div_of_nonneg_right (mul_le_mul hc (pow_le_pow_left₀ hn e.hi _)
      (sq_nonneg _) (Fr.nn _)) (by norm_num))) hx

lemma payload_bound {z : Right} (e : z.Covers P R p) (hp : p ∈ Ioo (0:ℝ) 1) :
    P.V 1 p * (1+R p) ≤ (payload z).val := by
  rw [payload,vmul,vadd,vnat,Nat.cast_one]
  exact mul_le_mul (Right.v_box e 1).2 (add_le_add le_rfl e.price)
    (add_nonneg zero_le_one (least_nn _ hp)) (Fr.nn _)

lemma payload_hi (hz : c ∈ cs) (h : ℕ) (H δ E L : Fr) :
    (payload c).val ≤ (scan h H δ E L cs).2.val := by
  induction cs with
  | nil => simp at hz
  | cons z zs ih =>
    rw [scan]
    simp only [vhi]
    rcases List.mem_cons.mp hz with h|h
    · exact le_max_of_le_left (le_of_eq (by rw [h]))
    exact le_max_of_le_right (ih h)

lemma extra_bound {cap : Fr} (e : c.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (ha : a < v) (hvp : v ≤ p)
    (hb : P.V 1 p * (1+R p) ≤ cap.val) :
    slope a w v * P.terminal R p v ≤ (extra c cap).val := by
  have hH := e.Hpos.trans_le e.H.1
  have hq := e.qpos.trans_le e.q.1
  have hd := mul_pos e.Hpos (pow_pos e.qpos 2)
  have he : P.terminal R p v =
      P.V 1 p * (1+R p) / (Large.tilt0 r a b v * ((1-v)/b)^2) := by
    have := sub_pos.mpr hv.2
    have := P.hb
    rw [Data.terminal,ite_eq_right ha.not_ge,Data.V,pow_one]
    norm_num
    field_simp
  rw [extra,vmul,vdiv,vmul,vpow]
  have ht := zero_lt_one.trans_le (P.toSplit.tilt_ge r hp (ha.le.trans hvp))
  have := P.en hp
  have := least_nn P.clock hp
  have hn : 0 ≤ P.terminal R p v := by
    rw [he,Data.V,pow_one]
    norm_num
    positivity
  apply mul_le_mul e.slope _ hn c.dh.nn
  rw [he]
  exact div_le_div₀ cap.nn hb hd (mul_le_mul e.H.1 (pow_le_pow_left₀ e.qpos.le e.q.1 _)
    (by positivity) hH.le)

lemma scan_ok (hu : r-1 ≤ h) (hh : 0 < H.val) (height : H.val ≤ P.clock.h v)
    (hd : δ.val < 1) (ok : (scan h H δ E L cs).1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (ha : a < v) (hle : v ≤ p) (pair : Right.Pair P R v p cs) :
    eta P.clock v ≤ δ.val ∧ P.low R v ≤ L.val ∧ P.high R p v ≤ E.val := by
  obtain ⟨xs,c,ys,rfl,hc,z,hz,hz'⟩ := pair
  induction xs with
  | nil =>
    have h1 := (payload_bound hz' hp).trans (payload_hi hz h H δ E L)
    rw [scan] at h1
    rw [List.nil_append,scan] at ok
    apply check_ok hc.cost hv hp hle hu hh height hd _ (extra_bound hc hv hp ha hle h1)
      (Bool.and_eq_true_iff.mp ok).2
    rw [Fr.vsub,vnat,Nat.cast_one]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (hc.cost.hi.trans hc.cost.one))
      (P.a_le hv)).trans ((sub_le_sub_left hc.cost.lo _).trans (le_max_right _ _))
  | cons x xs ih =>
    rw [List.cons_append,scan] at ok
    exact ih (Bool.and_eq_true_iff.mp ok).1

end LowMany
namespace Bands
open LowMany

def lowMany (B : Bands) (H δ E L : Fr) :=
  !(H.le (nat 0)) && total B.h δ E L &&
    B.left.all (fun c => check B.h H δ E L c c.rem (nat 0)) &&
    (scan B.h H δ E L B.right).1

variable {B : Bands} {H δ E L : Fr}
local notation "R" => least P.clock

lemma low_point (e : B.Covers P R) (height : ∀ v, H.val ≤ P.clock.h v)
    (ok : B.lowMany H δ E L)
    (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (hw : v < a+w)
    (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p) :
    eta P.clock v ≤ δ.val ∧ P.low R v ≤ L.val ∧ P.high R p v ≤ E.val := by
  simp only [lowMany,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    vle,not_le,vnat,Nat.cast_zero] at ok
  obtain ⟨⟨⟨hh,ht⟩,hl⟩,hr⟩ := ok
  have hd := (total_ok e.range.2 ht).1
  rcases le_or_gt v a with ha|ha
  · obtain ⟨c,hc,ec⟩ := e.left v hv hz ha
    have h := ec.rem
    rw [(P.left ha).2,sub_zero] at h
    exact check_ok ec hv hp hle e.range.2 hh (height v) hd h
      (by simp [(P.left ha).2]) (hl _ hc)
  rcases lt_or_ge p (a+w) with h|h
  · exact scan_ok e.range.2 hh (height v) hd hr hv hp ha hle (e.right _ ha _ hle h)
  have H0 := scan_ok e.range.2 hh (height v) hd hr hv hv ha le_rfl (e.right _ ha _ le_rfl hw)
  refine ⟨H0.1,H0.2.1,le_trans ?_ H0.2.2⟩
  have ht := (P.terminal_bound R (le_refl 2) hv hv le_rfl (least_nn _ hv)
    (H0.1.trans_lt hd) 0).1
  have hzero : P.terminal R p v = 0 := by simp [Data.terminal,P.eta_zero h]
  have := P.pn hv
  have := P.clock.hpos (Ioo_subset_Icc_self hv)
  have : 0 ≤ P.F v := zero_le_one.trans (le_max_left _ _)
  simp only [Data.high,hzero,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (P.sn v).1 ht)) (by positivity)

theorem low_many (e : B.Covers P R) (height : ∀ v, H.val ≤ P.clock.h v)
    (ok : B.lowMany H δ E L) : P.Many R δ.val E.val L.val := by
  have t := ok
  simp only [lowMany,Bool.and_eq_true] at t
  obtain ⟨hd,ht⟩ := total_ok e.range.2 t.1.1.2
  refine ⟨⟨δ.nn,hd⟩,E.nn,L.nn,?_,?_,?_,ht⟩
  · intro v hv hz hw
    exact (low_point e height ok hv hz hw hv le_rfl).1
  · intro p hp v hv hz hw
    exact (low_point e height ok ⟨hv.1,hv.2.trans hp.2⟩ hz hw hp hv.2.le).2.2
  · intro v hv hz hw
    exact (low_point e height ok hv hz hw hv le_rfl).2.1

end Bands
end AllColours.Bounded
