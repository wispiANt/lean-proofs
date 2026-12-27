module

public import BlockSingle
public import UnitMono
public import TransferLanes

@[expose] public section

/-! Rank-block transfer checks. The row at the right endpoint of a scan
supplies the uniform price, degree of transfer and integration grid. -/
open Set
namespace TwoColours.Cells
open Reduced

structure TransferCell where
  band : Band
  dlo : Fr
  dhi : Fr
  hmin : Fr
  hmax : Fr
  mass : ℕ → Scan.Mass
  grid : ℕ → List (Fr × Fr)

namespace TransferCell

variable {r L H j prec scale : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ}
    {u : Prices} {p v : ℝ} {c : TransferCell}

def Z (c : TransferCell) (H j : ℕ) := c.band.fee.mul (c.band.box.w H j)
def K (c : TransferCell) (H j : ℕ) := (c.band.box.w H j).add (c.Z H j)
def odds (c : TransferCell) := ((Fr.nat 1).sub c.hmin).div c.hmin

/-- Upper bound for the diagonal cost after the transfer, over 2^200. -/
def off (c : TransferCell) (L H j : ℕ) : ℕ :=
  (fun k p d => Nat.add
    (Nat.mul (Walk.up (Walk.fix c.band.box.bhi) d.num d.den) p.b)
    (Nat.mul k.z (Nat.sub Walk.S (Nat.add p.s p.a))))
  (Walk.con c.band.box L H) (Walk.state (Walk.con c.band.box L H) H j)
  (((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo)

noncomputable def row (c : TransferCell) (L H j : ℕ) : TransferRow :=
  ⟨c.off L H j/(Walk.S*Walk.S),(Walk.state (Walk.con c.band.box L H) H j).c/Walk.S,
    c.dlo.val,c.dhi.val⟩

structure Covers (c : TransferCell) (C : Clock r) (R dh m : ℝ → ℝ)
    (u : Prices) (p : ℝ) : Prop where
  band : c.band.Covers C R dh m u p
  density : mu C m p ∈ Icc c.dlo.val c.dhi.val
  height : C.h p ∈ Icc c.hmin.val c.hmax.val
  proposal : ∀ j ∈ Icc (1:ℕ) 2, u j p = (c.band.shift j).val

def massOK (c : TransferCell) (L H j scale : ℕ) (A width : Fr) : Bool :=
  Nat.ble 1 c.band.box.qlo.num && (Walk.good c.band.box L &&
  (fun g o v => Nat.ble o g &&
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul (Walk.state (Walk.con c.band.box L H) H j).c c.dhi.num)
        width.num) scale)
      (Nat.mul v.gain (Nat.mul Walk.S (Nat.mul c.dhi.den width.den))) &&
    Nat.ble (Nat.mul v.loss (Nat.mul (Nat.mul Walk.S Walk.S) (Nat.mul c.dlo.den width.den)))
      (Nat.mul (Nat.mul (Nat.mul (Nat.sub g o) c.dlo.num) width.num) scale)))
    (Walk.goal A) (c.off L H j) (c.mass j))

lemma mass_ok {A width : Fr} (hs : 0 < scale) (hLH : L ≤ H) (hj : j < L)
    (ok : c.massOK L H j scale A width = true) :
    (c.row L H j).D ≤ A.val ∧
      (c.mass j).Covers scale (c.row L H j) A.val width.val ∧
      (∀ {r : ℕ} {C : Clock r} {R dh m : ℝ → ℝ} {v : ℝ}, 1 ≤ L → L ≤ r-1 → r-1 ≤ H → j < r-1 →
        c.band.box.Covers C R dh m v → mu C m v ∈ Icc c.dlo.val c.dhi.val →
        TransferRow.covers (c.row L H j) C dh m j v) := by
  simp only [massOK,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨hq,hg,ha,hb,hc⟩ := ok
  have hq' : 0 < c.band.box.qlo.val :=
    div_pos (by exact_mod_cast hq) c.band.box.qlo.den_pos
  have inv := Walk.state_ok hg hq' hLH j hj
  have hS := Walk.S_pos
  have hSS := mul_pos hS hS
  have ho : Walk.S*Walk.S*c.band.box.massR L H j
      (((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo).val ≤ (c.off L H j:ℝ) := by
    have h := Walk.low_ok c.band.box H (by omega : 0 < L) inv.b
      (s := (Walk.state (Walk.con c.band.box L H) H j).s+(Walk.state (Walk.con c.band.box L H) H j).a)
      (by rw [Nat.cast_add,Finset.sum_range_succ,mul_add]; exact add_le_add inv.s inv.a)
      (d := ((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo)
      (y := Walk.up (Walk.fix c.band.box.bhi) (((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo).num
        (((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo).den) (by
        rw [← mul_assoc]
        exact Walk.up_ok (Fr.pos _) (Walk.fix_ok _))
    refine h.trans (le_of_eq ?_)
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add]
    rfl
  have hgo := Walk.goal_ok A
  have ha' : (c.off L H j:ℝ) ≤ Walk.goal A := by exact_mod_cast ha
  have hs' : (0:ℝ) < scale := by exact_mod_cast hs
  have hd1 := c.dhi.den_pos
  have hd2 := c.dlo.den_pos
  have hw := width.den_pos
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [row,div_le_iff₀ hSS]
    linarith
  · have h : (((Walk.state (Walk.con c.band.box L H) H j).c*c.dhi.num*width.num*scale:ℕ):ℝ) ≤
        ((c.mass j).gain*(Walk.S*(c.dhi.den*width.den)):ℕ) := by exact_mod_cast hb
    push_cast at h
    simp only [row,Fr.val]
    rw [div_mul_div_comm,div_mul_div_comm,div_le_div_iff₀ (by positivity) hs']
    linarith
  · have h : (((c.mass j).loss*(Walk.S*Walk.S*(c.dlo.den*width.den)):ℕ):ℝ) ≤
        ((Walk.goal A-c.off L H j)*c.dlo.num*width.num*scale:ℕ) := by exact_mod_cast hc
    push_cast [Nat.cast_sub ha] at h
    have h1 : ((c.mass j).loss:ℝ)/scale ≤
        ((Walk.goal A-c.off L H j)/(Walk.S*Walk.S))*c.dlo.val*width.val := by
      simp only [Fr.val]
      rw [div_mul_div_comm,div_mul_div_comm,div_le_div_iff₀ hs' (by positivity)]
      linarith
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ c.dlo.nn) width.nn
    rw [row,div_le_iff₀ hSS,sub_mul,div_mul_cancel₀ _ hSS.ne']
    linarith
  · intro r C R dh m v h1 h2 h3 h4 e hd
    refine ⟨?_,?_,hd⟩
    · refine (Box.offR_ok e h1 h2 h3 h4 (d := (((Fr.nat 1).sub c.band.box.lo).sub c.band.box.slo).val)
        ?_ (Fr.nn _)).trans ?_
      · rw [Fr.vsub,Fr.vsub,Fr.vnat,Nat.cast_one]
        exact le_max_of_le_right (sub_le_sub_right (le_max_right _ _) _)
      · rw [row,le_div_iff₀ hSS]
        linarith
    · refine (Box.tR_ok e h1 h2 h3 h4).trans ?_
      rw [row,le_div_iff₀ hS]
      linarith [inv.c]

variable {tab : ℕ → TransferCell} {x : ℕ → Fr} {A : Fr} {n : ℕ}

/-- The parts of the test which concern the endpoint only. -/
def endOK (c : TransferCell) (L j prec : ℕ) : Bool :=
  !(c.hmin.le (Fr.nat 0)) && (c.hmax.le (Fr.nat 1) &&
    Quad.check (L-j) (j-1) prec c.odds (c.band.shift j) (Fr.nat 0) (c.grid j))

def unit (c : TransferCell) (H j prec : ℕ) := Quad.unitLo H H j prec c.hmin c.hmax

theorem sound (hL : 3 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H) (hj : j ∈ Icc (1:ℕ) 2) (hjL : j < L)
    (prop : Proposals u) (s : SmoothClock C dh dy m) (strict : StrictMonoOn C.h (Icc 0 1))
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ A.val)
    (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    (inc : Monotone fun i => (x i).val) (hx : p ∈ Icc (x n).val (x (n+1)).val)
    (endpt : (tab n).Covers C R dh m u p)
    (tiny : ∀ v ∈ Ioo 0 (x 0).val, singleM C m j v +
      R p * singleW C j p * singleT C dh m j v ≤ A.val)
    (cover : ∀ i ≤ n, ∀ v ∈ Ioo (x i).val (x (i+1)).val, v < p →
      (tab i).Covers C R dh m u v)
    (hs : 0 < scale) (hLH : L ≤ H)
    (mass : ∀ i ≤ n, (tab i).massOK L H j scale A ((x (i+1)).sub (x i)) = true)
    (ends : (tab n).endOK L j prec = true) {K' : Fr} (hK : ((tab n).K H j).val ≤ K'.val)
    (scan : Scan.accept scale K' ((tab n).Z H j) ((tab n).unit H j prec)
      (fun i => (tab i).mass j) n ((tab n).grid j) = true) :
    EarlyTest C R (cuts C u) dh m j p A.val := by
  simp only [endOK,Bool.and_eq_true] at ends
  obtain ⟨ha,hb,grid⟩ := ends
  have hlo : 0 < (tab n).hmin.val := by
    rw [← not_le]
    intro he
    have h : (tab n).hmin.le (Fr.nat 0) = true := by simpa using he
    simp [h] at ha
  have hhi : (tab n).hmax.val ≤ 1 := by simpa using hb
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have ht : C.h p < 1 := strict (Ioo_subset_Icc_self hp) (by simp) hp.2 |>.trans_eq C.h1
  have hw := Box.w_ok endpt.band.cell hu j
  have hw0 : 0 ≤ singleW C j p := by
    have := eta_nn C hp
    have := sub_pos.mpr hp.2
    unfold singleW
    positivity
  have hmass (i : ℕ) (hi : i ≤ n) := mass_ok hs hLH hjL (mass i hi)
  refine Scan.early prop s strict hj.1 hp hm anti nn (fun i => (x i).val)
    (fun i => (tab i).row L H j) (x 0).nn inc hx ?_ ?_ tiny ?_ ?_
    (by omega) (by omega) hs ?_ (endpt.proposal j hj)
    (Quad.sharp prec hj (by omega) hu hh ht endpt.height hhi) grid scan
  · rw [Z,Fr.vmul]
    exact mul_le_mul endpt.band.price hw hw0 (Fr.nn _)
  · refine le_trans ?_ hK
    rw [K,Fr.vadd]
    exact add_le_add_left hw _
  · intro i hi
    refine ⟨(hmass i hi).1,?_⟩
    intro v hv hvp
    have e := cover i hi v hv hvp
    exact (hmass i hi).2.2 (by omega) hl hu (by omega) e.band.cell e.density
  · intro i hi
    have h := (hmass i hi).2.1
    rw [Fr.vsub,max_eq_right (sub_nonneg.mpr (inc (Nat.le_succ i)))] at h
    exact h
  · rw [odds,Fr.vdiv,Fr.vsub,Fr.vnat,Nat.cast_one]
    exact div_le_div₀ (le_max_left _ _)
      (le_max_of_le_right (sub_le_sub_left endpt.height.1 _)) hlo endpt.height.1

end TransferCell
end TwoColours.Cells
