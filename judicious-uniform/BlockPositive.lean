module

public import TransferUnit
public import FiniteTail

@[expose] public section

/-! A single rank-block check for the ordinary positive indices and the
late term, including the stretch arising from a transfer. -/
open Set
namespace TwoColours.Cells
open Reduced

structure Band where
  box : Box
  fee : Fr
  suffix : ℕ → Fr
  shift : ℕ → Fr

namespace Band

variable {r L H j prec : ℕ} {b : Band} {C : Clock r} {R dh m : ℝ → ℝ}
    {p : ℝ} {u : Prices} {A D : ℕ → Fr}

structure Covers (b : Band) (C : Clock r) (R dh m : ℝ → ℝ) (u : Prices) (p : ℝ) : Prop where
  cell : b.box.Covers C R dh m p
  price : R p ≤ b.fee.val
  shift : ∀ j, u j p ≤ (b.shift j).val

def multiplier (H j prec : ℕ) (x : Fr) : Fr :=
  if x.le (Fr.nat 0) then Fr.nat 1 else
    let y := (Fr.nat 1).add (x.div (Fr.nat (H-j)))
    let z := y.inv.powFloor (H-j) prec
    if z.le (Fr.nat 0) then y.pow (H-j) else z.inv

lemma multiplier_ok (hu : r-1 ≤ H) (prop : Proposals u) (hp : p ∈ Ioo (0:ℝ) 1)
    (x : Fr) (hx : u j p ≤ x.val) (prec : ℕ) :
    stretch r u j p ^ (r-1-j) ≤ (multiplier H j prec x).val := by
  have h0 := prop.nn j p hp
  have hn := h0.trans hx
  have hh : (1+u j p/(↑(r-1-j:ℕ):ℝ))^(r-1-j) ≤ (1+x.val/(↑(H-j:ℕ):ℝ))^(H-j) := by
    by_cases he : 1 ≤ r-1-j
    · have h := rankPower_mono he (show r-1-j ≤ H-j by omega)
        ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans h0)
      exact h.trans (by gcongr)
    rw [show r-1-j = 0 by omega,pow_zero]
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  unfold multiplier
  split
  next hz =>
    rw [Fr.vle,Fr.vnat,Nat.cast_zero] at hz
    simp [stretch,le_antisymm (hx.trans hz) h0]
  refine hh.trans ?_
  let y := (Fr.nat 1).add (x.div (Fr.nat (H-j)))
  have he : y.val = 1+x.val/(↑(H-j:ℕ):ℝ) := by simp [y]
  rw [← he]
  dsimp only
  split
  · rw [Fr.vpow]
  next hz =>
    simp only [Fr.vle,Fr.vnat,Nat.cast_zero,not_le] at hz
    have h := Fr.powFloor_le y.inv (H-j) prec
    rw [Fr.vinv,inv_pow] at h
    rw [Fr.vinv]
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hz h

def late (b : Band) (L H j prec : ℕ) :=
  (b.box.lateCost L H j prec).mul (multiplier H (j+1) prec (b.shift (j+1)))

variable (e : b.Covers C R dh m u p) (hl : L ≤ r-1) (hu : r-1 ≤ H) (hj : j < r-1)
include e hl hu hj in
theorem late_ok (prop : Proposals u) (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ R p) (prec : ℕ) :
    singleLate C R (cuts C u) j p ≤ (b.late L H j prec).val := by
  rw [late,Fr.vmul]
  refine (transferred prop hp hr).trans (mul_le_mul (Box.late_ok e.cell hl hu hj prec)
    (multiplier_ok hu prop hp _ (e.shift _) prec) ?_ (Fr.nn _))
  exact pow_nonneg (zero_le_one.trans (stretch_ge prop hp)) _

def check (b : Band) (L H j prec : ℕ) (A D : Fr) :=
  (b.late L H j prec).le D &&
  ((b.box.diag L H j prec).add ((b.suffix j).mul (b.box.t L H j prec))).le A &&
  (b.fee.mul (b.box.w H j)).le (b.suffix j)

variable {n : ℕ} {tab : Fin (n+1) → Band} {i : ℝ → Fin (n+1)} {dy : ℝ → ℝ}
    {E : ℝ}

def test (tab : Fin (n+1) → Band) (L H j prec : ℕ) (A D : Fr) :=
  (List.finRange (n+1)).all (fun k => (tab k).check L H j prec A D) &&
  (List.finRange n).all (fun k => ((tab k.succ).suffix j).le ((tab k.castSucc).suffix j))

theorem ordinary (hL : 1 ≤ L) (hlo : L ≤ r-1) (hhi : r-1 ≤ H)
    (hj : j < r-1) (hj0 : 0 < j) (prop : Proposals u) (s : SmoothClock C dh dy m)
    (nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (inc : MonotoneOn i (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (tab (i v)).Covers C R dh m u v)
    {a d : Fr} (ok : test tab L H j prec a d = true) :
    (∀ p ∈ Ioo (0:ℝ) 1, EarlyTest C R (cuts C u) dh m j p a.val) ∧
    (∀ p ∈ Ioo (0:ℝ) 1, singleLate C R (cuts C u) j p ≤ d.val) := by
  simp only [test,check,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    Fr.vle,Fr.vadd,Fr.vmul] at ok
  have anti : Antitone (fun k => ((tab k).suffix j).val) := Fin.antitone_iff_succ_le.mpr ok.2
  constructor
  · intro p hp
    left
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    by_cases he : E ≤ v
    · have h0 : eta C v = 0 := by simp [eta,(stop v hv' he).1]
      have ht : Binomial.tail (r-1) j 0 = 0 := by
        unfold Binomial.tail
        rw [Finset.sum_eq_single 0]
        · simp [Binomial.prob]
        · intro k _ hk
          simp [Binomial.prob,zero_pow hk]
        · simp
      simpa [singleM,h0,ht,Binomial.prob,zero_pow hj0.ne',
        (stop p hp (he.trans hv.2.le)).2] using a.nn
    have ec := (cover v hv' (lt_of_not_ge he)).cell
    apply le_trans _ (ok.1 (i v)).1.2
    refine add_le_add (Box.diag_ok ec hL hlo hhi hj prec)
      (mul_le_mul ?_ (Box.t_ok ec hL hlo hhi hj prec) (s.t_nn _ hv') (Fr.nn _))
    rcases lt_or_ge p E with h|h
    · have hw : 0 ≤ singleW C j p := by
        have := eta_nn C hp
        have := sub_pos.mpr hp.2
        unfold singleW
        positivity
      have c := cover p hp h
      exact (mul_le_mul c.price (Box.w_ok c.cell hhi j) hw (Fr.nn _)).trans
        ((ok.1 (i p)).2.trans (anti (inc ⟨hv.1,hv.2.trans h⟩ ⟨hp.1,h⟩ hv.2.le)))
    rw [(stop p hp h).2,zero_mul]
    exact Fr.nn _
  · intro p hp
    rcases lt_or_ge p E with h|h
    · exact (late_ok (cover p hp h) hlo hhi hj prop hp (nn p hp) prec).trans (ok.1 (i p)).1.1
    apply (transferred (j := j) prop hp (nn p hp)).trans
    simpa [(stop p hp h).2] using d.nn

end Band
end TwoColours.Cells
