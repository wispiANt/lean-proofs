module

public import Fusible.DyadicPrice
public import Fusible.FirstBand

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- On an attaining normalized row, the exact catalog instance at the first
successor of the parent is equivalent to the pending scalar comparison. -/
theorem successor_member_iff_price {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (att : hmax F+1 = hmax P) :
    IsFusible (partner v (S v) (S P) n) ↔ hmax F ≤ hmax (ref P v n) := by
  let r := ref P v n
  have fr : IsFusible r := membership row.lim.1 row.iv ih
  have delta := SE1.gap_two att
  have e : partner v (S v) (S P) n = r+gapOf F := by
    dsimp only [r,ref,partner,S]; linarith
  rw [e]
  constructor
  · intro f
    by_contra! bad
    have short : gapOf F < gapOf r := Theorem6.bit_lt (Nat.succ_lt_succ bad)
    exact (succ_eq fr).2 _ f ⟨lt_add_of_pos_right _ (gapOf_pos F),add_lt_add_right short r⟩
  · intro bound
    obtain ⟨legal,eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
      (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using row.iv.2.2.2.2.1)
      (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using row.iv.2.2.2.2.2)
    have cap := (Splits.fuse_lb (Splits.sj_fus row.iv.1 (n+1)).1 fr legal eq.symm).2.2
    change hmax r+1 ≤ hmax P at cap
    change hmax F ≤ hmax r at bound
    have same : gapOf F = gapOf r := by unfold gapOf; rw [show hmax F=hmax r by omega]
    rw [same]
    exact (succ_eq fr).1

/-- The exact interval-membership conjecture from the catalog. -/
def PartnerMembership : Prop := ∀ (x y q : ℚ) (n : ℕ), InIv x y q n → IsFusible q →
  IsFusible (partner x y q n)

/-- The residual is necessary as well as sufficient. A failing comparison
would produce an actual catalog counterexample at the raised parent. -/
theorem precision_iff_catalog : PrecisionResidual ↔ PartnerMembership := by
  constructor
  · intro rest x y q n iv fq
    exact conj_7_1_of_precision rest x y q n iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 fq iv.2.2.2.2
  · intro cat C P v F g n row ih att _ _ _ _
    apply (successor_member_iff_price row ih att).mp
    exact cat v (S v) (S P) n (raised_iv row.lim.1 (by linarith [row.band]) row.iv)
      (succ_eq row.lim.1).1

/-- Any failing attaining comparison gives an explicit window above the
verified first band, with an occupied point and an unoccupied partner. -/
theorem failed_price_witness {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (att : hmax F+1 = hmax P) (bad : hmax (ref P v n) < hmax F) :
    3073/1024 < S P ∧ InIv v (S v) (S P) n ∧ IsFusible (S P) ∧
      ¬ IsFusible (partner v (S v) (S P) n) := by
  have window := raised_iv row.lim.1 (by linarith [row.band]) row.iv
  have occ : IsFusible (S P) := (succ_eq row.lim.1).1
  have miss := fun f => (not_le_of_gt bad) ((successor_member_iff_price row ih att).mp f)
  refine ⟨?_,window,occ,miss⟩
  by_contra! small
  exact miss (conj_7_1_first_band _ _ _ _ window.1 window.2.1 window.2.2.1 window.2.2.2.1
    small occ window.2.2.2.2)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.successor_member_iff_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.precision_iff_catalog
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.failed_price_witness
