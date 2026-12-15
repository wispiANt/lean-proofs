-- `HalfRollbackProof`: the `Integration` slot HalfRollback.
module

public import Fusible.Integration

@[expose] public section

/-! # Half rollback: an infinite floor X forces D < l

Assume D = l (so the selected width W = bit D is the last scale w = bit l). The left
neighbor lemma at X, w/2 (X infinite, X+w/2 occupied and finite) gives an occupied
X-w/2 of height at least h(X) = H-1, and rounding its successor gives the occupied
p = g - w/2. The mate p fuses with F to Q = (F+p+1)/2, and each Surv row contradicts
the strict loss h(r) < h(F) of `Failed`:

* carry: Q lies in the original window with reference r - w/2, and the floor of r at
  column l+1 is twice an odd number, so `floor_credit` pays;
* edge: Q lies in the preceding window with reference exactly r;
* bottom: Q = v+1-m+f/2 is r with its offset f delayed, so h(Q) ≤ h(r) by
  `CoarseMate.delay_count`, against h(Q) ≥ h(F)+1 from `fuse_lb`.

The row facts come from `Integration.align_proved` (already proved in `Integration`).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.L_halfrollback
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
noncomputable section

/-- The odd numerator of a point whose least grid is k ≥ 1. -/
theorem odd_of_least {x : ℚ} {k : ℕ} (k1 : 1 ≤ k) (h : LeastGrid x k) :
    ∃ U : ℤ, x = U / 2^k ∧ U % 2 = 1 := by
  obtain ⟨U, hU⟩ := h.1
  refine ⟨U, hU, ?_⟩
  by_contra odd
  apply h.2 (k-1) (by omega)
  refine ⟨U / 2, ?_⟩
  have e : U = 2 * (U / 2) := by omega
  have p : (2:ℚ)^k = 2 * 2^(k-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hU, p]
  conv_lhs => rw [e]
  push_cast
  field_simp

/-- The floor of r at column l+1 when r - t has odd numerator at column l and
0 ≤ t < bit H with l+1 < H. -/
theorem floor_double {r t : ℚ} {l H : ℕ} {U : ℤ} (hr : r - t = U / 2^l)
    (t0 : 0 ≤ t) (tH : t < bit H) (lH : l+1 < H) :
    ⌊r / bit (l+1)⌋ = 2 * U := by
  have small : bit H ≤ bit (l+2) := bit_le (by omega)
  have e : r / bit (l+1) = 2 * U + t * 2^(l+1) := by
    have : r = U / 2^l + t := by linarith
    rw [this]
    unfold bit
    rw [pow_succ]
    field_simp
  rw [e, Int.floor_eq_iff]
  have den : (0:ℚ) < 2^(l+1) := by positivity
  have hi : t * 2^(l+1) < 1 := by
    have : t < 1 / 2^(l+1) := by
      have b2 : bit (l+2) = 1 / 2^(l+1) / 2 := by unfold bit; rw [pow_succ]; ring
      have : (0:ℚ) < 1 / 2^(l+1) := by positivity
      linarith
    rwa [lt_div_iff₀ den] at this
  push_cast
  constructor
  · linarith [mul_nonneg t0 den.le]
  · linarith

theorem HalfRollback_proved : Integration.HalfRollback := by
  intro C n D l P v F g X fl s Dl deep hz grid gS hX rank mid
  by_contra hlt
  rw [show D = l by omega] at s
  have row := fl.row
  have ih := fl.ih
  have loss := fl.loss
  have fv : IsFusible v := row.iv.1
  have fF : IsFusible F := row.split.left
  have fg : IsFusible g := row.split.right
  have fX : IsFusible X := (rank 0).fusible
  -- notation
  have mpos : 0 < gapOf v := gapOf_pos v
  have wd : Integration.width v n = bit (hmax v+1+n) := Integration.width_eq v n
  have wle : Integration.width v n ≤ gapOf v :=
    div_le_self mpos.le (one_le_pow₀ (by norm_num))
  have wpos : 0 < Integration.width v n := by rw [wd]; exact bit_pos _
  have mbit : gapOf v = bit (hmax v + 1) := rfl
  obtain ⟨lo, hi⟩ := Integration.ref_window row
  have rv := PredecessorRollback.ref_value P v n
  have wv : Integration.width v n = gapOf v / 2^n := rfl
  have sum : F + g = 2*P - 1 := by linarith [row.split.value]
  have Zv : Z v = v + 2 * gapOf v := rfl
  have hiF := row.high.1
  have hig := row.high.2
  have Fv : F < v+1 := by rw [← wv] at rv; linarith
  have gv : g < v+1 := by rw [← wv] at rv; linarith
  have Pv : v+1 ≤ P := by rw [← wv] at rv; linarith
  have uX : gapOf X = bit (hmax g) := by unfold gapOf bit; rw [hX]
  have gval : g = X + bit (hmax g) := by rw [← uX]; exact gS
  have upos := bit_pos (hmax g)
  -- the row facts of the width row
  have al := Integration.align_proved fl s le_rfl deep
  dsimp only [Integration.LocalWidth] at al
  obtain ⟨f0, fd, -, cases⟩ := al
  have vl : hmax v ≤ l+1 := by
    rcases cases with ⟨_, lt, _⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> omega
  -- X + w/2 is occupied (rounding g) and below P
  have ul : bit (hmax g) < bit (l+1) := bit_lt (by omega)
  have grid1 : EnxLimit.Grid X (l+1) := gUp grid (by omega)
  have gb : ∀ j k : ℕ, j ≤ k → EnxLimit.Grid (bit j) k := fun j k h => gPow j k h
  have two := infinite_left_rank_ge_two rank
  have b1 := CountRows.bit_le_one (l+1)
  have fM : IsFusible (X + bit (l+1)) :=
    Shape.rounded fg (gAdd grid1 (gb _ _ le_rfl))
      (by linarith [bit_pos (l+1)])
      (by show X + bit (l+1) - bit (l+1) < g; linarith)
      (by show g < X + bit (l+1) + bit (l+1); linarith)
  obtain ⟨i, fin⟩ := not_forall.mp mid
  have vgrid : EnxLimit.Grid (v+1) (l+1) := gAdd (Splits.gridF fv vl) (gOne _)
  have Xv : X < v+1 := by linarith
  have top : X + bit (l+1) ≤ P := by
    have := gStep grid1 vgrid Xv
    change X + bit (l+1) ≤ v+1 at this
    linarith
  obtain ⟨fL, hL⟩ := LeftRows.left_neighbor ih rank grid1 fM fin top
  -- the occupied mate p = g - w/2
  set x' := X - bit (l+1) with hx'
  have gx' : gapOf x' ≤ bit (hmax g) := by
    change bit (hmax x' + 1) ≤ bit (hmax g)
    exact bit_le (by omega)
  have fS : IsFusible (x' + gapOf x') := (succ_eq fL).1
  have gH : EnxLimit.Grid g (hmax g) := Splits.gridF fg le_rfl
  have vm : bit (l+1) ≤ 2 * gapOf v := by
    have : bit (l+1) ≤ bit (hmax v) := bit_le vl
    have e : bit (hmax v) = 2 * bit (hmax v + 1) := by rw [bit_succ]; ring
    rw [mbit]; linarith
  have fp : IsFusible (g - bit (l+1)) :=
    Shape.rounded fS (gSub gH (gb _ _ (by omega)))
      (by linarith [bit_pos (l+1), gapOf_pos x'])
      (by show g - bit (l+1) - bit (hmax g) < x' + gapOf x'; linarith [gapOf_pos x'])
      (by show x' + gapOf x' < g - bit (l+1) + bit (hmax g); linarith)
  have pg : g - bit (l+1) < g := by linarith [bit_pos (l+1)]
  have leg : |F - (g - bit (l+1))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨fQ, FQ, -⟩ := Splits.fuse_lb fF fp leg rfl
  set Q := (F + (g - bit (l+1)) + 1) / 2 with hQ
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  have band := PredecessorRollback.partner_band row row.iv
  rcases cases with ⟨fpos, Ml, least, -⟩ | ⟨-, n1, eqD⟩ | ⟨-, n0, eqD⟩
  · -- carry: the reference r - w/2 in the original window
    have tb := Integration.tail_bounds P v g n
    have cgrid : EnxLimit.Grid (v+1-Integration.width v n) l := by
      rw [wd]
      exact gSub (gAdd (Splits.gridF fv (by omega)) (gOne _)) (gb _ _ (by omega))
    have fgrid := gSub least.1 cgrid
    have fbig := bit_le_of_grid fgrid fpos
    have refQ : ref Q v n = ref P v n - bit (l+1) := by
      rw [PredecessorRollback.ref_value, rv, hQ]; linarith
    have half : bit l = 2 * bit (l+1) := by rw [bit_succ]; ring
    have iv : InIv v (S v) Q n := by
      rw [PredecessorRollback.window_iff fv, refQ]
      constructor
      · rw [← wv]; linarith [bit_pos (l+1)]
      · linarith [bit_pos (l+1)]
    obtain ⟨-, -, -, -, fy, ht⟩ := PredecessorRollback.earlier_mate row ih fp pg leg rfl iv
    rw [refQ] at fy ht
    obtain ⟨U, hU, odd⟩ := odd_of_least (by omega) least
    have fl2 := floor_double (r := ref P v n) hU tb.1 tb.2 (by omega)
    have res : ¬ (4:ℤ) ∣ ⌊ref P v n / bit (l+1)⌋ := by rw [fl2]; omega
    have credit := PredecessorRollback.floor_credit fr band.2 (by omega) res
    have cy : (C:ℚ) ≤ ref P v n - bit (l+1) := by
      have := (PredecessorRollback.partner_band row iv).1
      rw [refQ] at this; linarith
    have pay := PredecessorRollback.pay_credit row ih fy ht cy
      (by linarith [bit_pos (l+1)]) credit
    have weak : hmax F ≤ hmax (ref P v n) := (Nat.le_add_right _ _).trans pay
    omega
  · -- edge: the reference r itself in the preceding window
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have wl : Integration.width v (j+1) = bit (l+1) := by rw [wd, eqD]
    have twice : gapOf v / 2^j = 2 * Integration.width v (j+1) := by
      rw [wv, pow_succ]; ring
    have refQ : ref Q v j = ref P v (j+1) := by
      rw [PredecessorRollback.ref_value, rv, hQ, twice, ← wv, wl]; linarith
    have iv : InIv v (S v) Q j := by
      rw [PredecessorRollback.window_iff fv, refQ, twice]
      constructor <;> linarith
    obtain ⟨-, -, -, -, -, ht⟩ := PredecessorRollback.earlier_mate row ih fp pg leg rfl iv
    rw [refQ] at ht
    exact (not_le.mpr loss) ht
  · -- bottom: Q = v+1-m+f/2 delays the offset f of r = v+1-m+f
    subst n0
    have w₀ : Integration.width v 0 = gapOf v := by rw [wv]; simp
    have l1 : l + 1 = hmax v := by omega
    have bl : bit (l+1) = 2 * gapOf v := by rw [l1, mbit, bit_succ]; ring
    set R := v + 1 - gapOf v with hR
    set r := ref P v 0 with hr
    have Qv : Q = R + (r - R) / 2 := by
      rw [hQ, hR, bl]; rw [← wv, w₀] at rv; linarith
    have Rr : R ≤ r := by rw [hR, ← w₀]; exact lo
    have rR : r < R + gapOf v := by rw [hR]; linarith
    have Rgrid : EnxLimit.Grid R (hmax v + 1) :=
      gSub (gAdd (Splits.gridF fv (by omega)) (gOne _)) (by rw [mbit]; exact gb _ _ le_rfl)
    have den : (0:ℚ) < 2^(hmax v + 1) := by positivity
    have scaled : (r - R) * 2^(hmax v + 1) < 1 := by
      have : r - R < 1 / 2^(hmax v + 1) := by
        change r - R < bit (hmax v + 1); rw [← mbit]; linarith
      rwa [lt_div_iff₀ den] at this
    have counts : ∀ k : ℤ, cnt ((C:ℚ)+1-r) k ≤ cnt ((C:ℚ)+1-Q) k := by
      intro k
      refine CoarseMate.cell_counts (k := hmax v + 1) Rgrid (by rw [Qv]; linarith)
        (by rw [Qv]; linarith) (by rw [← mbit]; exact rR)
        band.2 ?_ k
      intro k'
      rw [show 1 - (Q - R) * 2^(hmax v + 1) = (1 + (1 - (r - R) * 2^(hmax v + 1))) / 2 by
        rw [Qv]; ring]
      exact CoarseMate.delay_count (by linarith)
        (sub_le_self _ (mul_nonneg (by linarith) den.le)) k'
    have credit := CoarseMate.weak_credit (C := C) fQ fr counts
    -- Q is in the band [C, C+1) below P
    have Cv : (C:ℚ) - 1 + 2 * gapOf v ≤ v := by
      have gc : EnxLimit.Grid ((C:ℚ) - 1) (hmax v) :=
        gSub (Theorem6.BandT.grid_nat C _) (gOne _)
      have := gStep gc (Splits.gridF fv le_rfl) row.cut.1
      change (C:ℚ) - 1 + bit (hmax v) ≤ v at this
      have e : bit (hmax v) = 2 * bit (hmax v + 1) := by rw [bit_succ]; ring
      rw [mbit]; linarith
    have C1 : (1:ℕ) ≤ C := by
      have : (2:ℚ) < C := by linarith [row.band, row.cut.2]
      exact_mod_cast (show (1:ℚ) ≤ C by linarith)
    have Fg : hmax g ≤ hmax F := by
      rcases fl.branch with ⟨-, lt⟩ | ⟨-, eq, -⟩ <;> omega
    have gapQ : gapOf Q < gapOf v := by
      change bit (hmax Q + 1) < bit (hmax v + 1)
      exact bit_lt (by omega)
    have QP : Q + gapOf Q < P := by
      have : Q = P - gapOf v := by rw [hQ, bl]; linarith
      linarith
    have price := prefix_height_credit ih C1 fQ fr (by rw [Qv]; linarith) (by linarith)
      (by rw [Qv]; linarith [band.2]) band.2 QP credit
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_halfrollback

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_halfrollback.odd_of_least
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_halfrollback.floor_double
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_halfrollback.HalfRollback_proved
