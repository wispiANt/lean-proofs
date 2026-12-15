-- `RoofPersistence` : roof persistence, low sum digits and strict roofs,
-- proved from Integration.BaseRow.
module

public import Fusible.Integration
public import Fusible.Roofs
public import Fusible.InfiniteRankRounding
public import Fusible.ExactOmegaHeight

@[expose] public section

/-! `Integration`. Downstream of Integration, so no import cycle. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration
noncomputable section

variable {C n D l k : ℕ} {P v F g X V : ℚ}

/-! ## Small arithmetic -/

theorem bit_inj {a b : ℕ} (h : bit a = bit b) : a = b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · exact absurd h (bit_lt lt).ne'
  · exact eq
  · exact absurd h (bit_lt gt).ne

theorem dig_small {f : ℚ} {j : ℕ} (lo : 0 ≤ f) (hi : f < bit j) : Joint.dig f j = 0 := by
  have p : (0:ℚ) < 2^j := by positivity
  have one : bit j * 2^j = 1 := by unfold bit; field_simp
  have m := mul_lt_mul_of_pos_right hi p
  have fl : ⌊f * 2^j⌋ = 0 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · positivity
    · linarith
  unfold Joint.dig
  rw [fl]
  simp

theorem grid_two {x : ℚ} {j : ℕ} (h : EnxLimit.Grid x (j+1)) : EnxLimit.Grid (2*x) j := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U, ?_⟩
  rw [pow_succ]
  field_simp
  try ring

theorem bit_add (a b : ℕ) : bit (a + b) = bit a / 2^b := by
  unfold bit; rw [pow_add]; field_simp

theorem gap_bit (v : ℚ) : gapOf v = bit (hmax v + 1) := by
  unfold gapOf bit; rfl

/-- The width at the BaseRow depth (`width_of_table`). -/
theorem widthOf (z : BaseRow C P v F g n D l X V) :
    CoarseMate.Width v (ref P v n) n (hmax g) D :=
  Roofs.width_of_table z.failed.row z.surv

/-! ## Roof persistence · PersistF and PersistG -/

/-- At `H−1` the F roof is V (`last_scale`; (5)). -/
theorem roofF_last (z : BaseRow C P v F g n D l X V) :
    Joint.roofAt F (hmax g - 1) = V := by
  have tb := tail_bounds P v g n
  have lt := bit_lt (show hmax g - 1 < hmax g by have := z.deep; omega)
  have gV : EnxLimit.Grid V (hmax g - 1) := gUp z.gridV (by have := z.deep; omega)
  have fl : gridFloor F (hmax g - 1) = V - bit (hmax g - 1) :=
    Joint.gridFloor_eq (Joint.grid_sub gV (Joint.grid_bit _))
      (by linarith [z.arm]) (by linarith [z.arm])
  unfold Joint.roofAt
  rw [fl]
  ring

/-- At the last infinite scale l the g roof is U = X + b_l. -/
theorem roofG_last (z : BaseRow C P v F g n D l X V) :
    Joint.roofAt g l = X + bit l := by
  have e := arms z
  have lt := bit_lt (show l < hmax g by have := z.deep; omega)
  have fl : gridFloor g l = X :=
    Joint.gridFloor_eq z.grid (by linarith [bit_pos (hmax g)]) (by linarith)
  unfold Joint.roofAt
  rw [fl]

/-- The F roof stays infinite through `H−1`: every coarser roof rounds V upwards. -/
theorem persistF : Integration.PersistF := by
  intro C n D l P v F g X V z k _ hk
  have anti := Joint.roof_anti F hk
  rw [roofF_last z] at anti
  have tb := tail_bounds P v g n
  have fl := Joint.gridFloor_le F k
  refine infinite_rank_round_up_unconditional z.infiniteV (Joint.roof_grid F k) anti ?_
  unfold Joint.roofAt
  linarith [z.arm]

/-- The g roof is infinite at every scale from the joint start through l:
every coarser roof rounds the exact omega point U upwards. -/
theorem persistG : Integration.PersistG := by
  intro C n D l P v F g X V z k _ hk
  have anti := Joint.roof_anti g hk
  rw [roofG_last z] at anti
  have e := arms z
  have lt := bit_lt (show l < hmax g by have := z.deep; omega)
  have fl := Joint.gridFloor_le g k
  refine infinite_rank_round_up_unconditional z.exactU.1 (Joint.roof_grid g k) anti ?_
  unfold Joint.roofAt
  linarith

/-! ## Joint walk · LowZero -/

/-- F+g is the offset f above a point of grid D, in edge and bottom. -/
theorem sum_split (z : BaseRow C P v F g n D l X V) :
    F + g = (2*v + 1 + 2*gapOf v - 2*(gapOf v / 2^n)) + offset P v n := by
  have s := Roofs.arm_sum z.failed.row
  unfold offset Integration.width
  unfold Z at s
  linarith

theorem lowZero : Integration.LowZero := by
  intro C n D l P v F g X V z k hk0 hkM
  have row := z.failed.row
  have fv : IsFusible v := row.iv.1
  have f0 : 0 ≤ offset P v n := by
    have := base_le_ref row
    unfold offset Integration.width
    linarith
  have dM : gapOf v / 2^n = bit (hmax v+1+n) := width_eq v n
  have split := sum_split z
  obtain ⟨_, ud, _, _, cases⟩ := widthOf z
  rcases cases with ⟨_, _, _, _, bD, _⟩ | ⟨_, small, _, wd⟩ | ⟨hn, small, bD⟩
  · -- carry: W < d, so k0 = M and the range is empty
    exfalso
    have : hmax v+1+n < D := by
      by_contra! h
      have := bit_le h
      rw [dM] at bD
      linarith
    omega
  · -- edge: W = 2d, D = M−1
    have hD : D + 1 = hmax v+1+n := by
      apply bit_inj
      rw [bit_add D 1, wd, dM]
      ring
    have kD : k = D := by omega
    rw [kD]
    have c : EnxLimit.Grid (2*v + 1 + 2*gapOf v - 2*(gapOf v / 2^n)) D := by
      have e : 2*v + 1 + 2*gapOf v - 2*(gapOf v / 2^n) =
          (v + v + 1 + bit (hmax v)) - bit D := by
        rw [wd, gap_bit v, bit_succ]
        ring
      rw [e]
      have gv := Splits.gridF fv (show hmax v ≤ D by omega)
      exact gSub (gAdd (gAdd (gAdd gv gv) (gOne _)) (gUp (Joint.grid_bit _) (by omega)))
        (Joint.grid_bit _)
    rw [split, Joint.dig_add_grid c le_rfl]
    apply dig_small f0
    rw [hD, ← dM]
    unfold offset Integration.width
    linarith
  · -- bottom: n = 0, W = 4m, D = M−2
    subst hn
    have hD : D + 2 = hmax v + 1 := by
      apply bit_inj
      rw [bit_add D 2, bD, gap_bit v]
      ring
    have kD : D ≤ k := by omega
    have c : EnxLimit.Grid (2*v + 1 + 2*gapOf v - 2*(gapOf v / 2^0)) D := by
      have e : 2*v + 1 + 2*gapOf v - 2*(gapOf v / 2^0) = 2*v + 1 := by ring
      rw [e]
      exact gAdd (grid_two (Splits.gridF fv (show hmax v ≤ D+1 by omega))) (gOne _)
    rw [split, Joint.dig_add_grid c kD]
    apply dig_small f0
    have : bit (hmax v + 1 + 0) ≤ bit (k+1) := bit_le (by omega)
    rw [← dM] at this
    unfold offset Integration.width
    linarith

/-! ## Initial roofs · StrictF and StrictG -/

/-- The bound the argument proves (`upper`, `parent`): weak at P. -/
theorem weak (z : BaseRow C P v F g n D l X V) :
    Joint.roofAt F (min D (hmax v+1+n)) ≤ v + 1 ∧
    Joint.roofAt g (min D (hmax v+1+n)) ≤ v + 1 ∧ v + 1 ≤ P :=
  ⟨(Roofs.upper z.failed.row (widthOf z) le_rfl).1,
   (Roofs.upper z.failed.row (widthOf z) le_rfl).2, Roofs.parent z.failed.row⟩

/-- Above the bottom interval the parent is strictly above v+1 (window of index n ≥ 1). -/
theorem parent_strict (z : BaseRow C P v F g n D l X V) (hn : 1 ≤ n) : v + 1 < P := by
  have w := (window_bounds z.failed.row).1
  have m := gapOf_pos v
  have p : (2:ℚ) ≤ 2^n := by
    calc (2:ℚ) = 2^1 := by norm_num
      _ ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have q : gapOf v / 2^n ≤ gapOf v / 2 := div_le_div_of_nonneg_left m.le (by norm_num) p
  linarith

/-- The one configuration left open: n = 0 and P = v+1. Then f = 0, the row is
bottom (W = 4m) and the joint start is D = M−2. -/
theorem residual (z : BaseRow C P v F g n D l X V) (hn : n = 0) (hP : P = v + 1) :
    offset P v n = 0 ∧ bit D = 4 * gapOf v ∧ D + 2 = hmax v + 1 := by
  subst hn
  have f : offset P v 0 = 0 := by
    unfold offset Integration.width
    rw [ref_eq, hP]
    ring
  obtain ⟨_, _, _, _, cases⟩ := widthOf z
  have u := bit_pos (hmax g)
  rcases cases with ⟨_, room, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, _, bD⟩
  · exfalso
    have : offset P v 0 = ref P v 0 - (v + 1 - gapOf v / 2^0) := rfl
    linarith
  · omega
  · refine ⟨f, bD, ?_⟩
    apply bit_inj
    rw [bit_add D 2, bD, gap_bit v]
    ring

/-- In the residual configuration P = v+1 is an accumulation of infinite ranks
(translate_accumulates, the argument), so a k0 roof equal to P is never exact omega. -/
theorem residual_accumulates (z : BaseRow C P v F g n D l X V) (hP : P = v + 1) :
    InfiniteLeftAccumulation P := by
  rw [hP]
  exact translate_accumulates z.failed.row.iv.1 (by linarith [z.failed.row.band])

/-- Named residual hypothesis: in the bottom interval the parent is not v+1. -/
def ParentAboveCut : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V → n = 0 → v + 1 < P

theorem strict_of (z : BaseRow C P v F g n D l X V) (h : v + 1 < P) :
    Joint.roofAt F (min D (hmax v+1+n)) < P ∧ Joint.roofAt g (min D (hmax v+1+n)) < P := by
  obtain ⟨a, b, -⟩ := weak z
  exact ⟨by linarith, by linarith⟩

theorem parent_above (cut : ParentAboveCut) (z : BaseRow C P v F g n D l X V) : v + 1 < P := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact cut z h
  · exact parent_strict z h

theorem strictF (cut : ParentAboveCut) : Integration.StrictF := by
  intro C n D l P v F g X V z
  exact (strict_of z (parent_above cut z)).1

theorem strictG (cut : ParentAboveCut) : Integration.StrictG := by
  intro C n D l P v F g X V z
  exact (strict_of z (parent_above cut z)).2

/-- Unconditional form: strict except in the residual configuration. -/
theorem strict_or_residual (z : BaseRow C P v F g n D l X V) :
    (Joint.roofAt F (min D (hmax v+1+n)) < P ∧ Joint.roofAt g (min D (hmax v+1+n)) < P) ∨
    (n = 0 ∧ P = v + 1 ∧ offset P v n = 0 ∧ bit D = 4 * gapOf v ∧ D + 2 = hmax v + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rcases (Roofs.parent z.failed.row).lt_or_eq with lt | eq
    · exact .inl (strict_of z lt)
    · exact .inr ⟨h, eq.symm, residual z h eq.symm⟩
  · exact .inl (strict_of z (parent_strict z h))

end
end FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.persistF
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.persistG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.lowZero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.weak
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.parent_strict
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.residual
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.residual_accumulates
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.strictF
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.strictG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RoofPersistence.strict_or_residual
