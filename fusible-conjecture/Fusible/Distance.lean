module

public import Fusible.StrictChartRanks
public import Fusible.CellSync
public import Fusible.PullBack

@[expose] public section

/-!
# Distance to the next infinite point (F3)

For an infinite `z ∈ [2,P)` under `IH P`, the actual canonical
descent is a strict lag `StrictLag z p a i` followed by the pure cell
itinerary `CellItinerary 2 a i d' J l`. The itinerary ends with
its `gate` step, the departure from the cell `cellR 1 m` over base `1`, whose
precision is `J = hmax 1 + 1 + m`. With `d = p + d'` (all `T` steps from `z`
through and including that departure) this module proves

    hmax z = d + 2*J + 2, D = d + J,
    z + bit D < P → InfiniteLeftRank (z + bit D),
    ∀ w, z < w → w < z + bit D → w < P → ¬ InfiniteLeftRank w,

as `PullBack.DistanceProfile z D d J` and `PullBack.NextInfinite P z D`.

* `gate_distance`: the base case at `cellR 1 m`, every `m` (so `z = 2`).
* `lift`: one step `x ↦ T x = ref x a i` from any `x` in the half-open
  window `[edge a i, edge a (i+1))`, so both a lower-edge start (a pure cell)
  and a strict interior start. The candidate lands either strictly inside the
  window (`distance_reach_interior`) or exactly at the upper edge (`distance_reach_upper`).
* Composition along the actual walk: `pure_distance` (induction on the
  itinerary), `prefix_distance` (induction on the strict prefix).
* Heights, walk existence, agreement with any prior trace, and the main
  theorems `next_infinite` and `distance_profile`.

Cutoff guards. IH is used only through `rank_push_reference` (strict
reflection) at a point `w < P`. The reach clause is only asserted below `P`.
Above the cutoff nothing is claimed (`lift` is vacuous when `x ≥ P`). The
pull-back of infinite rank through a strict window and the infinite rank of
every cell edge over a base `≥ 1` are unconditional.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Distance
open GapA2 Cell EnxLimit Freeze StrictCharts
open FusibleNumber.Theorem6 (bit bit_pos bit_succ bit_lt)
open PullBack (NextInfinite DistanceProfile)
noncomputable section

/-! ## 0. Window geometry -/

/-- The translate `a + 1` is the first edge of every window over `a`. -/
theorem cell_edge_one_le (a : ℚ) (i : ℕ) : a + 1 ≤ Theorem6.edge a i := by
  rw [← Theorem6.edge_zero a]
  exact (Theorem6.edge_strict a).monotone (Nat.zero_le i)

/-- Every cell edge over a base at least one has infinite left rank (no IH). -/
theorem cell_edge_infinite {a : ℚ} (fa : IsFusible a) (one : 1 ≤ a) (i : ℕ) :
    InfiniteLeftRank (Theorem6.edge a i) :=
  (orderedOmegaDerivative_bottom omegaBaseOne i fa one).infinite

/-- The translate `a + 1` has infinite left rank (no IH). -/
theorem cell_translate_infinite {a : ℚ} (fa : IsFusible a) (one : 1 ≤ a) :
    InfiniteLeftRank (a + 1) := by
  have h := cell_edge_infinite fa one 0
  rwa [Theorem6.edge_zero] at h

/-- The next edge of a window is one tick of precision `hmax a + 1 + i + 1` above
the cell `cellR a i`. -/
theorem cell_edge_succ_eq (a : ℚ) (i : ℕ) :
    Theorem6.edge a (i+1) = cellR a i + bit (hmax a + 1 + i + 1) := by
  show cellR a (i+1) = cellR a i + bit (hmax a + 1 + i + 1)
  unfold cellR gapOf bit
  field_simp
  ring

/-- The affine chart of a window, written from a base point `x`. -/
theorem window_ref_affine (a x t : ℚ) (i : ℕ) : ref t a i = ref x a i + 2 * (t - x) := by
  have h := StrictCharts.affine a x (t - x) i
  rwa [show x + (t - x) = t by ring] at h

/-- Strict reflection below the cutoff (IH): an infinite point strictly inside
a window, at most `P`, has an infinite affine image. -/
theorem window_push_infinite {P a w : ℚ} {i : ℕ} (ih : IH P) (fa : IsFusible a)
    (lo : Theorem6.edge a i < w) (hi : w < Theorem6.edge a (i+1)) (wP : w ≤ P)
    (inf : InfiniteLeftRank w) : InfiniteLeftRank (ref w a i) :=
  fun k => rank_push_reference fa ih k lo hi wP (inf k)

/-- Strict transfer (no IH): a point strictly inside a window whose affine image
is infinite is infinite. -/
theorem window_pull_infinite {a w : ℚ} {i : ℕ} (fa : IsFusible a)
    (lo : Theorem6.edge a i < w) (hi : w < Theorem6.edge a (i+1))
    (inf : InfiniteLeftRank (ref w a i)) : InfiniteLeftRank w :=
  fun k => rank_pull_reference fa k lo hi (inf k)

/-! ## 1. Gate case -/

/-- **Gate case.** At the cell `cellR 1 m` over base `1`
(precision `J = hmax 1 + 1 + m`, duration `d = 1` including the departure) the
next infinite point below `P` is the next edge `cellR 1 (m+1)`, at distance
`bit (1 + J) = bit (J + 1)`. All images of the intervening strict points are
below `2`, so none of them is infinite. Every index `m`, including `z = 2`
(`m = 0`). -/
theorem gate_distance {P : ℚ} (ih : IH P) (m : ℕ) :
    NextInfinite P (cellR 1 m) (1 + (hmax (1:ℚ) + 1 + m)) := by
  have f1 : IsFusible (1:ℚ) := R2.one_fus
  have step : cellR 1 m + bit (1 + (hmax (1:ℚ) + 1 + m)) = Theorem6.edge 1 (m+1) := by
    rw [cell_edge_succ_eq, show 1 + (hmax (1:ℚ) + 1 + m) = hmax (1:ℚ) + 1 + m + 1 by omega]
  refine ⟨fun _ => ?_, fun w lo hi wP inf => ?_⟩
  · rw [step]
    exact cell_edge_infinite f1 le_rfl (m+1)
  · rw [step] at hi
    have lo' : Theorem6.edge 1 m < w := lo
    have img := window_push_infinite ih f1 lo' hi wP.le inf
    have two := infinite_left_rank_ge_two img
    have top := StrictCharts.affine_top (1:ℚ) m
    have aff := window_ref_affine 1 w (Theorem6.edge 1 (m+1)) m
    linarith

/-! ## 2. The single-step lift -/

/-- **Room.** The image `ref x a i` lies below the infinite translate
`a + 1 = ref (edge a (i+1)) a i ≤ x < P`, so the inductive next distance at the
image fits before or at that translate. -/
theorem distance_room {P x a : ℚ} {i D : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i ≤ x) (hi : x < Theorem6.edge a (i+1)) (xP : x < P)
    (next : NextInfinite P (ref x a i) D) : ref x a i + bit D ≤ a + 1 := by
  have a1 : a + 1 ≤ x := (cell_edge_one_le a i).trans lo
  have top := StrictCharts.affine_top a i
  have aff := window_ref_affine a x (Theorem6.edge a (i+1)) i
  have xr : ref x a i < a + 1 := by linarith
  by_contra! h
  exact next.gap (a+1) xr h (by linarith) (cell_translate_infinite fa one)

/-- Halving the room: the candidate `x + bit (D+1)` lies in the closed window. -/
theorem distance_candidate_le {P x a : ℚ} {i D : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i ≤ x) (hi : x < Theorem6.edge a (i+1)) (xP : x < P)
    (next : NextInfinite P (ref x a i) D) : x + bit (D+1) ≤ Theorem6.edge a (i+1) := by
  have r := distance_room fa one lo hi xP next
  have top := StrictCharts.affine_top a i
  have aff := window_ref_affine a x (Theorem6.edge a (i+1)) i
  have bh := bit_succ D
  linarith

/-- **Reach, strict interior.** If the candidate lies strictly inside the
window, its image is the image's own next infinite point, so it is infinite by
strict transfer. -/
theorem distance_reach_interior {P x a : ℚ} {i D : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i ≤ x) (hi : x < Theorem6.edge a (i+1)) (xP : x < P)
    (next : NextInfinite P (ref x a i) D)
    (inside : x + bit (D+1) < Theorem6.edge a (i+1)) :
    InfiniteLeftRank (x + bit (D+1)) := by
  have r := distance_room fa one lo hi xP next
  have a1 : a + 1 ≤ x := (cell_edge_one_le a i).trans lo
  have img : InfiniteLeftRank (ref x a i + bit D) := next.reach (by linarith)
  have bh := bit_succ D
  have hc : ref (x + bit (D+1)) a i = ref x a i + bit D := by
    rw [window_ref_affine a x (x + bit (D+1)) i]
    linarith
  have lo' : Theorem6.edge a i < x + bit (D+1) := by linarith [bit_pos (D+1)]
  apply window_pull_infinite fa lo' inside
  rw [hc]
  exact img

/-- **Reach, upper edge.** If the candidate is exactly the upper edge,
it is a cell edge over `a ≥ 1`, hence infinite. The closed affine image `a + 1`
there need not be the actual `T` value; it is not used. -/
theorem distance_reach_upper {x a : ℚ} {i D : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (eq : x + bit (D+1) = Theorem6.edge a (i+1)) :
    InfiniteLeftRank (x + bit (D+1)) := by
  rw [eq]
  exact cell_edge_infinite fa one (i+1)

/-- **Gap.** No infinite point lies strictly between `x` and the
candidate below `P`: by strict reflection (IH, at a point `< P`) its image would
be an infinite point strictly between the image and the image's next infinite
point, below `P`. -/
theorem distance_gap {P x a : ℚ} {i D : ℕ} (ih : IH P) (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i ≤ x) (hi : x < Theorem6.edge a (i+1)) (xP : x < P)
    (next : NextInfinite P (ref x a i) D) :
    ∀ w, x < w → w < x + bit (D+1) → w < P → ¬ InfiniteLeftRank w := by
  intro w xw wc wP winf
  have r := distance_room fa one lo hi xP next
  have ce := distance_candidate_le fa one lo hi xP next
  have a1 : a + 1 ≤ x := (cell_edge_one_le a i).trans lo
  have bh := bit_succ D
  have img := window_push_infinite ih fa (lo.trans_lt xw) (wc.trans_le ce) wP.le winf
  have hw := window_ref_affine a x w i
  exact next.gap (ref w a i) (by linarith) (by linarith) (by linarith) img

/-- **Single-step lift.** For any `x` in
the half-open window `[edge a i, edge a (i+1))` over a base `a ≥ 1` (a lower-edge
start or a strict interior start), the distance at `x` is half the distance at
its affine image `ref x a i` (which is `T x`, `StrictCharts.half_open`): the
exponent increases by one. Above the cutoff (`x ≥ P`) the statement is vacuous. -/
theorem distance_lift {P x a : ℚ} {i D : ℕ} (ih : IH P) (fa : IsFusible a) (one : 1 ≤ a)
    (lo : Theorem6.edge a i ≤ x) (hi : x < Theorem6.edge a (i+1))
    (next : NextInfinite P (ref x a i) D) : NextInfinite P x (D+1) := by
  rcases lt_or_ge x P with xP | Px
  · refine ⟨fun _ => ?_, distance_gap ih fa one lo hi xP next⟩
    rcases (distance_candidate_le fa one lo hi xP next).lt_or_eq with inside | eq
    · exact distance_reach_interior fa one lo hi xP next inside
    · exact distance_reach_upper fa one eq
  · refine ⟨fun h => ?_, fun w xw _ wP => ?_⟩
    · exfalso; linarith [bit_pos (D+1)]
    · exfalso; linarith

/-! ## 3. Composition along the actual walk -/

/-- The actual successor step of a pure cell (`succ`). -/
theorem cell_succ_step {b : ℚ} (fb : IsFusible b) (n : ℕ) : T (cellR (S b) n) = cellR b (n+1) := by
  have fs : IsFusible (S b) := (succ_eq fb).1
  have hh : hmax (S b) = hmax b+1 := hmax_succ fb
  rw [T_cellR fs,SE1.gap_half hh]
  unfold S cellR
  ring

/-- The actual limit step of a pure cell (`lim`). -/
theorem cell_lim_step {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    T (cellR y n) = cellR (y - bit (hmax y+n+1)) 0 := by
  rw [T_cellR fy]
  unfold cellR bit gapOf
  ring

/-- **Pure part.** Along the actual counted itinerary from `cellR y n`, with
duration `d` (through the departure from `1`) and final precision `J`, the
distance exponent is `d + J`. Induction on remaining duration. -/
theorem pure_distance {P y : ℚ} {n d J l : ℕ} (ih : IH P) (w : CellItinerary 2 y n d J l) :
    NextInfinite P (cellR y n) (d + J) := by
  induction w with
  | gate m =>
    have e : ((2:ℕ):ℚ) - 1 = 1 := by norm_num
    rw [e]
    exact gate_distance ih m
  | @succ b n d j l fb lo tail rec =>
    have fs : IsFusible (S b) := (succ_eq fb).1
    have one : 1 ≤ S b := by norm_num at lo; unfold S; linarith [gapOf_pos b]
    have hi : cellR (S b) n < Theorem6.edge (S b) (n+1) := Theorem6.edge_strict (S b) (Nat.lt_succ_self n)
    have hT : ref (cellR (S b) n) (S b) n = cellR b (n+1) :=
      (StrictCharts.half_open (x := cellR (S b) n) fs le_rfl hi).symm.trans (cell_succ_step fb n)
    have out := distance_lift (x := cellR (S b) n) ih fs one le_rfl hi (by rw [hT]; exact rec)
    rwa [show d + 1 + j = d + j + 1 by omega]
  | @lim y n d j l fy ns lo tail rec =>
    have one : 1 ≤ y := by
      change (2:ℚ)-1 ≤ y-bit (hmax y+n+1) at lo
      linarith [bit_pos (hmax y+n+1)]
    have hi : cellR y n < Theorem6.edge y (n+1) := Theorem6.edge_strict y (Nat.lt_succ_self n)
    have hT : ref (cellR y n) y n = cellR (y - bit (hmax y+n+1)) 0 :=
      (StrictCharts.half_open (x := cellR y n) fy le_rfl hi).symm.trans (cell_lim_step fy n)
    have out := distance_lift (x := cellR y n) ih fy one le_rfl hi (by rw [hT]; exact rec)
    rwa [show d + 1 + j = d + j + 1 by omega]

/-- **Strict part.** Each strict step `x ↦ T x` (`2 ≤ x`, not Bottom) adds one
to the exponent. -/
theorem prefix_distance {P x z : ℚ} {p D : ℕ} (ih : IH P) (w : InteriorPrefix x p z) :
    NextInfinite P z D → NextInfinite P x (p + D) := by
  induction w with
  | nil => intro next; simpa using next
  | @step x d z above inside tail rec =>
    intro next
    obtain ⟨fa, one, lo, hi⟩ := strict_canonical_edges above (mt StrictCharts.bottom_iff.mpr inside)
    have hT := StrictCharts.half_open fa lo.le hi
    have out := distance_lift ih fa one lo.le hi (by rw [← hT]; exact rec next)
    rwa [show d + 1 + D = d + D + 1 by omega]

/-! ## 4. Heights, the visit at base 1, and the main theorems -/

/-- Pricing the pure part (`priceC`, `lemmaH_pow`):
`hmax (cellR y n) = d + 2J + 2` below `P`. -/
theorem distance_pure_height {P y : ℚ} {n d J l : ℕ} (ih : IH P) (w : CellItinerary 2 y n d J l)
    (fx : IsFusible (cellR y n)) (lt : cellR y n < P) : hmax (cellR y n) = d + 2*J + 2 := by
  have h := (priceC (by decide : (1:ℚ)≤2) (w.to_drop (by decide)) ih fx lt).2
  have hm : hmax (Dp 2 J) = 2*J+2 := lemmaH_pow J
  rw [hm] at h
  omega

/-- The itinerary ends at its visit to the cell `cellR 1 m` over base `1`, with
precision `J = hmax 1 + 1 + m`, after `e = d - 1` actual steps; the last step
is the departure from `1` to `Dp 2 J`. -/
theorem distance_itinerary_gate {y : ℚ} {n d J l : ℕ} (w : CellItinerary 2 y n d J l) :
    ∃ m e, CellTrace 2 (cellR y n) e (cellR 1 m) ∧ d = e + 1 ∧ J = hmax (1:ℚ) + 1 + m := by
  induction w with
  | gate m =>
    have e : ((2:ℕ):ℚ) - 1 = 1 := by norm_num
    rw [e]
    exact ⟨m, 0, .nil _, rfl, rfl⟩
  | @succ b n d j l fb lo tail rec =>
    obtain ⟨m, e, tr, de, je⟩ := rec
    have one : 1 ≤ S b := by norm_num at lo; unfold S; linarith [gapOf_pos b]
    have two : (2:ℚ) ≤ cellR (S b) n := by
      have h := cell_edge_one_le (S b) n
      change S b + 1 ≤ cellR (S b) n at h
      linarith
    exact ⟨m, e+1, .step two (by rw [cell_succ_step fb]; exact tr), by omega, je⟩
  | @lim y n d j l fy ns lo tail rec =>
    obtain ⟨m, e, tr, de, je⟩ := rec
    have one : 1 ≤ y := by
      change (2:ℚ)-1 ≤ y-bit (hmax y+n+1) at lo
      linarith [bit_pos (hmax y+n+1)]
    have two : (2:ℚ) ≤ cellR y n := by
      have h := cell_edge_one_le y n
      change y + 1 ≤ cellR y n at h
      linarith
    exact ⟨m, e+1, .step two (by rw [cell_lim_step fy]; exact tr), by omega, je⟩

/-- The departure from the gate cell lands at `Dp 2 J`. -/
theorem distance_gate_departure (m : ℕ) : T (cellR 1 m) = Dp 2 (hmax (1:ℚ) + 1 + m) := by
  rw [T_cellR R2.one_fus]
  unfold Dp gapOf
  rw [pow_add]
  norm_num
  ring

/-- The landing grade determines `J`. -/
theorem dp_two_inj {J₁ J₂ : ℕ} (h : Dp 2 J₁ = Dp 2 J₂) : J₁ = J₂ := by
  have h' : bit J₁ = bit J₂ := by unfold Dp at h; show (1:ℚ)/2^J₁ = 1/2^J₂; linarith
  rcases lt_trichotomy J₁ J₂ with lt | eq | gt
  · exact absurd h' (ne_of_gt (bit_lt lt))
  · exact eq
  · exact absurd h' (ne_of_lt (bit_lt gt))

/-- **Caller coverage.** Any two first drops below `2` from the same start agree
in duration and landing grade, so a caller holding a prior trace of the actual
walk gets the same `d` and `J`. -/
theorem distance_drop_agree {z : ℚ} {d₁ d₂ J₁ J₂ : ℕ} (h₁ : DropC 2 z d₁ (Dp 2 J₁))
    (h₂ : DropC 2 z d₂ (Dp 2 J₂)) : d₁ = d₂ ∧ J₁ = J₂ := by
  obtain ⟨dd, jj⟩ := dropC_unique h₁ h₂
  exact ⟨dd, dp_two_inj jj⟩

/-- The walk is the actual first drop of `z` below `2`. -/
theorem distance_walk_drop {z a : ℚ} {p i d J l : ℕ} (lag : StrictLag z p a i)
    (pure : CellItinerary 2 a i d J l) : DropC 2 z (p + d) (Dp 2 J) :=
  (StrictCharts.trace_two lag.2.2).drop (pure.to_drop (by decide))

/-- **Distance from a given walk.** For any strict lag and counted
itinerary of `z`, with
`d = p + d'` and `J` the precision at base `1`, the distance exponent is
`D = d + J` and the height is `hmax z = d + 2J + 2`. -/
theorem distance_of_walk {P z a : ℚ} {p i d' J l : ℕ} (ih : IH P) (fz : IsFusible z)
    (zP : z < P) (lag : StrictLag z p a i) (pure : CellItinerary 2 a i d' J l) :
    NextInfinite P z (p + d' + J) ∧ DistanceProfile z (p + d' + J) (p + d') J := by
  have nd := prefix_distance ih lag.2.2 (pure_distance ih pure)
  obtain ⟨fc, cP, hp⟩ := StrictCharts.price lag.2.2 ih fz zP
  have hh := distance_pure_height ih pure fc cP
  refine ⟨by rwa [Nat.add_assoc], ⟨by omega, rfl⟩⟩

/-- The actual walk exists for every infinite `z < P` (`StrictCharts.lag_exists`,
 `counted_itinerary`). -/
theorem distance_walk_exists {P z : ℚ} (ih : IH P) (inf : InfiniteLeftRank z) (zP : z < P) :
    ∃ p a i d' J l, StrictLag z p a i ∧ CellItinerary 2 a i d' J l := by
  obtain ⟨p, a, i, lag⟩ := StrictCharts.lag_exists ih zP.le inf
  obtain ⟨d, J, l, pure⟩ := counted_itinerary (C := 2) (by norm_num) lag.1
    (by norm_num; exact lag.2.1) i
  exact ⟨p, a, i, d, J, l, lag, pure⟩

/-- ** main theorem (F3).** Height and convention;
distance. For `IH P` and infinite `z` with
`2 ≤ z < P`, the actual descent of `z` (a strict lag then a counted itinerary)
visits the cell `cellR 1 m` over base `1` after `e` steps, departs to `Dp 2 J`
with `J = hmax 1 + 1 + m` the visit precision, and with `d = e + 1` (all steps
through and including the departure) and `D = d + J`:
`NextInfinite P z D` and `DistanceProfile z D d J`. Any other first drop of `z`
below `2` has the same `d` and `J` (`distance_drop_agree`). -/
theorem next_infinite_distance {P z : ℚ} (ih : IH P) (inf : InfiniteLeftRank z)
    (_z2 : 2 ≤ z) (zP : z < P) :
    ∃ (p : ℕ) (a : ℚ) (i d J l m e : ℕ),
      StrictLag z p a i ∧ CellItinerary 2 a i (d - p) J l ∧ p ≤ d ∧
      CellTrace 2 z e (cellR 1 m) ∧ d = e + 1 ∧ J = hmax (1:ℚ) + 1 + m ∧
      T (cellR 1 m) = Dp 2 J ∧ DropC 2 z d (Dp 2 J) ∧
      NextInfinite P z (d + J) ∧ DistanceProfile z (d + J) d J := by
  obtain ⟨p, a, i, d', J, l, lag, pure⟩ := distance_walk_exists ih inf zP
  obtain ⟨nd, dp⟩ := distance_of_walk ih (inf 0) zP lag pure
  obtain ⟨m, e, tr, de, je⟩ := distance_itinerary_gate pure
  have whole : CellTrace 2 z (p + e) (cellR 1 m) := (StrictCharts.trace_two lag.2.2).append tr
  refine ⟨p, a, i, p + d', J, l, m, p + e, lag, by rwa [Nat.add_sub_cancel_left], by omega,
    whole, by omega, je, by rw [je]; exact distance_gate_departure m, distance_walk_drop lag pure, nd, dp⟩

/-- **Discharges `PullBack.NextInfinite`.** -/
theorem next_infinite {P z : ℚ} (ih : IH P) (inf : InfiniteLeftRank z) (z2 : 2 ≤ z) (zP : z < P) :
    ∃ D d J, NextInfinite P z D ∧ DistanceProfile z D d J ∧ DropC 2 z d (Dp 2 J) := by
  obtain ⟨_, _, _, d, J, _, _, _, _, _, _, _, _, _, _, drop, nd, dp⟩ :=
    next_infinite_distance ih inf z2 zP
  exact ⟨d + J, d, J, nd, dp, drop⟩

/-- **Discharges `PullBack.DistanceProfile` for a caller's trace.** Whatever
first drop `DropC 2 z d (Dp 2 J)` a caller holds, the profile and the distance
hold with exactly that `d` and `J`. -/
theorem distance_profile {P z : ℚ} {d J : ℕ} (ih : IH P) (inf : InfiniteLeftRank z)
    (z2 : 2 ≤ z) (zP : z < P) (drop : DropC 2 z d (Dp 2 J)) :
    NextInfinite P z (d + J) ∧ DistanceProfile z (d + J) d J := by
  obtain ⟨D, d₀, J₀, nd, dp, drop₀⟩ := next_infinite ih inf z2 zP
  obtain ⟨rfl, rfl⟩ := distance_drop_agree drop₀ drop
  have e := dp.dist
  subst e
  exact ⟨nd, dp⟩

/-- Check at `z = 2 = cellR 1 0`: `d = 1`, `J = hmax 1 + 1 = 3`, `D = 4`, so the
next infinite point is `2 + 1/16 = 33/16` and `hmax 2 = 9`. -/
theorem distance_at_two {P : ℚ} (ih : IH P) (two : 2 < P) :
    NextInfinite P 2 4 ∧ DistanceProfile 2 4 1 3 := by
  have h1 : hmax (1:ℚ) = 2 := by
    have := lemmaH_pow 0
    norm_num at this
    exact this
  have g : CellItinerary 2 1 0 1 3 0 := by
    have g0 := CellItinerary.gate (C := 2) 0
    have e : ((2:ℕ):ℚ) - 1 = 1 := by norm_num
    rw [e, h1] at g0
    exact g0
  have out := distance_of_walk ih (by simpa using Theorem6.integer_fusible 2) two StrictCharts.lag_two g
  simpa using out

/-- ** use at R (`u = b_H`).** A distance exponent above a grid level `H`
gives an infinite point `z + bit D` below the grid point `z + bit H < P`; rounding
up keeps infinite rank. -/
theorem round_up_at_cut {P z : ℚ} {D H : ℕ} (nx : NextInfinite P z D) (HD : H < D)
    (grid : EnxLimit.Grid (z + bit H) H) (below : z + bit H < P) :
    InfiniteLeftRank (z + bit H) := by
  have lt := bit_lt HD
  have inf := nx.reach (by linarith)
  exact infinite_rank_round_up_unconditional inf grid (by linarith) (by linarith [bit_pos D])

end
end FusibleNumber.TheoremC.HeightBridge.EB.Distance

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_edge_one_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_edge_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_translate_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_edge_succ_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.window_ref_affine
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.window_push_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.window_pull_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.gate_distance
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_room
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_candidate_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_reach_interior
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_reach_upper
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_gap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_lift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_succ_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.cell_lim_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.pure_distance
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.prefix_distance
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_pure_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_itinerary_gate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_gate_departure
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.dp_two_inj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_drop_agree
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_walk_drop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_of_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_walk_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.next_infinite_distance
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.next_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.distance_at_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Distance.round_up_at_cut
