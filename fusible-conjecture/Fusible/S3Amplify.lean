module

public import Fusible.MarkGain
public import Fusible.StrictChartRanks

@[expose] public section

/-!
# amplification and reset margins

Walks are real `CellTrace`s over the pure base cells `cellR y n` whose precision is
`hmax y + 1 + n`, as in `MarkGain` (`WalkBound`, `Mark`, `list_walk` and `tail_walk`). Nothing here assumes attainment or anything about an original
parent: every statement is about the local walk and is reusable at R.

Named inputs (never axioms):
* `MarkLift` — the s chart steps from (a, Y) to (x, Y') act on (x, Y'] by the affine
  inverse `up`, keeping limits and shifting heights and departure heights by s.
* `BottomPrice E` — the bottom subtraction price h(E − b_q) ≥ 2q+1.
  Proved here for E = 2 (`two_price`).
* `Transport` — the transport conclusion (proved in the general case by `BottomTransport.transport`), with the
  precision-monotonicity clause the argument uses for K' ≥ K₁.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.S3Amplify
open GapA2 Cell EnxLimit Freeze MarkGain
open Theorem6 (bit bit_pos bit_succ bit_le bit_lt Digits Ordered Word Point value endBit)
noncomputable section

/-! ## Arithmetic of the affine inverse -/

/-- The affine inverse of s chart steps fixing Y ↦ Y': distances to Y scale by 2^(−s). -/
abbrev up (Y Y' : ℚ) (s : ℕ) (u : ℚ) : ℚ := Y - (Y' - u) / 2^s

theorem bit_add (i k : ℕ) : bit (i + k) = bit i / 2^k := by
  show (1:ℚ) / 2^(i+k) = 1 / 2^i / 2^k
  rw [pow_add, div_div]

theorem up_sub (Y Y' u : ℚ) (s q : ℕ) : up Y Y' s (u - bit q) = up Y Y' s u - bit (q + s) := by
  unfold up
  rw [bit_add q s]
  ring

theorem up_lt {Y Y' u v : ℚ} {s : ℕ} (h : u < v) : up Y Y' s u < up Y Y' s v := by
  unfold up
  have : (Y' - v) / 2^s < (Y' - u) / 2^s :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

theorem up_le {Y Y' u : ℚ} {s : ℕ} (h : u ≤ Y') : up Y Y' s u ≤ Y := by
  unfold up
  have : 0 ≤ (Y' - u) / 2^s := div_nonneg (by linarith) (by positivity)
  linarith

/-- Offsets measured from Y: a point aligned with Y' at G lifts to grid G+s. -/
theorem grid_up {Y Y' u : ℚ} {s G : ℕ} (gY : EnxLimit.Grid Y (G + s))
    (gY' : EnxLimit.Grid Y' G) (gu : EnxLimit.Grid u G) :
    EnxLimit.Grid (up Y Y' s u) (G + s) := by
  obtain ⟨D, hD⟩ := gSub gY' gu
  refine gSub gY ⟨D, ?_⟩
  rw [hD, pow_add, div_div]

/-! ## Named inputs -/

/-- **Named input.** The s chart steps carry a to x and
Y to the image midpoint Y'. On (x, Y'] their inverse is `up Y Y' s`, it sends x to a, it keeps
limits, and it raises by s the height of a limit and of each landing of a departure from it
at a precision q > h(x), so that the landing stays in [x, Y'] (a landing exactly at x
included: "IH on the original charts"). `deep` is h(Y') ≥ h(x)+1 from (10). The orbit fields only record
which steps are meant; the proofs below use the other fields. -/
structure MarkLift (a x Y Y' : ℚ) (s : ℕ) : Prop where
  orbit_a : T^[s] a = x
  orbit_Y : T^[s] Y = Y'
  base : up Y Y' s x = a
  top : hmax Y = hmax Y' + s
  deep : hmax x < hmax Y'
  fY : IsFusible Y
  fY' : IsFusible Y'
  limit : ∀ u, x < u → u ≤ Y' → Limit u → Limit (up Y Y' s u)
  height : ∀ u, x < u → u ≤ Y' → Limit u → hmax (up Y Y' s u) = hmax u + s
  depart : ∀ u q, x < u → u ≤ Y' → Limit u → hmax u < q → hmax x < q →
    hmax (up Y Y' s (u - bit q)) = hmax (u - bit q) + s

/-- **Named input.** At a bottom E, local precision q ≥ h(E)+1 gives
h(E − b_q) ≥ 2q+1; a bottom is a limit. -/
structure BottomPrice (E : ℚ) : Prop where
  limit : Limit E
  price : ∀ q, hmax E < q → 2*q + 1 ≤ hmax (E - bit q)

/-- **Named input: Transport.** A visit at the
witness B of precision at least m'+L with L ≥ ν+1 reaches Y' with precision at least s'+L.
The last clause (precision does not drop on the way) gives K' ≥ K₁. -/
structure Transport (B Y' : ℚ) (m' s' ν : ℕ) : Prop where
  reach : ∀ n L, ν + 1 ≤ L → m' + L ≤ hmax B + 1 + n →
    ∃ d m, CellTrace (Y' + 1) (cellR B n) d (cellR Y' m) ∧
      s' + L ≤ hmax Y' + 1 + m ∧ hmax B + 1 + n ≤ hmax Y' + 1 + m

/-- **Building `MarkLift` from projection and the strict lift.** The
projection data of `S3Project` (`N − a = (b+1−x)/2^s`, `Y = (a+N)/2`, `x = T^s a`) and the
strict lift of the midpoint (`InteriorPrefix Y s ((x+b+1)/2)`, as in `S3Core`'s
`midpoint_rank`) give `orbit_Y`, `base`, `top`, `deep` and `fY'` through the `price`. Only
the three lifting fields on the window (x, Y'] remain as inputs. -/
theorem MarkLift.of_projection {P a b x N Y : ℚ} {s : ℕ} (ih : IH P) (YP : Y < P)
    (fY : IsFusible Y) (hY : Y = (a + N) / 2) (hN : N - a = (b + 1 - x) / 2^s)
    (liftY : InteriorPrefix Y s ((x + b + 1) / 2)) (orbit_a : T^[s] a = x)
    (fx : IsFusible x) (fb : IsFusible b) (leg : |x - b| < 1)
    (limit : ∀ u, x < u → u ≤ (x + b + 1) / 2 → Limit u →
      Limit (up Y ((x + b + 1) / 2) s u))
    (height : ∀ u, x < u → u ≤ (x + b + 1) / 2 → Limit u →
      hmax (up Y ((x + b + 1) / 2) s u) = hmax u + s)
    (depart : ∀ u q, x < u → u ≤ (x + b + 1) / 2 → Limit u → hmax u < q → hmax x < q →
      hmax (up Y ((x + b + 1) / 2) s (u - bit q)) = hmax (u - bit q) + s) :
    MarkLift a x Y ((x + b + 1) / 2) s := by
  obtain ⟨fY', _, hh⟩ := StrictCharts.price liftY ih fY YP
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax fb) leg
  have deep := le_hmax tree
  have mx := le_max_left (hmax x) (hmax b)
  have e : ((x + b + 1) / 2 - x) / 2^s = (N - a) / 2 := by rw [hN]; ring
  refine ⟨orbit_a, (StrictCharts.trace_two liftY).at_end, ?_, by omega, by omega,
    fY, fY', limit, height, depart⟩
  unfold up
  rw [e, hY]
  ring

/-! ## Marks priced from the list grid

A lifted mark is only claimed to keep its price at precisions where the landing stays in the
lifted window. The walks only depart at such precisions, so this weaker predicate suffices.
The three lemmas below are the `depart`, `tail_walk` and `list_walk` for it. -/

/-- Limit, aligned at K, and every departure at a precision p ≥ K gains at least g. -/
def HighMark (x : ℚ) (K g : ℕ) : Prop :=
  Limit x ∧ EnxLimit.Grid x K ∧ ∀ p, K ≤ p → hmax x < p → p + g ≤ hmax (x - bit p) + 1

theorem HighMark.of_mark {x : ℚ} {K g : ℕ} (m : Mark x K g) : HighMark x K g :=
  ⟨m.1, m.2.1, fun p _ hp => (m.2.2 p hp).ge⟩

theorem HighMark.to_grid {x y : ℚ} {K g : ℕ} (mx : HighMark x K g) (fy : IsFusible y)
    (gy : EnxLimit.Grid y K) (lt : y < x) : WalkBound x y K 1 g := by
  intro n cap
  obtain ⟨lx, _, price⟩ := mx
  obtain ⟨p, hp⟩ : ∃ p, p = hmax x + 1 + n := ⟨_, rfl⟩
  have gx : EnxLimit.Grid x p := Splits.gridF lx.1 (by omega)
  have f := limit_sub_grid lx.1 lx.2.1 lx.2.2 gx
  have gap : y + bit p ≤ x := gStep (gUp gy (by omega)) gx lt
  have le : y ≤ x - bit p := by linarith
  have gain := price p (by omega) (by omega)
  change IsFusible (x - bit p) at f
  obtain ⟨d, m, trace, prec, _⟩ := grid_visit_trace fy f fy.nonneg le 0 K gy (by omega)
  have step : T (cellR x n) = cellR (x - bit p) 0 := by
    rw [T_cellR lx.1, hp]
    unfold cellR bit gapOf
    ring
  have start : y + 1 ≤ cellR x n := by
    have h := div_le_self (gapOf_pos x).le
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
    unfold cellR
    linarith
  exact ⟨d + 1, m, .step start (by rw [step]; exact trace), by omega, by omega⟩

theorem high_tail_walk {z y : ℚ} {r K g : ℕ} (fy : IsFusible y) (gy : EnxLimit.Grid y K)
    (clear : y < z - bit r) (marks : ∀ q, r ≤ q → q ≤ K → HighMark (z - bit q) K g)
    (k : ℕ) (lo : r ≤ k) (hi : k ≤ K) :
    WalkBound (z - bit k) y K (k - r + 1) ((k - r + 1) * g) := by
  induction k, lo using Nat.le_induction with
  | base =>
    simpa using (marks r le_rfl hi).to_grid fy gy clear
  | succ k rk rec =>
    have mk := marks k rk (by omega)
    have before : z - bit k < z - bit (k + 1) :=
      sub_lt_sub_left (Theorem6.bit_lt (Nat.lt_succ_self k)) z
    have step := (marks (k+1) (by omega) hi).to_grid mk.1.1 mk.2.1 before
    have rest := rec (by omega)
    have bound : y ≤ z - bit k := by linarith [Theorem6.bit_le rk]
    apply (step.trans rest bound).weaken
    · omega
    · rw [show k+1-r+1 = k-r+1+1 by omega, Nat.succ_mul]
      omega

theorem high_list_walk {z y : ℚ} {r K g h : ℕ} (fy : IsFusible y) (gy : EnxLimit.Grid y K)
    (clear : y < z - bit r) (cap : r ≤ K) (head : HighMark z K h)
    (marks : ∀ q, r ≤ q → q ≤ K → HighMark (z - bit q) K g) :
    WalkBound z y K (1 + (K-r+1)) (h + (K-r+1)*g) := by
  have top := marks K cap le_rfl
  have step := head.to_grid top.1.1 top.2.1 (sub_lt_self _ (bit_pos K))
  exact step.trans (high_tail_walk fy gy clear marks K cap le_rfl)
    (by linarith [Theorem6.bit_le cap])

/-! ## Lifting marks -/

theorem MarkLift.mark {a x Y Y' u : ℚ} {s G g : ℕ} (L : MarkLift a x Y Y' s)
    (xu : x < u) (uY : u ≤ Y') (gY' : hmax Y' ≤ G) (mu : Mark u G g) :
    HighMark (up Y Y' s u) (G + s) g := by
  have deep := L.deep
  refine ⟨L.limit u xu uY mu.1, ?_, ?_⟩
  · exact grid_up (Splits.gridF L.fY (by rw [L.top]; omega)) (Splits.gridF L.fY' gY') mu.2.1
  intro p Kp hp
  rw [L.height u xu uY mu.1] at hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + s := ⟨p - s, by omega⟩
  rw [← up_sub, L.depart u q xu uY mu.1 (by omega) (by omega)]
  have := mu.2.2 q (by omega)
  omega

/-- A family of image marks below z lifts to the family below `up z`, indices shifted by s. -/
theorem MarkLift.family {a x Y Y' z : ℚ} {s r G g : ℕ} (L : MarkLift a x Y Y' s)
    (xr : x < z - bit r) (zY : z ≤ Y') (gY' : hmax Y' ≤ G)
    (marks : ∀ q, r ≤ q → q ≤ G → Mark (z - bit q) G g) :
    ∀ q, r + s ≤ q → q ≤ G + s → HighMark (up Y Y' s z - bit q) (G + s) g := by
  intro q lo hi
  obtain ⟨p, rfl⟩ : ∃ p, q = p + s := ⟨q - s, by omega⟩
  rw [← up_sub]
  have rp : r ≤ p := by omega
  refine L.mark (lt_of_lt_of_le xr ?_) (by linarith [bit_pos p]) gY' (marks p rp (by omega))
  linarith [bit_le rp]

/-- Lifted points above x stay above a, hence above the whole run of a limit a. -/
theorem MarkLift.run_below {a x Y Y' u : ℚ} {s : ℕ} (L : MarkLift a x Y Y' s) (la : Limit a)
    (xu : x < u) (uY : u ≤ Y') (lu : Limit u) (j : ℕ) : S^[j] a < up Y Y' s u := by
  have lt : a < up Y Y' s u := by rw [← L.base]; exact up_lt xu
  exact (run_facts la.1 j).2.2.2 _ (L.limit u xu uY lu) lt

/-! ## Entering a list from the visit at Y -/

theorem enter {Y z y : ℚ} {G steps gain : ℕ} (fY : IsFusible Y) (n : ℕ)
    (fz : IsFusible z) (gz : EnxLimit.Grid z G) (zY : z ≤ Y)
    (cap : G ≤ hmax Y + 1 + n) (yz : y ≤ z) (list : WalkBound z y G steps gain) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      hmax Y + 1 + n + gain ≤ hmax y + 1 + m := by
  obtain ⟨d, m, visit, prec, _⟩ := grid_visit_trace fz fY fz.nonneg zY n G gz (by omega)
  obtain ⟨e, m', rest, _, gain'⟩ := list m (by omega)
  exact ⟨d + e, m', (visit.lower (by linarith)).append rest, by omega⟩

/-! ## Bottom marks (b > 1) -/

/-- A visit at Y of precision Q, one aligned limit E ≤ Y whose departures at precision p
land at height ≥ 2p+1−σ, then a grid visit to y below E: final precision ≥ 2Q+2−σ. -/
theorem bottom_walk {Y E y : ℚ} {G σ : ℕ} (fY : IsFusible Y) (n : ℕ) (lE : Limit E)
    (price : ∀ p, G ≤ p → hmax E < p → 2*p + 1 ≤ hmax (E - bit p) + σ)
    (gE : EnxLimit.Grid E G) (EY : E ≤ Y) (cap : G ≤ hmax Y + 1 + n)
    (fy : IsFusible y) (gy : EnxLimit.Grid y G) (yE : y < E) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax y + 1 + m + σ := by
  obtain ⟨d, m, visit, prec, _⟩ := grid_visit_trace lE.1 fY lE.2.1.le EY n G gE (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = hmax E + m + 1 := ⟨_, rfl⟩
  have gx : EnxLimit.Grid E p := Splits.gridF lE.1 (by omega)
  have f := limit_sub_grid lE.1 lE.2.1 lE.2.2 gx
  have high : p ≤ hmax (E - bit p) := by subst hp; exact sub_grid_unit_height lE.1 m f
  have gap : y + bit p ≤ E := gStep (gUp gy (by omega)) gx yE
  have gain := price p (by omega) (by omega)
  change IsFusible (E - bit p) at f
  obtain ⟨e, k, trace, prec2, _⟩ :=
    grid_visit_trace fy f fy.nonneg (by linarith) 0 G gy (by omega)
  have step : T (cellR E m) = cellR (E - bit p) 0 := by
    rw [T_cellR lE.1, hp]
    unfold cellR bit gapOf
    ring
  have start : y + 1 ≤ cellR E m := by
    have h := div_le_self (gapOf_pos E).le
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^m)
    unfold cellR
    linarith
  refine ⟨d + (e + 1), k,
    (visit.lower (by linarith)).append (.step start (by rw [step]; exact trace)), ?_⟩
  omega

/-- The bottom price at E = 2 (singleton price): h(2 − b_q) = 2q+2. -/
theorem two_price : BottomPrice 2 := by
  refine ⟨?_, ?_⟩
  · convert Theorem6.add_one_limit (Theorem6.integer_fusible 1) using 1 <;> norm_num
  · intro q hq
    have pos : 0 < q := by omega
    have w : Digits [q] := by simp [Digits, Ordered, pos]
    have law := Theorem6.level_one_height w
    have fp := law.1.mpr (by simp only [List.length_singleton]; omega)
    rw [show (2:ℚ) - bit q = Point 1 [q] by norm_num [Point], law.2.2 fp]
    first
    | (show 2 * q + 1 ≤ 2 * q + 2; omega)
    | simp

theorem two_grid (G : ℕ) : EnxLimit.Grid (2:ℚ) G := by
  simpa only [one_add_one_eq_two] using gAdd (gOne G) (gOne G)

/-- The lifted bottom: price shifted by s, alignment shifted by s. -/
theorem MarkLift.bottom {a x Y Y' E : ℚ} {s G : ℕ} (L : MarkLift a x Y Y' s)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y') (gY' : hmax Y' ≤ G)
    (gE : EnxLimit.Grid E G) :
    Limit (up Y Y' s E) ∧ EnxLimit.Grid (up Y Y' s E) (G + s) ∧
      ∀ p, G + s ≤ p → hmax (up Y Y' s E) < p →
        2*p + 1 ≤ hmax (up Y Y' s E - bit p) + s := by
  have deep := L.deep
  refine ⟨L.limit E xE EY bp.limit,
    grid_up (Splits.gridF L.fY (by rw [L.top]; omega)) (Splits.gridF L.fY' gY') gE, ?_⟩
  intro p Kp hp
  rw [L.height E xE EY bp.limit] at hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + s := ⟨p - s, by omega⟩
  rw [← up_sub, L.depart E q xE EY bp.limit (by omega) (by omega)]
  have := bp.price q (by omega)
  omega

/-- **Amplification through a bottom (b > 1).** From the cell over Y at
precision K, reach any y below the lifted bottom (in particular a or a run point of a)
with precision at least 2K − s + 2. -/
theorem lifted_bottom_walk {a x Y Y' E y : ℚ} {s n : ℕ} (L : MarkLift a x Y Y' s)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (fy : IsFusible y) (gy : EnxLimit.Grid y (hmax Y + 1 + n)) (yE : y < up Y Y' s E) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax y + 1 + m + s := by
  obtain ⟨lE, gEl, price⟩ := L.bottom bp xE EY (by omega) gE
  have eq : hmax Y' + 1 + n + s = hmax Y + 1 + n := by rw [L.top]; omega
  rw [eq] at gEl
  exact bottom_walk L.fY n lE (fun p hp => price p (by omega)) gEl (up_le EY) le_rfl fy gy yE

theorem amplify_bottom {a x Y Y' E : ℚ} {s n : ℕ} (L : MarkLift a x Y Y' s) (la : Limit a)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax Y + 1 + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR Y n) d (cellR (S^[j] a) m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s :=
  lifted_bottom_walk L bp xE EY gE (run_facts la.1 j).1 grid
    (L.run_below la xE EY bp.limit j)

/-- The case x < 2 of b > 1: the bottom is 2 (x ≥ 15/8, b ≥ 5/4). -/
theorem amplify_two {a b x Y : ℚ} {s n : ℕ} (L : MarkLift a x Y ((x+b+1)/2) s)
    (la : Limit a) (lo : 15/8 ≤ x) (hi : x < 2) (hb : 5/4 ≤ b)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax Y + 1 + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR Y n) d (cellR (S^[j] a) m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s :=
  amplify_bottom L la two_price hi (by linarith) (two_grid _) j grid

/-! ## Unit marks (b = 1), table -/

/-- Height facts in the last coordinates for b = 1. -/
theorem unit_column {x : ℚ} (fx : IsFusible x) (lo : 15/8 ≤ x) (hi : x < 2) :
    ∃ i, 3 ≤ i ∧ bit i ≤ 2 - x ∧ 2 - x < 2 * bit i ∧ 2*i + 1 ≤ hmax x ∧
      IsFusible ((x+2)/2) ∧ 2*i + 3 ≤ hmax ((x+2)/2) := by
  obtain ⟨i, pos, l, u, h⟩ := height_band fx (by linarith) hi
  have leg : |x - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax R2.one_fus) leg
  rw [show (x + 1 + 1) / 2 = (x + 2) / 2 by ring] at tree
  obtain ⟨j, _, jl, _, hj⟩ := height_band tree.isFusible (by linarith) (by linarith)
  have three : 3 ≤ i := by
    by_contra! bad
    have h4 : (1:ℚ)/4 ≤ bit i := by
      have := bit_le (show i ≤ 2 by omega)
      have e : bit 2 = 1/4 := by norm_num [bit]
      rwa [e] at this
    generalize bit i = c at h4 l
    linarith
  have lt : i < j := by
    by_contra! bad
    have := bit_le bad
    generalize bit i = c at this l u
    generalize bit j = c' at this jl
    linarith
  exact ⟨i, three, l, u, h, tree.isFusible, by omega⟩

theorem wide_ext {i q K : ℕ} (two : 2 ≤ i) (lt : i + 3 < q) (cap : q ≤ K) :
    Mark (2 - bit i - bit (i+3) - bit q) K (i-1) := by
  have w : Digits [i, i+3, q] := by simp [Digits, Ordered] <;> omega
  rw [show 2 - bit i - bit (i+3) - bit q = Point 1 [i, i+3, q] by norm_num [Point] <;> ring]
  exact digit_mark w (by simp only [List.length_cons, List.length_nil] <;> omega) cap
    (by simp only [List.length_cons, List.length_nil] <;> omega)

theorem narrow_head {i K : ℕ} (pos : 0 < i) (cap : i + 4 ≤ K) :
    Mark (2 - bit (i+1) - bit (i+2) - bit (i+4)) K i := by
  have w : Digits [i+1, i+2, i+4] := by simp [Digits, Ordered] <;> omega
  rw [show 2 - bit (i+1) - bit (i+2) - bit (i+4) = Point 1 [i+1, i+2, i+4] by
    norm_num [Point] <;> ring]
  exact digit_mark w (by simp only [List.length_cons, List.length_nil] <;> omega) cap
    (by simp only [List.length_cons, List.length_nil] <;> omega)

theorem narrow_ext {i q K : ℕ} (two : 2 ≤ i) (lt : i + 4 < q) (cap : q ≤ K) :
    Mark (2 - bit (i+1) - bit (i+2) - bit (i+4) - bit q) K (i-1) := by
  have w : Digits [i+1, i+2, i+4, q] := by simp [Digits, Ordered] <;> omega
  rw [show 2 - bit (i+1) - bit (i+2) - bit (i+4) - bit q = Point 1 [i+1, i+2, i+4, q] by
    norm_num [Point] <;> ring]
  exact digit_mark w (by simp only [List.length_cons, List.length_nil] <;> omega) cap
    (by simp only [List.length_cons, List.length_nil] <;> omega)

theorem narrow_double {i K : ℕ} (three : 3 ≤ i) (cap : i + 7 ≤ K) :
    Mark (2 - bit (i+1) - bit (i+2) - bit (i+4) - bit (i+6) - bit (i+7)) K (i-2) := by
  have w : Digits [i+1, i+2, i+4, i+6, i+7] := by simp [Digits, Ordered] <;> omega
  rw [show 2 - bit (i+1) - bit (i+2) - bit (i+4) - bit (i+6) - bit (i+7) =
    Point 1 [i+1, i+2, i+4, i+6, i+7] by norm_num [Point] <;> ring]
  exact digit_mark w (by simp only [List.length_cons, List.length_nil] <;> omega) cap
    (by simp only [List.length_cons, List.length_nil] <;> omega)

/-- Gains of the three lists, in the grid G = Q − 1 of the image marks. -/
theorem wide_sum {i G : ℕ} (four : 4 ≤ i) (cap : 2*i + 3 ≤ G) :
    G + 3 ≤ i + (G - (i+4) + 1) * (i-1) := by
  have h := Nat.mul_le_mul_left (G - (i+4) + 1) (show 3 ≤ i - 1 by omega)
  omega

theorem narrow_sum {i G : ℕ} (four : 4 ≤ i) (cap : 2*i + 3 ≤ G) :
    G + 3 ≤ i + (G - (i+6) + 1) * (i-1) + (i-2) + (i-1) := by
  have h := Nat.mul_le_mul_left (G - (i+6) + 1) (show 3 ≤ i - 1 by omega)
  omega

theorem unit_sum {G : ℕ} (cap : 9 ≤ G) : G + 3 ≤ (3+1) + (G - (3+3) + 1) * 3 := by
  omega


/-- Enter a lifted list at its head from the cell over Y and finish with the count. -/
theorem finish {a x Y Y' z y : ℚ} {s n G h steps gain : ℕ} (L : MarkLift a x Y Y' s)
    (xz : x < z) (zY : z ≤ Y') (gG : hmax Y' ≤ G) (eqG : G + s = hmax Y + n)
    (head : Mark z G h) (yz : y ≤ up Y Y' s z)
    (w : WalkBound (up Y Y' s z) y (G + s) steps gain) (big : G + 3 ≤ gain) :
    ∃ d m, CellTrace (y + 1) (cellR Y n) d (cellR y m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax y + 1 + m + s := by
  have mz := L.mark xz zY gG head
  obtain ⟨d, m, tr, pr⟩ := enter L.fY n mz.1.1 mz.2.1 (up_le zY) (by omega) yz w
  exact ⟨d, m, tr, by omega⟩

/-- **Amplification at b = 1.** In the last coordinates
15/8 ≤ x < 2 and Y' = (x+2)/2. From the cell over Y at precision K = h(Y)+1+n, every run
point of the limit a aligned at K − 1 is reached with precision at least 2K − s + 2. The marks
are the lists, with c = b_i ≤ δ = 2 − x < 2c: 9c/8 and its one-bit extensions
(i ≥ 4, δ ≥ 3c/2); 13c/16, its one-bit extensions and the extension by both i+6, i+7
(i ≥ 4, δ < 3c/2); 3c/4 and its one-bit extensions (i = 3). -/
theorem amplify_unit {a x Y : ℚ} {s n : ℕ} (L : MarkLift a x Y ((x+2)/2) s) (la : Limit a)
    (fx : IsFusible x) (lo : 15/8 ≤ x) (hi : x < 2)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax Y + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR Y n) d (cellR (S^[j] a) m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s := by
  obtain ⟨i, three, l, u, _, _, hY'⟩ := unit_column fx lo hi
  set Y' := (x+2)/2 with hY'def
  set G := hmax Y' + n with hG
  have top := L.top
  have eqG : G + s = hmax Y + n := by omega
  have cap : 2*i + 3 ≤ G := by omega
  have gG : hmax Y' ≤ G := by omega
  have fy := (run_facts la.1 j).1
  rw [← eqG] at grid
  have b1 : bit (i+1) = bit i / 2 := by rw [bit_add i 1]; norm_num
  have b2 : bit (i+2) = bit i / 4 := by rw [bit_add i 2]; norm_num
  have b3 : bit (i+3) = bit i / 8 := by rw [bit_add i 3]; norm_num
  have b4 : bit (i+4) = bit i / 16 := by rw [bit_add i 4]; norm_num
  have b5 : bit (i+5) = bit i / 32 := by rw [bit_add i 5]; norm_num
  have b6 : bit (i+6) = bit i / 64 := by rw [bit_add i 6]; norm_num
  have b7 : bit (i+7) = bit i / 128 := by rw [bit_add i 7]; norm_num
  have bp := bit_pos i
  rcases Nat.lt_or_ge i 4 with small | four
  · -- i = 3: 3c/4 alone and with one bit from 6 through Q−1
    have hi3 : i = 3 := by omega
    have c3 : bit i = 1/8 := by rw [hi3]; norm_num [bit]
    have head := pair_mark (i := i+1) (q := i+2) (K := G) (by omega) (by omega) (by omega)
    have marks : ∀ q, i+3 ≤ q → q ≤ G → Mark (2 - bit (i+1) - bit (i+2) - bit q) G i :=
      fun q lo' hi' => triple_mark (by omega) (by omega) hi'
    have xr : x < 2 - bit (i+1) - bit (i+2) - bit (i+3) := by linarith
    have zY : 2 - bit (i+1) - bit (i+2) ≤ Y' := by linarith
    have clear : S^[j] a < up Y Y' s (2 - bit (i+1) - bit (i+2)) - bit (i+3+s) := by
      rw [← up_sub]
      exact L.run_below la xr (by linarith [bit_pos (i+3)]) (marks (i+3) le_rfl (by omega)).1 j
    have w := high_list_walk fy grid clear (by omega)
      (L.mark (by linarith [bit_pos (i+3)]) zY gG head) (L.family xr zY gG marks)
    rw [show G + s - (i+3+s) + 1 = G - (i+3) + 1 by omega] at w
    have big : G + 3 ≤ i + 1 + (G - (i+3) + 1) * i := by subst hi3; omega
    exact finish L (by linarith [bit_pos (i+3)]) zY gG eqG head
      (by linarith [bit_pos (i+3+s)]) w big
  rcases le_or_gt (3 * bit i / 2) (2 - x) with wide | narrow
  · -- i ≥ 4, δ ≥ 3c/2: 9c/8 alone and with one bit from i+4 through Q−1
    have head := pair_mark (i := i) (q := i+3) (K := G) (by omega) (by omega) (by omega)
    have marks : ∀ q, i+4 ≤ q → q ≤ G → Mark (2 - bit i - bit (i+3) - bit q) G (i-1) :=
      fun q lo' hi' => wide_ext (by omega) (by omega) hi'
    have xr : x < 2 - bit i - bit (i+3) - bit (i+4) := by linarith
    have zY : 2 - bit i - bit (i+3) ≤ Y' := by linarith
    have clear : S^[j] a < up Y Y' s (2 - bit i - bit (i+3)) - bit (i+4+s) := by
      rw [← up_sub]
      exact L.run_below la xr (by linarith [bit_pos (i+4)]) (marks (i+4) le_rfl (by omega)).1 j
    have w := high_list_walk fy grid clear (by omega)
      (L.mark (by linarith [bit_pos (i+4)]) zY gG head) (L.family xr zY gG marks)
    rw [show G + s - (i+4+s) + 1 = G - (i+4) + 1 by omega] at w
    exact finish L (by linarith [bit_pos (i+4)]) zY gG eqG head
      (by linarith [bit_pos (i+4+s)]) w (wide_sum four cap)
  · -- i ≥ 4, δ < 3c/2: 13c/16, one bit from i+5, and both bits i+6, i+7 once
    have head := narrow_head (i := i) (K := G) (by omega) (by omega)
    have marks : ∀ q, i+5 ≤ q → q ≤ G →
        Mark (2 - bit (i+1) - bit (i+2) - bit (i+4) - bit q) G (i-1) :=
      fun q lo' hi' => narrow_ext (by omega) (by omega) hi'
    have dbl := narrow_double (i := i) (K := G) (by omega) (by omega)
    have xr : x < 2 - bit (i+1) - bit (i+2) - bit (i+4) - bit (i+5) := by linarith
    have zY : 2 - bit (i+1) - bit (i+2) - bit (i+4) ≤ Y' := by linarith
    have fam := L.family xr zY gG marks
    have mz := L.mark (by linarith [bit_pos (i+5)]) zY gG head
    have md := L.mark (by linarith) (by linarith) gG dbl
    rw [up_sub, up_sub] at md
    have e6 : bit (i+6+s) = bit (i+5+s) / 2 := by
      rw [show i+6+s = (i+5+s)+1 by omega, bit_succ]
    have e7 : bit (i+7+s) = bit (i+5+s) / 4 := by
      rw [show i+7+s = (i+5+s)+2 by omega, bit_add (i+5+s) 2]; norm_num
    have top' := fam (G+s) (by omega) le_rfl
    have five := fam (i+5+s) le_rfl (by omega)
    have clear : S^[j] a <
        up Y Y' s (2 - bit (i+1) - bit (i+2) - bit (i+4)) - bit (i+5+s) := by
      rw [← up_sub]
      exact L.run_below la xr (by linarith [bit_pos (i+5)]) (marks (i+5) le_rfl (by omega)).1 j
    have w₁ := mz.to_grid top'.1.1 top'.2.1 (sub_lt_self _ (bit_pos _))
    have w₂ := high_tail_walk (z := up Y Y' s (2 - bit (i+1) - bit (i+2) - bit (i+4)))
      (r := i+6+s) md.1.1 md.2.1 (by linarith [bit_pos (i+7+s)])
      (fun q lo' hi' => fam q (by omega) hi') (G+s) (by omega) le_rfl
    have w₃ := md.to_grid five.1.1 five.2.1 (by linarith [bit_pos (i+5+s)])
    have w₄ := five.to_grid fy grid clear
    have le12 := bit_le (show i+6+s ≤ G+s by omega)
    have w := ((w₁.trans w₂ (by linarith [bit_pos (i+7+s)])).trans w₃
      (by linarith [bit_pos (i+5+s)])).trans w₄ clear.le
    rw [show G + s - (i+6+s) + 1 = G - (i+6) + 1 by omega] at w
    exact finish L (by linarith [bit_pos (i+5)]) zY gG eqG head
      (by linarith [bit_pos (i+5+s)]) w (narrow_sum four cap)

/-- **Amplification.** For a limit core a (≥ 2 upstream) and a limit b with
lag s and image midpoint Y' = (x+b+1)/2: from the cell over Y at precision K = h(Y)+1+n, any
run point S^[j] a aligned at K − 1 is reached with precision at least 2K − s + 2, i.e. a gain
of at least K − s + 2, collected at marks strictly above the whole run of a. Inputs: the
lift, 15/8 ≤ x (and x < 2 when b = 1) from (10), b = 1 or b ≥ 5/4, and, for b > 1 and x ≥ 2,
the next chart edge at x as an aligned bottom with its price. -/
theorem amplify {a b x Y : ℚ} {s n : ℕ} (L : MarkLift a x Y ((x+b+1)/2) s) (la : Limit a)
    (fx : IsFusible x) (lo : 15/8 ≤ x) (core : b = 1 ∨ 5/4 ≤ b) (unit : b = 1 → x < 2)
    (edge : 5/4 ≤ b → 2 ≤ x → ∃ E, BottomPrice E ∧ x < E ∧ E ≤ (x+b+1)/2 ∧
      EnxLimit.Grid E (hmax ((x+b+1)/2) + 1 + n))
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax Y + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR Y n) d (cellR (S^[j] a) m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s := by
  rcases core with rfl | hb
  · rw [show (x + 1 + 1)/2 = (x+2)/2 by ring] at L
    exact amplify_unit L la fx lo (unit rfl) j grid
  · have grid' := gUp grid (by omega : hmax Y + n ≤ hmax Y + 1 + n)
    rcases lt_or_ge x 2 with hx | hx
    · exact amplify_two L la lo hx hb j grid'
    · obtain ⟨E, bp, xE, EY, gE⟩ := edge hb hx
      exact amplify_bottom L la bp xE EY gE j grid'

/-! ## Reset margins -/

/-- **Reset of the larger core.** After amplifying to a at
K₁ ≥ 2K − s + 2, transport from the witness a on grid m_A with L' = K₁ − m_A reaches the new
midpoint Y' with K' ≥ K₁ and K' − s' ≥ (K − s) + (K − m_A) + 2, provided L' ≥ ν(b) + 1. The
witness facts (N(b,a') ≤ a, I = 0, a rounds to a witness ≥ 2 on the common grid
m_A) are what instantiate `Transport a Y' m_A s' ν`. -/
theorem reset_larger {a Y Y' : ℚ} {s n mA s' ν d₁ m₁ : ℕ}
    (amp : CellTrace (a + 1) (cellR Y n) d₁ (cellR a m₁))
    (gain : 2*(hmax Y + 1 + n) + 2 ≤ hmax a + 1 + m₁ + s)
    (tr : Transport a Y' mA s' ν) (below : Y' ≤ a)
    (sK : s ≤ hmax Y + 1 + n) (mK : mA ≤ hmax Y + 1 + n)
    (guard : ν + 1 + mA + s ≤ 2*(hmax Y + 1 + n) + 2) :
    ∃ d m, CellTrace (Y' + 1) (cellR Y n) d (cellR Y' m) ∧
      hmax a + 1 + m₁ ≤ hmax Y' + 1 + m ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax Y' + 1 + m + s ∧
      (hmax Y + 1 + n - s) + (hmax Y + 1 + n - mA) + 2 + s' ≤ hmax Y' + 1 + m := by
  obtain ⟨d, m, tr', prec, mono⟩ := tr.reach m₁ (hmax a + 1 + m₁ - mA) (by omega) (by omega)
  exact ⟨d₁ + d, m, (amp.lower (by linarith)).append tr', mono, by omega, by omega⟩

/-- **Reset of the smaller core with a larger lag.** The next edge E at
x is a bottom of the image with x < E ≤ Y'; its lift is aligned at K and the new midpoint lies
strictly below the lift. The departure from the lifted edge gives K' ≥ 2K − s + 2, and with
s' ≤ h(a) ≤ K − 2 this is K' − s' ≥ K − s + 4. -/
theorem reset_smaller {a x Y Y' E Ynew : ℚ} {s n s' : ℕ} (L : MarkLift a x Y Y' s)
    (bp : BottomPrice E) (xE : x < E) (EY : E ≤ Y')
    (gE : EnxLimit.Grid E (hmax Y' + 1 + n))
    (fnew : IsFusible Ynew) (gnew : EnxLimit.Grid Ynew (hmax Y + 1 + n))
    (below : Ynew < up Y Y' s E)
    (sK : s ≤ hmax Y + 1 + n) (lag : s' + 2 ≤ hmax Y + 1 + n) :
    ∃ d m, CellTrace (Ynew + 1) (cellR Y n) d (cellR Ynew m) ∧
      2*(hmax Y + 1 + n) + 2 ≤ hmax Ynew + 1 + m + s ∧
      (hmax Y + 1 + n - s) + 4 + s' ≤ hmax Ynew + 1 + m := by
  obtain ⟨d, m, tr, pr⟩ := lifted_bottom_walk L bp xE EY gE fnew gnew below
  exact ⟨d, m, tr, pr, by omega⟩

/-- **Order crossing.** Each core moves by at most 1/4 and the order
flips; then both lags are zero and both midpoints are legal fusions. -/
theorem crossing {a b a' b' : ℚ} (fa : IsFusible a) (fb : IsFusible b)
    (fa' : IsFusible a') (fb' : IsFusible b') (ba : b ≤ a) (cross : a' < b')
    (ma : |a' - a| ≤ 1/4) (mb : |b' - b| ≤ 1/4) :
    a < b + 1 ∧ b' < a' + 1 ∧ IsFusible ((a + b + 1)/2) ∧ IsFusible ((b' + a' + 1)/2) := by
  rw [abs_le] at ma mb
  obtain ⟨ma1, ma2⟩ := ma
  obtain ⟨mb1, mb2⟩ := mb
  have h1 : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |b' - a'| < 1 := by rw [abs_lt]; constructor <;> linarith
  exact ⟨by linarith, by linarith, IsFusible.fuse a b fa fb h1, IsFusible.fuse b' a' fb' fa' h2⟩

/-- **Fixed lag.** With N − a = 2^(−s)(b+1−x) from (10), a shift of
the larger argument with N fixed moves Y by half; a shift of the smaller with s and x fixed
moves Y by 2^(−(s+1)) of it. -/
theorem shift_larger (a N Δ : ℚ) : (a + Δ + N)/2 = (a + N)/2 + Δ/2 := by ring

theorem shift_smaller (a b x Δ : ℚ) (s : ℕ) :
    (a + (a + (b + Δ + 1 - x)/2^s))/2 = (a + (a + (b + 1 - x)/2^s))/2 + Δ/2^(s+1) := by
  rw [pow_succ]
  field_simp
  ring

end

#print axioms up_sub
#print axioms grid_up
#print axioms MarkLift.of_projection
#print axioms MarkLift.mark
#print axioms MarkLift.family
#print axioms MarkLift.bottom
#print axioms enter
#print axioms bottom_walk
#print axioms two_price
#print axioms lifted_bottom_walk
#print axioms amplify_bottom
#print axioms amplify_two
#print axioms unit_column
#print axioms wide_sum
#print axioms narrow_sum
#print axioms finish
#print axioms amplify_unit
#print axioms amplify
#print axioms reset_larger
#print axioms reset_smaller
#print axioms crossing
#print axioms shift_larger
#print axioms shift_smaller

end FusibleNumber.TheoremC.HeightBridge.EB.S3Amplify
