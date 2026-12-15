module

public import Fusible.StrictChartRanks
public import Fusible.Walk6
public import Fusible.RankThreeAudit
public import Fusible.InfiniteRankRounding

@[expose] public section

/-!
# S3Core

Built on shared
strict-chart module (`StrictLag`, `InteriorPrefix`, `lag_exists`,
`lag_stage`, `lag_grid`, `lag_reduced_depth`, `lag_unique`, `rank_iff`).
No chart or lag object is defined here. The only new definitions are the
clock `clock k p i = k+1-p-[i>0]`, the record `CeilingCore` that
bundles a ceiling's lag with its core, and `Eligible`.

Everything is local: the statements use only `IH P`, a ceiling `A ≤ P`
and the local arms. No attainment and no original-parent assumption.

* Ceilings. The grid-k ceilings of the arms `V-u`, `X+u`
  are those of `V` and `U = X + bit l`, are infinite, lie in `[L, t]` for
  any grid-k cap `t` above both arms.
* Cores. Every occupied base `α ≥ 1` is `S^j a` for a unique
  limit `a ≥ 1`; the order of stages gives the order of cores.
* Clocks. A ceiling `A ≤ P` has its strict lag to
  `C(α,i)`; `α` is its exact stage, `α+1 ≤ A`, `α ≤ v`; with
  `m = clock k p i`: `ν(α) < m`, and `h(a)+j+1 ≤ m` when `j > 0`.
  Equality with `P` happens only at the translate `v+1`, of stage `v`.
* Ranks and eligible exceptions. Rank addition and strict
  transfer at a midpoint; a two-limit midpoint has rank two and its
  departure gains at least two places; for a limit `z`, no rank two iff
  `z = 1` or `z` is a run end `Z_run y` of a limit `y`, iff a departure
  gains exactly one place.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.S3Core
open GapA2 Cell EnxLimit Freeze StrictCharts
open FusibleNumber.Theorem6 (bit bit_pos bit_le)
noncomputable section

/-! ## Ceilings -/

/-- A grid-k ceiling of a point just below a grid-l point `y` (k ≤ l) is a
ceiling of `y` itself. -/
private theorem grid_ceiling {x y A : ℚ} {k l : ℕ} (kl : k ≤ l) (gy : EnxLimit.Grid y l)
    (lo : y - bit l < x) (hi : x ≤ y) (gA : EnxLimit.Grid A k) (xA : x ≤ A)
    (Ax : A < x + bit k) : y ≤ A ∧ A < y + bit k := by
  refine ⟨?_, by linarith⟩
  by_contra! lt
  have := gStep (gUp gA kl) gy lt
  change A + bit l ≤ y at this
  linarith

/-- A ceiling lies below every grid point above its argument. -/
private theorem grid_cap {x A t : ℚ} {k : ℕ} (gA : EnxLimit.Grid A k) (Ax : A < x + bit k)
    (gt : EnxLimit.Grid t k) (xt : x ≤ t) : A ≤ t := by
  by_contra! lt
  have := gStep gt gA lt
  change t + bit k ≤ A at this
  linarith

private theorem grid_bit (l : ℕ) : EnxLimit.Grid (bit l) l :=
  ⟨1, by change (1:ℚ) / 2 ^ l = ((1:ℤ):ℚ) / 2 ^ l; norm_num⟩

/-- **Ceilings.** Local arms `F = V-u`, `g = X+u` with `0<u<w=bit l`,
`V, X` on grid l, `V` and `U = X+w` infinite, `V, X ≥ L`. For `k ≤ l` the grid-k
ceilings `A` of `F` and `B` of `g` are the ceilings of `V` and `U`, are infinite,
are at least `L`, and lie below every grid-k cap `t` of both arms (the cap
`v+1`, or the grid-(M−2) cap in bottom, is a caller input). -/
theorem ceilings {V X u L t A B : ℚ} {k l : ℕ} (kl : k ≤ l)
    (gV : EnxLimit.Grid V l) (gX : EnxLimit.Grid X l) (u0 : 0 < u) (uw : u < bit l)
    (infV : InfiniteLeftRank V) (infU : InfiniteLeftRank (X + bit l))
    (VL : L ≤ V) (XL : L ≤ X)
    (gt : EnxLimit.Grid t k) (Ft : V - u ≤ t) (gt' : X + u ≤ t)
    (gA : EnxLimit.Grid A k) (FA : V - u ≤ A) (AF : A < V - u + bit k)
    (gB : EnxLimit.Grid B k) (gB1 : X + u ≤ B) (gB2 : B < X + u + bit k) :
    (V ≤ A ∧ A < V + bit k) ∧ (X + bit l ≤ B ∧ B < X + bit l + bit k) ∧
      InfiniteLeftRank A ∧ InfiniteLeftRank B ∧ L ≤ A ∧ L ≤ B ∧ A ≤ t ∧ B ≤ t := by
  have hA := grid_ceiling kl gV (by linarith) (by linarith) gA FA AF
  have gU : EnxLimit.Grid (X + bit l) l := gAdd gX (grid_bit l)
  have hB := grid_ceiling kl gU (by linarith) (by linarith) gB gB1 gB2
  have bl := bit_pos l
  exact ⟨hA, hB, infinite_rank_round_up_unconditional infV gA hA.1 hA.2,
    infinite_rank_round_up_unconditional infU gB hB.1 hB.2, by linarith [hA.1],
    by linarith [hB.1], grid_cap gA AF gt Ft, grid_cap gB gB2 gt gt'⟩

/-! ## Limit cores -/

theorem one_not_succ : ¬ IsSucc (1:ℚ) := by
  have h := (SE1.runlim_ns IsFusible.zero).2.2
  have e : (0:ℚ) + 2 * gapOf 0 = 1 := by rw [Splits.two_gap, hmax_zero]; norm_num
  rwa [e] at h

theorem sj_ge (a : ℚ) (j : ℕ) : a ≤ Splits.sj a j := by
  unfold Splits.sj
  have h2 : (2:ℚ) / 2 ^ j ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have : (0:ℚ) ≤ (2 - 2 / 2 ^ j) / 2 ^ (hmax a + 1) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- **Cores exist.** Successor removal from an occupied base
`α ≥ 1` terminates at a limit and cannot cross 1. -/
theorem core_exists {α : ℚ} (fα : IsFusible α) (one : 1 ≤ α) :
    ∃ a j, Limit a ∧ Splits.sj a j = α := by
  suffices h : ∀ x : {q : ℚ // IsFusible q}, 1 ≤ x.val →
      ∃ a j, Limit a ∧ Splits.sj a j = x.val from h ⟨α, fα⟩ one
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro one
    by_cases sx : IsSucc x.val
    · obtain ⟨p, fp, e⟩ := sx
      have pl : p < x.val := by rw [e]; linarith [gapOf_pos p]
      have p1 : 1 ≤ p := by
        by_contra! small
        have le1 : x.val ≤ 1 := by
          by_contra! big
          have e' : x.val = p + 1 / 2 ^ (hmax p + 1) := by rw [e]; rfl
          exact (succ_eq fp).2 1 R2.one_fus ⟨small, by rw [← e']; exact big⟩
        have x1 : x.val = 1 := le_antisymm le1 one
        exact one_not_succ (x1 ▸ ⟨p, fp, e⟩)
      obtain ⟨a, j, la, ea⟩ := rec ⟨p, fp⟩ pl p1
      exact ⟨a, j+1, la, by rw [RunWords.sj_succ la.1, ea]; exact e.symm⟩
    · exact ⟨x.val, 0, ⟨x.2, by linarith, sx⟩, RunWords.sj_zero _⟩

/-- **Cores are ordered with their stages.** -/
theorem core_le {a b : ℚ} {i j : ℕ} (la : Limit a) (lb : Limit b)
    (le : Splits.sj b j ≤ Splits.sj a i) : b ≤ a := by
  by_contra! ab
  have := Walk6.run_below_limit la.1 lb.1 lb.2.2 ab i
  linarith [sj_ge b j]

/-- **Cores are unique.** -/
theorem core_unique {a b : ℚ} {i j : ℕ} (la : Limit a) (lb : Limit b)
    (e : Splits.sj a i = Splits.sj b j) : a = b ∧ i = j := by
  have ab : a = b := le_antisymm (core_le lb la e.le) (core_le la lb e.ge)
  subst ab
  have h1 := (Splits.sj_fus la.1 i).2
  have h2 := (Splits.sj_fus la.1 j).2
  rw [e] at h1
  exact ⟨rfl, by omega⟩

/-! ## Strict lags and clocks -/

/-- The clock of a ceiling on grid k with `p` strict steps to `C(α,i)`. -/
def clock (k p i : ℕ) : ℕ := k + 1 - p - (if 0 < i then 1 else 0)

private theorem least_le {x : ℚ} {e m : ℕ} (le : LeastGrid x e) (g : EnxLimit.Grid x m) :
    e ≤ m := by
  by_contra! h
  exact le.2 m h g

private theorem least_unique {x : ℚ} {e m : ℕ} (a : LeastGrid x e) (b : LeastGrid x m) :
    e = m :=
  le_antisymm (least_le a b.1) (least_le b a.1)

theorem depth_le_height {x : ℚ} {e : ℕ} (fx : IsFusible x) (le : LeastGrid x e) :
    e ≤ hmax x :=
  least_le le (Splits.gridF fx le_rfl)

/-- A proper successor iterate `S^j a` has depth at least `h(a)+j`. -/
theorem run_depth {a : ℚ} {j e : ℕ} (fa : IsFusible a) (j0 : 0 < j)
    (le : LeastGrid (Splits.sj a j) e) : hmax a + j ≤ e := by
  by_contra! small
  have g : EnxLimit.Grid (Splits.sj a j) (hmax a + j - 1) := gUp le.1 (by omega)
  have ga : EnxLimit.Grid (a + 2 * gapOf a) (hmax a + j - 1) := by
    rw [Splits.two_gap]
    exact gAdd (Splits.gridF fa (by omega)) (gUp (grid_bit (hmax a)) (by omega))
  have d := gSub ga g
  rw [Splits.sj_c] at d
  have : a + 2 * gapOf a - (a + 2 * gapOf a - 1 / 2 ^ (hmax a + j)) =
      1 / 2 ^ ((hmax a + j - 1) + 1) := by
    rw [show hmax a + j - 1 + 1 = hmax a + j by omega]; ring
  rw [this] at d
  exact Splits.not_grid_half _ d

/-- The data of one ceiling: its strict lag to `C(α,i)`,
the core `a` with `α = S^j a`, the exact stage, and the clock bounds. -/
structure CeilingCore (P v A : ℚ) (k : ℕ) where
  p : ℕ
  stage : ℚ
  i : ℕ
  core : ℚ
  j : ℕ
  lag : StrictLag A p stage i
  limit : Limit core
  run : Splits.sj core j = stage
  exact_stage : ∀ b : OmegaBase, ExactOrderedOmegaDerivative b A ↔ stage = b.val
  above : stage + 1 ≤ A
  stage_le : stage ≤ v
  lag_le : p ≤ k
  depth : ∀ e, LeastGrid stage e → e < clock k p i
  run_clock : 0 < j → hmax core + j + 1 ≤ clock k p i

/-- **Ceiling core.** An infinite ceiling `A ≤ P` on grid k with
`A ≤ v+1`, under `IH P`, has a strict lag to `C(α,i)` whose base `α` is its
exact stage, a limit core `a ≥ 1` with `α = S^j a`, `α+1 ≤ A`, `α ≤ v`,
`ν(α) < m_A` and, for `j > 0`, `m_A ≥ h(a)+j+1`, where `m_A = clock k p i`. -/
theorem ceiling_core {P v A : ℚ} {k : ℕ} (ih : IH P) (AP : A ≤ P) (Av : A ≤ v + 1)
    (inf : InfiniteLeftRank A) (gA : EnxLimit.Grid A k) : Nonempty (CeilingCore P v A k) := by
  obtain ⟨p, α, i, w⟩ := lag_exists ih AP inf
  obtain ⟨a, j, la, ea⟩ := core_exists w.1 w.2.1
  have ex : ∀ b : OmegaBase, ExactOrderedOmegaDerivative b A ↔ α = b.val :=
    fun b => lag_stage w ih AP b
  let B : OmegaBase := ⟨α, w.1, w.2.1⟩
  have st : OrderedOmegaDerivative B A := ((ex B).mpr rfl).1
  have small : IH A := fun y fy lt => ih y fy (lt.trans_le AP)
  have above : α + 1 ≤ A := orderedOmegaDerivative_first B small st
  obtain ⟨k', lk⟩ := least_exists (inf 0)
  have kk : k' ≤ k := least_le lk gA
  obtain ⟨pk, _⟩ := lag_grid w lk
  have dep : ∀ e, LeastGrid α e → e < clock k p i := by
    intro e le
    rcases lag_reduced_depth w lk with ⟨i0, g0⟩ | ⟨ip, eq⟩
    · have := least_unique le g0
      unfold clock; split_ifs <;> omega
    · have := depth_le_height w.1 le
      unfold clock; split_ifs; omega
  refine ⟨⟨p, α, i, a, j, w, la, ea, ex, above, by linarith, pk.trans kk, dep, ?_⟩⟩
  intro j0
  obtain ⟨e, le⟩ := least_exists w.1
  have h1 := dep e le
  have h2 := run_depth la.1 j0 (by rw [ea]; exact le)
  omega

/-- **Ordered ceilings.** Ordering the stages `β ≤ α` orders the
cores `b ≤ a`, and when both ceilings are at least `L > v` each ceiling exceeds
both stages. -/
theorem ordered {P v A B L : ℚ} {k k' : ℕ} (cA : CeilingCore P v A k)
    (cB : CeilingCore P v B k') (order : cB.stage ≤ cA.stage) (vL : v < L)
    (AL : L ≤ A) (BL : L ≤ B) :
    cB.core ≤ cA.core ∧ cA.stage < A ∧ cA.stage < B ∧ cB.stage < A ∧ cB.stage < B := by
  have core := core_le cA.limit cB.limit (by rw [cA.run, cB.run]; exact order)
  have := cA.stage_le
  have := cB.stage_le
  exact ⟨core, by linarith, by linarith, by linarith, by linarith⟩

/-- **Equality with P.** A ceiling `A ≤ v+1 ≤ P` equals `P` only at the
translate `v+1`, read at stage `v` with no strict step. -/
theorem ceiling_at_P {P v A : ℚ} {k : ℕ} (c : CeilingCore P v A k) (fv : IsFusible v)
    (v1 : 1 ≤ v) (Av : A ≤ v + 1) (vP : v + 1 ≤ P) (AP : A = P) :
    A = v + 1 ∧ c.stage = v ∧ c.p = 0 ∧ c.i = 0 := by
  have e : A = v + 1 := by linarith
  have u := lag_unique c.lag (by rw [e]; exact lag_translate fv v1)
  exact ⟨e, u.2.1, u.1, u.2.2⟩

/-! ## Ranks and eligible exceptions -/

/-- A point with left rank one is a limit. -/
theorem limit_of_rank_one {z : ℚ} (r : HasLeftRank 1 z) : Limit z := by
  refine ⟨r.fusible, ?_, r.no_succ⟩
  rcases r.fusible.nonneg.eq_or_lt with h | h
  · obtain ⟨b, _, hi, rb⟩ := r.2 (-1) (by linarith)
    have := rb.fusible.nonneg
    linarith
  · exact h

/-- **Rank addition and strict transfer.** If the midpoint `Y ≤ P`
lifts strictly to the legal fusion of `x` and the mate `b`, the left ranks of
`x` and `b` add at `Y`. -/
theorem midpoint_rank {P x b Y : ℚ} {s m n : ℕ} (ih : IH P) (YP : Y ≤ P)
    (lift : InteriorPrefix Y s ((x + b + 1) / 2)) (leg : |x - b| < 1)
    (rx : HasLeftRank m x) (rb : HasLeftRank n b) : HasLeftRank (m + n) Y :=
  (rank_iff lift ih YP (m + n)).mpr (rx.fuse rb leg)

/-- **A fixed limit mate gives a limit midpoint.** -/
theorem limit_midpoint {P x b Y : ℚ} {s : ℕ} (ih : IH P) (YP : Y ≤ P)
    (lift : InteriorPrefix Y s ((x + b + 1) / 2)) (leg : |x - b| < 1)
    (fx : IsFusible x) (lb : Limit b) : Limit Y := by
  have r := midpoint_rank (m := 0) ih YP lift leg fx (Limit.hasLeftRank lb)
  exact limit_of_rank_one (by simpa using r)

/-- The departure from a limit `z ∈ G_K` at precision `K` is occupied. -/
theorem departure_fusible {z : ℚ} {K : ℕ} (lz : Limit z) (gz : EnxLimit.Grid z K) :
    IsFusible (z - bit (K+1)) :=
  limit_sub_grid lz.1 lz.2.1 lz.2.2 (gUp gz (by omega))

/-- The departure has exact depth `K+1`, hence height at least `K+1`. -/
theorem departure_height {z : ℚ} {K : ℕ} (gz : EnxLimit.Grid z K)
    (fw : IsFusible (z - bit (K+1))) : K + 1 ≤ hmax (z - bit (K+1)) := by
  by_contra! small
  have gw : EnxLimit.Grid (z - bit (K+1)) K := Splits.gridF fw (by omega)
  have d := gSub gz gw
  rw [show z - (z - bit (K+1)) = 1 / 2 ^ (K+1) by
    change z - (z - 1 / 2 ^ (K+1)) = _; ring] at d
  exact Splits.not_grid_half K d

/-- A departure that gains only one place lands on a run whose end is `z`, so `z`
has no left rank two (RankThreeAudit). -/
theorem gain_one_not_rank_two {z : ℚ} {K : ℕ} (fw : IsFusible (z - bit (K+1)))
    (h : hmax (z - bit (K+1)) = K + 1) : ¬ HasLeftRank 2 z := by
  have := run_top_not_left_rank_two fw
  have e : z - bit (K+1) + 2 * gapOf (z - bit (K+1)) = z := by
    rw [Splits.two_gap, h]; change z - 1 / 2 ^ (K+1) + 1 / 2 ^ (K+1) = z; ring
  rwa [e] at this

/-- **Rank two gains two.** At a point of left rank two, the
departure at any precision `K` with `z ∈ G_K` is occupied with height at least `K+2`. -/
theorem rank_two_gain {z : ℚ} {K : ℕ} (r2 : HasLeftRank 2 z) (gz : EnxLimit.Grid z K) :
    IsFusible (z - bit (K+1)) ∧ K + 2 ≤ hmax (z - bit (K+1)) := by
  have lz := limit_of_rank_one r2.pred
  have fw := departure_fusible lz gz
  have d := departure_height gz fw
  refine ⟨fw, ?_⟩
  rcases d.lt_or_eq with lt | eq
  · omega
  · exact absurd r2 (gain_one_not_rank_two fw eq.symm)

/-- **Two limit mates.** A midpoint lifted strictly from the legal
fusion of two limits has rank two and its departure gains at least two. -/
theorem two_limit_gain {P x b Y : ℚ} {s K : ℕ} (ih : IH P) (YP : Y ≤ P)
    (lift : InteriorPrefix Y s ((x + b + 1) / 2)) (leg : |x - b| < 1)
    (lx : Limit x) (lb : Limit b) (gY : EnxLimit.Grid Y K) :
    HasLeftRank 2 Y ∧ IsFusible (Y - bit (K+1)) ∧ K + 2 ≤ hmax (Y - bit (K+1)) := by
  have r : HasLeftRank 2 Y :=
    midpoint_rank ih YP lift leg (Limit.hasLeftRank lx) (Limit.hasLeftRank lb)
  exact ⟨r, rank_two_gain r gY⟩

/-- A limit with no left rank two is the end `w + 2 g_w` of the run of an occupied `w`:
a fine enough subtraction has no limit between it and `z`. -/
theorem run_end_of_not_rank_two {z : ℚ} (lz : Limit z) (nr : ¬ HasLeftRank 2 z) :
    ∃ w, IsFusible w ∧ z = w + 2 * gapOf w := by
  have : ∃ a < z, ∀ b, a < b → b < z → ¬ HasLeftRank 1 b := by
    by_contra! h
    exact nr ⟨lz.1, fun a az => h a az⟩
  obtain ⟨a, az, gap⟩ := this
  obtain ⟨q0, hq0⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr az) (by norm_num : (1/2:ℚ) < 1)
  have hq : hmax z ≤ max q0 (hmax z) := le_max_right _ _
  have bq : bit (max q0 (hmax z) + 1) < z - a := by
    have h1 : bit (max q0 (hmax z) + 1) ≤ bit q0 := bit_le (by omega)
    have h2 : bit q0 = (1/2:ℚ) ^ q0 := by rw [one_div_pow]
    linarith
  have fw := departure_fusible lz (Splits.gridF lz.1 hq)
  refine ⟨_, fw, ?_⟩
  have wz : z - bit (max q0 (hmax z) + 1) < z := by
    have := bit_pos (max q0 (hmax z) + 1); linarith
  set w := z - bit (max q0 (hmax z) + 1) with hw
  have up : w + 2 * gapOf w ≤ z := by
    by_contra! lt
    rw [Splits.two_gap] at lt
    obtain ⟨j, ej, _⟩ := run_char fw lz.1 wz.le lt
    cases j with
    | zero => norm_num at ej; linarith
    | succ j =>
      have ez : z = Splits.sj w (j+1) := ej
      exact lz.2.2 (by rw [ez]; exact Theorem6.run_point_succ' fw j)
  rcases up.lt_or_eq with lt | eq
  · exfalso
    exact gap _ (by linarith [gapOf_pos w]) lt (Limit.hasLeftRank (SE1.runlim_ns fw))
  · exact eq.symm

/-- Successor removal keeps the run end: `Z_run (S p) = Z_run p`. -/
theorem run_end_core {w : ℚ} (fw : IsFusible w) :
    ∃ y, IsFusible y ∧ ¬ IsSucc y ∧ y + 2 * gapOf y = w + 2 * gapOf w := by
  suffices h : ∀ x : {q : ℚ // IsFusible q},
      ∃ y, IsFusible y ∧ ¬ IsSucc y ∧ y + 2 * gapOf y = x.val + 2 * gapOf x.val from
    h ⟨w, fw⟩
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    by_cases sx : IsSucc x.val
    · obtain ⟨p, fp, e⟩ := sx
      have pl : p < x.val := by rw [e]; linarith [gapOf_pos p]
      obtain ⟨y, fy, ny, ey⟩ := rec ⟨p, fp⟩ pl
      refine ⟨y, fy, ny, ey.trans ?_⟩
      have hh : hmax (p + gapOf p) = hmax p + 1 := hmax_succ fp
      rw [e, SE1.gap_half hh]
      ring
    · exact ⟨x.val, x.2, sx, rfl⟩

/-- **Rank-one characterization.** A limit `z > 1` lacks left rank two
iff it is the run end `Z_run y = y + 2 g_y` of a limit `y` (so `y ≥ 1`). -/
theorem not_rank_two_iff {z : ℚ} (lz : Limit z) (one : 1 < z) :
    ¬ HasLeftRank 2 z ↔ ∃ y, Limit y ∧ z = y + 2 * gapOf y := by
  constructor
  · intro nr
    obtain ⟨w, fw, ew⟩ := run_end_of_not_rank_two lz nr
    obtain ⟨y, fy, ny, ey⟩ := run_end_core fw
    refine ⟨y, ⟨fy, ?_, ny⟩, ew.trans ey.symm⟩
    rcases fy.nonneg.eq_or_lt with h | h
    · exfalso
      subst h
      have e0 : (0:ℚ) + 2 * gapOf 0 = 1 := by rw [Splits.two_gap, hmax_zero]; norm_num
      have := ew.trans ey.symm
      linarith
    · exact h
  · rintro ⟨y, ly, rfl⟩
    exact run_top_not_left_rank_two ly.1

/-- The eligible exceptions: 1 and the run ends of limits. -/
def Eligible (z : ℚ) : Prop := z = 1 ∨ ∃ y, Limit y ∧ z = y + 2 * gapOf y

theorem one_not_rank_two : ¬ HasLeftRank 2 (1:ℚ) := by
  intro r
  obtain ⟨b, _, hi, rb⟩ := r.2 0 (by norm_num)
  have lb := limit_of_rank_one rb
  linarith [R2.limit_ge_one lb.1 lb.2.1 lb.2.2]

/-- **Eligible exceptions.** A limit is eligible iff it has no left
rank two. -/
theorem eligible_iff {z : ℚ} (lz : Limit z) : Eligible z ↔ ¬ HasLeftRank 2 z := by
  rcases (R2.limit_ge_one lz.1 lz.2.1 lz.2.2).eq_or_lt with e | gt
  · exact ⟨fun _ => e ▸ one_not_rank_two, fun _ => Or.inl e.symm⟩
  · rw [Eligible, ← not_rank_two_iff lz gt]
    exact ⟨fun h => h.resolve_left (ne_of_gt gt), Or.inr⟩

/-- **One-place gain criterion.** At a limit `z` and any precision
`K ≥ h(z)`, the departure `z - bit (K+1)` has height exactly `K+1` (gains one
place) iff `z` is eligible; otherwise it gains at least two (`rank_two_gain`). -/
theorem gain_one_iff {z : ℚ} {K : ℕ} (lz : Limit z) (hK : hmax z ≤ K) :
    hmax (z - bit (K+1)) = K + 1 ↔ Eligible z := by
  rw [eligible_iff lz]
  refine ⟨gain_one_not_rank_two (departure_fusible lz (Splits.gridF lz.1 hK)), fun nr => ?_⟩
  obtain ⟨w, fw, ew⟩ := run_end_of_not_rank_two lz nr
  obtain ⟨y, fy, ny, ey⟩ := run_end_core fw
  have zy : z = y + 2 * gapOf y := ew.trans ey.symm
  have hy : hmax y ≤ K + 1 := by
    rcases fy.nonneg.eq_or_lt with h | h
    · subst h; rw [hmax_zero]; omega
    · have := SE1.lim_full fy h ny
      rw [← zy] at this
      omega
  have e : z - bit (K+1) = Splits.sj y (K + 1 - hmax y) := by
    rw [Splits.sj_c, ← zy, show hmax y + (K + 1 - hmax y) = K + 1 by omega]
  rw [e, (Splits.sj_fus fy _).2]
  omega

end

end FusibleNumber.TheoremC.HeightBridge.EB.S3Core

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.ceilings
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.one_not_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.sj_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.core_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.core_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.core_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.depth_le_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.run_depth
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.ceiling_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.ordered
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.ceiling_at_P
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.limit_of_rank_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.midpoint_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.limit_midpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.departure_fusible
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.departure_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.gain_one_not_rank_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.rank_two_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.two_limit_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.run_end_of_not_rank_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.run_end_core
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.not_rank_two_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.one_not_rank_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.eligible_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.S3Core.gain_one_iff
