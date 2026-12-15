-- `ColumnWalkCore`: the column induction behind WalkAdapter.ColumnWalk.
module

public import Fusible.WalkAdapter

@[expose] public section

/-! The walk state and the margins (11), and the column induction
from D to l with the count that closes at (12).

The steps that change the visit are named inputs, each a `Prop` matching its step of the argument:
`Entry`, `Single` (with the increment)
 and `UClock` (U's clock). Proved here: the alignment after D
(exactly one roof lowers per column), `R_k = r` from D on,
determinism of the walk, the induction from D to l, and the exit count (12) for V's
ceiling core and U's stage-one core. Nothing of Integration, S3Core or S3Project is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalkCore
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
noncomputable section

/-! ## Column data -/

/-- `M = h(v)+1+n`; the reference width is `bit M` (`Integration.width_eq`). -/
def M (v : ℚ) (n : ℕ) : ℕ := hmax v + 1 + n

/-- `R₀ = v+1−d`. -/
def R0 (v : ℚ) (n : ℕ) : ℚ := v + 1 - Integration.width v n

/-- `R_k = ⌊r/b_k⌋ b_k` from M on, frozen at `R₀` before. -/
def refAt (v r : ℚ) (n k : ℕ) : ℚ :=
  if M v n ≤ k then bit k * ⌊r / bit k⌋ else R0 v n

/-- The roof of x on grid k: upward rounding. -/
def roof (x : ℚ) (k : ℕ) : ℚ := Integration.up x (bit k)

/-- The first column: `M−2` in bottom, `M−1` otherwise; it is D in edge and bottom. -/
def k0 (v : ℚ) (n D : ℕ) : ℕ := min D (hmax v + n)

/-- The smaller core as the base of its projection (10). -/
def baseOf {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) : OmegaBase :=
  ⟨c.core, c.limit.1, WalkAdapter.core_one c⟩

/-! ## The walk state and the margins (11) -/

/-- **A pure visit** from the reference R to the cell over Y at precision
`K = h(Y)+1+index`, with elapsed time `d₀`. The walk may start at a prepended head: the cell over v one step before R, or over Sv two steps before R.
Then `d₀ = d − h` is negative while the visit precedes R. -/
def Visit (v R Y : ℚ) (K : ℕ) (d0 : ℤ) : Prop :=
  ∃ (x0 : ℚ) (h d q kk : ℕ), CellTrace 2 x0 h R ∧ CellTrace 2 x0 d (cellR Y kk) ∧
    K = hmax Y + 1 + kk ∧ d0 = (d : ℤ) - h ∧
    (h = 0 ∨ (h = 1 ∧ x0 = cellR v q) ∨ (h = 2 ∧ x0 = cellR (S v) q))

/-- **The walk state at column k with walk start R**. A and B are the grid-k
roofs of the arms `F = V−u`, `g = X+u` (`u = bit H`), in either order, with ceiling cores
 of stages `α ≥ β`; `s` and `N` are the lag and first point of the projection (10)
of the cores `a ≥ b` (s attached to the smaller side); the visit reaches
`Y = (a+N)/2` at precision K and elapsed time `d₀`. -/
structure State (P v X V : ℚ) (H k : ℕ) (R : ℚ) where
  A : ℚ
  B : ℚ
  sides : (A = roof (V - bit H) k ∧ B = roof (X + bit H) k) ∨
    (A = roof (X + bit H) k ∧ B = roof (V - bit H) k)
  cA : S3Core.CeilingCore P v A k
  cB : S3Core.CeilingCore P v B k
  order : cB.stage ≤ cA.stage
  s : ℕ
  N : ℚ
  proj : S3Project.Projection (baseOf cB) cA.core s N
  K : ℕ
  d0 : ℤ
  visit : Visit v R ((cA.core + N) / 2) K d0

namespace State
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)

/-- The projection `Y = (a+N)/2`. -/
def Y : ℚ := (st.cA.core + st.N) / 2
/-- The clocks `m_A`, `m_B` on grid k. -/
def mA : ℕ := S3Core.clock k st.cA.p st.cA.i
def mB : ℕ := S3Core.clock k st.cB.p st.cB.i
/-- (11): `A₀ = K − m_A − j_B`. -/
def A0 : ℤ := (st.K : ℤ) - st.mA - st.cB.j
/-- (11): `B₀ = K − s − m_B − j_A`. -/
def B0 : ℤ := (st.K : ℤ) - st.s - st.mB - st.cA.j
/-- (11): `τ = d₀ + K − k − j_A − j_B`. -/
def τ : ℤ := st.d0 + st.K - k - st.cA.j - st.cB.j
/-- A real visit: not before R. -/
def Real : Prop := 0 ≤ st.d0
/-- **Level e**: both precision margins are at least e, except that
one may be `e−1` when the core on its side (a for A₀, b for B₀) is eligible. -/
def Level (e : ℤ) : Prop :=
  (e ≤ st.A0 ∧ e ≤ st.B0) ∨
  (e - 1 ≤ st.A0 ∧ e ≤ st.B0 ∧ S3Core.Eligible st.cA.core) ∨
  (e ≤ st.A0 ∧ e - 1 ≤ st.B0 ∧ S3Core.Eligible st.cB.core)

end State

/-! ## Named steps (the remaining inputs) -/

/-- **Walk start and carry.** The initial column and carry and
propagation through D give a real visit at column D from `R_D = r`, at level one,
with `τ ≥ −1`. The argument proves `τ ≥ 1` in carry and `τ ≥ 0` in edge and bottom; after D only `τ ≥ −1` is used. -/
def Entry : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∃ st : State P v X V H D r, st.Real ∧ st.Level 1 ∧ -1 ≤ st.τ

/-- **Single step with the delayed increment.** One lowering
between columns k and k+1 (the roof sum drops by one tick `b_{k+1}`), the walk start being
the column-(k+1) reference. From a real visit at level one, the moving side's change and
the increment give a real visit at column k+1, again at level one, with τ larger by one
(before increment both margins gain one, a moving exception is restored, τ gains two;
the increment costs one on each). -/
def Single : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
    roof (V - bit H) k + roof (X + bit H) k →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ st : State P v X V H k R, st.Real → st.Level 1 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- **U's clock.** U = X+w is exact omega above 2 with a positive terminal
index over 1, so `h(U) = 2E+3−p_U`, `H = 2l+2−p_U` and `m_U = l−p_U = σ−2`. Only
`m_U ≥ σ−2` is used. -/
def UClock : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ c : S3Core.CeilingCore P v (X + bit l) l, H - l ≤ S3Core.clock l c.p c.i + 2

/-! ## Grid arithmetic -/

theorem bit_eq (k : ℕ) : bit k = 1 / 2 ^ k := rfl

theorem gbit {j k : ℕ} (h : j ≤ k) : EnxLimit.Grid (bit j) k :=
  gUp ⟨1, by rw [bit_eq]; norm_num⟩ h

theorem gone (k : ℕ) : EnxLimit.Grid (1 : ℚ) k := gUp ⟨1, by norm_num⟩ (Nat.zero_le k)

theorem grid_int {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x k) : ∃ U : ℤ, x * 2 ^ k = U := by
  obtain ⟨U, rfl⟩ := g
  exact ⟨U, by field_simp⟩

theorem roof_eq {x : ℚ} {k : ℕ} {U : ℤ} (lo : (U : ℚ) - 1 < x * 2 ^ k) (hi : x * 2 ^ k ≤ U) :
    roof x k = U / 2 ^ k := by
  unfold roof Integration.up
  have e : x / bit k = x * 2 ^ k := by rw [bit_eq]; field_simp
  rw [e, Int.ceil_eq_iff.mpr ⟨lo, hi⟩, bit_eq]
  ring

/-- Off-grid points: a positive residue below one tick. -/
theorem not_grid_arm {V t : ℚ} {k l H : ℕ} (gV : EnxLimit.Grid V l) (kl : k ≤ l) (lH : l < H)
    (ht : t = bit H) (g : EnxLimit.Grid (V - t) k ∨ EnxLimit.Grid (V + t) k) : False := by
  have gH : EnxLimit.Grid (bit H) (H - 1) := by
    rcases g with g | g
    · have := gSub gV (gUp g kl); rw [ht] at this
      simpa using gUp this (by omega : l ≤ H - 1)
    · have := gSub (gUp g kl) gV; rw [ht] at this
      simpa using gUp this (by omega : l ≤ H - 1)
  have := Splits.not_grid_half (H - 1)
  rw [show H - 1 + 1 = H by omega] at this
  exact this gH

theorem tick_small {k H : ℕ} (kH : k < H) : 0 < bit H * 2 ^ k ∧ bit H * 2 ^ k < 1 := by
  rw [bit_eq]
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) kH

/-- The grid-l roof of `V − u` is V. -/
theorem roof_low {V : ℚ} {l H : ℕ} (gV : EnxLimit.Grid V l) (lH : l < H) :
    roof (V - bit H) l = V := by
  obtain ⟨W, hW⟩ := grid_int gV
  obtain ⟨t0, t1⟩ := tick_small lH
  rw [roof_eq (U := W) (by rw [sub_mul, hW]; linarith) (by rw [sub_mul, hW]; linarith), ← hW]
  field_simp

/-- The grid-l roof of `X + u` is `U = X + w`. -/
theorem roof_high {X : ℚ} {l H : ℕ} (gX : EnxLimit.Grid X l) (lH : l < H) :
    roof (X + bit H) l = X + bit l := by
  obtain ⟨W, hW⟩ := grid_int gX
  obtain ⟨t0, t1⟩ := tick_small lH
  rw [roof_eq (U := W + 1) (by push_cast; rw [add_mul, hW]; linarith)
    (by push_cast; rw [add_mul, hW]; linarith), bit_eq]
  push_cast
  rw [add_div, ← hW]
  field_simp

/-- Two off-grid operands with an aligned sum: their roofs add to the sum plus one tick. -/
theorem roof_sum {x y : ℚ} {k : ℕ} (gs : EnxLimit.Grid (x + y) k)
    (off : ¬ ∃ U : ℤ, x * 2 ^ k = U) : roof x k + roof y k = x + y + bit k := by
  obtain ⟨m, hm⟩ := grid_int gs
  set a := x * 2 ^ k with ha
  have fl : (⌊a⌋ : ℚ) < a := lt_of_le_of_ne (Int.floor_le a) (fun e => off ⟨_, e.symm⟩)
  have fu : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
  have hy : y * 2 ^ k = m - a := by rw [← hm, ha]; ring
  rw [roof_eq (U := ⌊a⌋ + 1) (by push_cast; linarith) (by push_cast; linarith),
    roof_eq (U := m - ⌊a⌋) (by push_cast; rw [hy]; linarith) (by push_cast; rw [hy]; linarith),
    bit_eq]
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hxy : x + y = m / 2 ^ k := by rw [eq_div_iff h2]; exact hm
  rw [hxy]
  push_cast
  field_simp
  ring

/-! ## The local data: alignment after D and the reference from D on -/

section LocalFacts
variable {P v X V r : ℚ} {n D l H : ℕ}

theorem width_bit (v : ℚ) (n : ℕ) : Integration.width v n = bit (M v n) := by
  rw [Integration.width_eq]; rfl

theorem Z_eq (v : ℚ) : Z v = v + bit (hmax v) := by
  show v + 2 * gapOf v = _
  rw [Splits.two_gap, bit_eq]

/-- The sum `c + r = X + V` is aligned on grid D: carry uses `r ∈ G_D`, edge
`D = M−1`, bottom `2v ∈ G_{M−2}`. -/
theorem sum_grid (data : Integration.Local P v X V r n D l H) : EnxLimit.Grid (X + V) D := by
  have w := data.widthOK
  unfold Integration.LocalWidth at w
  obtain ⟨_, _, _, cases⟩ := w
  rw [data.sum, Z_eq, width_bit]
  have gv : ∀ m, hmax v ≤ m → EnxLimit.Grid v m := fun m h => Splits.gridF data.fv h
  rcases cases with ⟨_, lt, least, _⟩ | ⟨f0, n1, hD⟩ | ⟨f0, n0, hD⟩
  · have hM : M v n ≤ D := by unfold M; omega
    exact gAdd (gSub (gAdd (gv D (by omega)) (gbit (by omega))) (gbit hM)) least.1
  · rw [width_bit] at f0
    have hr : r = v + 1 - bit (M v n) := by linarith
    have hb : bit (M v n) = bit D / 2 := by
      rw [show M v n = D + 1 by unfold M; omega]; exact Theorem6.bit_succ D
    rw [hr, hb]
    have e : v + bit (hmax v) - bit D / 2 + (v + 1 - bit D / 2) =
        v + v + bit (hmax v) + 1 - bit D := by ring
    rw [e]
    exact gSub (gAdd (gAdd (gAdd (gv D (by omega)) (gv D (by omega))) (gbit (by omega)))
      (gone D)) (gbit le_rfl)
  · rw [width_bit] at f0
    have hr : r = v + 1 - bit (M v n) := by linarith
    have hb : bit (M v n) = bit (hmax v) / 2 := by
      rw [show M v n = hmax v + 1 by unfold M; omega]; exact Theorem6.bit_succ _
    rw [hr, hb]
    have e : v + bit (hmax v) - bit (hmax v) / 2 + (v + 1 - bit (hmax v) / 2) = 2 * v + 1 := by
      ring
    rw [e]
    obtain ⟨W, hW⟩ := gv (D + 1) (by omega)
    refine gAdd ⟨W, ?_⟩ (gone D)
    rw [hW, pow_succ]
    field_simp

/-- After D every column has exactly one lowering: the roof sum drops by one tick. -/
theorem one_lowering (data : Integration.Local P v X V r n D l H) {k : ℕ} (Dk : D ≤ k)
    (kl : k < l) :
    roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
      roof (V - bit H) k + roof (X + bit H) k := by
  have lH : l < H := by have := data.deep; omega
  have gs : ∀ j, D ≤ j → EnxLimit.Grid (V - bit H + (X + bit H)) j := fun j h => by
    rw [show V - bit H + (X + bit H) = X + V by ring]; exact gUp (sum_grid data) h
  have off : ∀ j, j ≤ l → ¬ ∃ U : ℤ, (V - bit H) * 2 ^ j = U := by
    rintro j jl ⟨U, hU⟩
    refine not_grid_arm data.gridV jl lH rfl (Or.inl ⟨U, ?_⟩)
    rw [← hU]; field_simp
  rw [roof_sum (gs (k+1) (by omega)) (off (k+1) (by omega)),
    roof_sum (gs k Dk) (off k (by omega)), Theorem6.bit_succ]
  ring

theorem floor_grid {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x k) : bit k * ⌊x / bit k⌋ = x := by
  obtain ⟨U, hU⟩ := grid_int g
  have e : x / bit k = U := by rw [bit_eq, ← hU]; field_simp
  rw [e, Int.floor_intCast, bit_eq, ← hU]
  field_simp

/-- From D on the column reference is r itself. -/
theorem refAt_eq (data : Integration.Local P v X V r n D l H) {k : ℕ} (Dk : D ≤ k) :
    refAt v r n k = r := by
  have w := data.widthOK
  unfold Integration.LocalWidth at w
  obtain ⟨_, _, _, cases⟩ := w
  unfold refAt
  rcases cases with ⟨_, lt, least, _⟩ | ⟨f0, _, hD⟩ | ⟨f0, _, hD⟩
  · rw [if_pos (by unfold M; omega)]
    exact floor_grid (gUp least.1 Dk)
  all_goals
    have hr : r = R0 v n := by unfold R0; linarith
    split_ifs with hM
    · rw [hr]
      apply floor_grid
      unfold R0; rw [width_bit]
      exact gSub (gAdd (Splits.gridF data.fv (by unfold M at hM; omega)) (gone k)) (gbit hM)
    · exact hr.symm

end LocalFacts

/-! ## Determinism of the walk -/

theorem trace_split {f x y z : ℚ} {h d : ℕ} (t1 : CellTrace f x h y) (t2 : CellTrace f x d z)
    (hd : h ≤ d) : CellTrace f y (d - h) z := by
  induction t1 generalizing d with
  | nil => simpa using t2
  | step _ _ ih =>
    rcases t2 with _ | ⟨_, t2'⟩
    · omega
    · simpa [Nat.add_sub_add_right] using ih t2' (by omega)

/-- A real visit is a trace from R itself. -/
theorem Visit.real {v R Y : ℚ} {K : ℕ} {d0 : ℤ} (w : Visit v R Y K d0) (re : 0 ≤ d0) :
    ∃ d kk : ℕ, CellTrace 2 R d (cellR Y kk) ∧ K = hmax Y + 1 + kk ∧ d0 = d := by
  obtain ⟨x0, h, d, q, kk, t1, t2, hK, hd, -⟩ := w
  exact ⟨d - h, kk, trace_split t1 t2 (by omega), hK, by omega⟩

/-! ## The column induction from D to l -/

theorem propagate (entry : Entry) (single : Single) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) :
    ∀ j, D + j ≤ l → ∃ st : State P v X V H (D + j) r, st.Real ∧ st.Level 1 ∧ -1 ≤ st.τ := by
  intro j
  induction j with
  | zero => intro _; simpa using entry data
  | succ j ih =>
    intro hj
    obtain ⟨st, re, lv, tm⟩ := ih (by omega)
    have k0le : k0 v n D ≤ D + j := le_trans (min_le_left _ _) (Nat.le_add_right _ _)
    obtain ⟨st', re', lv', tm'⟩ := single data k0le (by omega)
      (one_lowering data (Nat.le_add_right _ _) (by omega))
      (refAt_eq data (by omega : D ≤ D + j + 1)).symm st re lv
    exact ⟨st', re', lv', by omega⟩

/-! ## The exit count (12) -/

theorem exact_one {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H) :
    ExactOrderedOmegaDerivative omegaBaseOne (X + bit l) := by
  have one := data.exactU
  refine ⟨(orderedOmegaDerivative_one_iff _).mpr one.1, ?_⟩
  intro h
  obtain ⟨fv, near⟩ := (orderedOmegaDerivative_succ_iff _ _).mp h
  apply one.2
  refine ⟨fv, ?_⟩
  intro z lt
  obtain ⟨y, zy, yv, hy⟩ := near z lt
  exact ⟨y, zy, yv, hy.infinite⟩

theorem limit_one : Limit (1 : ℚ) := ⟨R2.one_fus, one_pos, S3Core.one_not_succ⟩

/-- A ceiling of stage one has core one and an empty run. -/
theorem core_of_stage_one {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (h : c.stage = 1) : c.core = 1 ∧ c.j = 0 :=
  S3Core.core_unique c.limit limit_one (by rw [c.run, h]; simp [Splits.sj])

theorem lag_one : S3Project.Lag omegaBaseOne 1 0 :=
  ⟨by show (1 : ℚ) < 1 + 1; norm_num, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **The exit count.** A real level-one visit at column l with `τ ≥ −1`
gives (12) for V's ceiling core and the stage-one projection of its core. -/
theorem exit_count (uclock : UClock) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N)
    (st : State P v X V H l r) (re : st.Real) (lv : st.Level 1) (tm : -1 ≤ st.τ) :
    ∃ d k δA δB : ℕ, CellTrace 2 r d (cellR ((c.core + N) / 2) k) ∧ δA + δB ≤ 1 ∧
      S3Core.clock l c.p c.i + 1 ≤ hmax ((c.core + N) / 2) + 1 + k + δA ∧
      s + (H - l) + c.j ≤ hmax ((c.core + N) / 2) + 1 + k + 1 + δB ∧
      l ≤ d + (hmax ((c.core + N) / 2) + 1 + k) + 1 := by
  have lH : l < H := by have := data.deep; omega
  have Hl : 6 ≤ H - l := by have := data.deep; omega
  rcases st with ⟨A, B, sides, cA, cB, order, s', N', proj, K, d0, visit⟩
  simp only [State.Real] at re
  simp only [State.Level, State.A0, State.B0, State.mA, State.mB] at lv
  simp only [State.τ] at tm
  obtain ⟨d, kk, tr, hK, hd⟩ := visit.real re
  rcases sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- A is V's roof, B is U's roof.
    rw [roof_low data.gridV lH] at hA
    rw [roof_high data.gridX lH] at hB
    subst hA hB
    obtain ⟨hp, hst, hi⟩ := StrictCharts.lag_unique cA.lag c.lag
    obtain ⟨hc, hj⟩ := S3Core.core_unique cA.limit c.limit (by rw [cA.run, c.run, hst])
    obtain ⟨hb1, hj0⟩ := core_of_stage_one cB ((cB.exact_stage omegaBaseOne).mp (exact_one data))
    have hb : baseOf cB = omegaBaseOne := Subtype.ext hb1
    rw [hb, hc] at proj
    have hs := S3Project.Lag.unique pr.1 proj.1
    have hN := S3Project.First.unique pr.2.1 proj.2.1
    subst hs hN
    have mU := uclock data cB
    rw [hc] at tr hK
    rw [hp, hi, hj, hj0] at lv
    rw [hj, hj0] at tm
    generalize S3Core.clock l c.p c.i = mA at lv ⊢
    generalize S3Core.clock l cB.p cB.i = mB at lv mU
    generalize hmax ((c.core + N) / 2) = hY at hK ⊢
    rcases lv with ⟨l1, l2⟩ | ⟨l1, l2, -⟩ | ⟨l1, l2, -⟩
    · exact ⟨d, kk, 0, 0, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨d, kk, 1, 0, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨d, kk, 0, 1, tr, by omega, by omega, by omega, by omega⟩
  · -- A is U's roof: then both stages are 1 and the cores are 1.
    rw [roof_high data.gridX lH] at hA
    rw [roof_low data.gridV lH] at hB
    subst hA hB
    have sA : cA.stage = 1 := (cA.exact_stage omegaBaseOne).mp (exact_one data)
    have sB : cB.stage = 1 := le_antisymm (sA ▸ order) cB.lag.2.1
    obtain ⟨hp, hst, hi⟩ := StrictCharts.lag_unique cB.lag c.lag
    obtain ⟨ha1, hja⟩ := core_of_stage_one cA sA
    obtain ⟨hb1, hjb⟩ := core_of_stage_one cB sB
    obtain ⟨hc1, hjc⟩ := core_of_stage_one c (hst ▸ sB)
    have hb : baseOf cB = omegaBaseOne := Subtype.ext hb1
    rw [hb, ha1, ← hc1] at proj
    have hs := S3Project.Lag.unique pr.1 proj.1
    have hN := S3Project.First.unique pr.2.1 proj.2.1
    subst hs hN
    have s0 : s = 0 := S3Project.Lag.unique (hc1 ▸ pr.1) lag_one
    have mU := uclock data cA
    rw [ha1, ← hc1] at tr hK
    rw [hp, hi, hja, hjb] at lv
    rw [hja, hjb] at tm
    rw [hjc, s0]
    rw [s0] at lv
    generalize S3Core.clock l c.p c.i = mV at lv ⊢
    generalize S3Core.clock l cA.p cA.i = mA at lv mU
    generalize hmax ((c.core + N) / 2) = hY at hK ⊢
    rcases lv with ⟨l1, l2⟩ | ⟨l1, l2, -⟩ | ⟨l1, l2, -⟩
    · exact ⟨d, kk, 0, 0, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨d, kk, 0, 1, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨d, kk, 1, 0, tr, by omega, by omega, by omega, by omega⟩

/-! ## Phase 2: the carry phase from per-column steps -/

/-- The carry `e_k` into column k from the finer digits of F, g:
`A_k + B_k = c + R_k + (2 − e_k) b_k`, where `c = X + V − r`. -/
def carry (v X V r : ℚ) (n H k : ℕ) : ℚ :=
  2 - (roof (V - bit H) k + roof (X + bit H) k - (X + V - r + refAt v r n k)) / bit k

/-- The number of lowerings between columns k and k+1, in ticks `b_{k+1}`. -/
def lowerings (X V : ℚ) (H k : ℕ) : ℚ :=
  (roof (V - bit H) k + roof (X + bit H) k - roof (V - bit H) (k+1) - roof (X + bit H) (k+1)) /
    bit (k+1)

/-- The reference bit z of column k+1: zero before M, the next bit of r after. -/
def refBit (v r : ℚ) (n k : ℕ) : ℚ := (refAt v r n (k+1) - refAt v r n k) / bit (k+1)

/-- A visit at the prepended head v at time −1. -/
def State.Top {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R) : Prop :=
  st.Y = v ∧ st.d0 = -1

/-- **The carry-phase invariant at column k (the table).**
Level `e = e_k`, and either a real visit with `τ ≥ e`, or the carry start at `M−1` with
`e = 0` and `τ ≥ −1`, or the head v at time −1 up to column M with
`τ ≥ e − 1`. -/
def CarryInv {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R) (n : ℕ) (e : ℤ) : Prop :=
  st.Level e ∧
  ((st.Real ∧ e ≤ st.τ) ∨ (st.Real ∧ k + 1 = M v n ∧ e = 0 ∧ -1 ≤ st.τ) ∨
   (st.Top ∧ k ≤ M v n ∧ e - 1 ≤ st.τ))

/-- **Walk start.** In edge and bottom the first column is D: a real visit at
level one with `τ ≥ 0`. In carry the first column is `M−1` with walk start `R₀`, at the
level of its carry and in one of the rows of the table. -/
def Start : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  (D ≤ hmax v + n → ∃ st : State P v X V H D r, st.Real ∧ st.Level 1 ∧ 0 ≤ st.τ) ∧
  (hmax v + n < D → ∃ (st : State P v X V H (hmax v + n) (refAt v r n (hmax v + n))) (e : ℤ),
    (e : ℚ) = carry v X V r n H (hmax v + n) ∧ CarryInv st n e)

/-- **Reference one, part of carry.** At a real visit with `τ ≥ e ≥ 0`
on column k ≥ M, a reference bit one moves the walk start to `R_{k+1} = R_k + b_{k+1}` and
adds at least one to all three margins, with the same roofs and cores. -/
def RefOne : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  M v n ≤ k → k < D → refAt v r n (k+1) = refAt v r n k + bit (k+1) →
  ∀ (st : State P v X V H k (refAt v r n k)) (e : ℤ), 0 ≤ e → st.Real → st.Level e → e ≤ st.τ →
  ∃ st' : State P v X V H k (refAt v r n (k+1)),
    st'.Real ∧ st'.Level (e+1) ∧ st.τ + 1 ≤ st'.τ

/-- **Double step with the delayed increment.** Two lowerings between columns
k and k+1 (k < D): from a real visit at level `e ∈ {0,1}`, a real visit at column k+1 at level
e with τ larger by one (both margins paid, τ gains two before the increment). -/
def Double : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + 2 * bit (k+1) =
    roof (V - bit H) k + roof (X + bit H) k →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ (st : State P v X V H k R) (e : ℤ), 0 ≤ e → e ≤ 1 → st.Real → st.Level e →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level e ∧ st.τ + 1 ≤ st'.τ

/-- **The head v in carry.** From the head v at time −1 on a
column `k ≤ M` before D, at level `e_k` with `τ ≥ e_k − 1`, the next column is reached at
level `e_{k+1}`: with a real visit and `τ ≥ e_{k+1}`, or still at the head (only up to
column M) with `τ ≥ e_{k+1} − 1`. This includes the explicit `M+1` head
`R_{M+1} = v+1−b_{M+1}`. -/
def CarryTop : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  hmax v + n ≤ k → k < D → k ≤ M v n →
  ∀ (st : State P v X V H k (refAt v r n k)) (e e' : ℤ),
    (e : ℚ) = carry v X V r n H k → (e' : ℚ) = carry v X V r n H (k+1) →
    st.Top → st.Level e → e - 1 ≤ st.τ →
  ∃ st' : State P v X V H (k+1) (refAt v r n (k+1)), CarryInv st' n e'

/-! ## Column steps: roofs, references and the carry -/

theorem roof_ceil (x : ℚ) (k : ℕ) : roof x k = ⌈x * 2 ^ k⌉ / 2 ^ k :=
  roof_eq (by linarith [Int.ceil_lt_add_one (x * 2 ^ k)]) (Int.le_ceil _)

/-- A roof holds or drops by one tick. -/
theorem roof_drop (x : ℚ) (k : ℕ) :
    ∃ δ : ℕ, δ ≤ 1 ∧ roof x (k+1) = roof x k - δ * bit (k+1) := by
  have h2 : x * 2 ^ (k+1) = 2 * (x * 2 ^ k) := by rw [pow_succ]; ring
  rw [roof_ceil x k]
  set a := x * 2 ^ k
  have c1 := Int.ceil_lt_add_one a
  have c2 := Int.le_ceil a
  by_cases hh : 2 * a ≤ 2 * (⌈a⌉ : ℚ) - 1
  · refine ⟨1, le_rfl, ?_⟩
    rw [roof_eq (x := x) (k := k+1) (U := 2 * ⌈a⌉ - 1) (by push_cast; rw [h2]; linarith)
      (by push_cast; rw [h2]; linarith), bit_eq, pow_succ]
    push_cast
    ring
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [roof_eq (x := x) (k := k+1) (U := 2 * ⌈a⌉) (by push_cast; rw [h2]; linarith)
      (by push_cast; rw [h2]; linarith), pow_succ]
    push_cast
    ring

theorem floor_bounds (r : ℚ) (k : ℕ) : EnxLimit.Grid (bit k * ⌊r / bit k⌋) k ∧
    bit k * ⌊r / bit k⌋ ≤ r ∧ r < bit k * ⌊r / bit k⌋ + bit k := by
  have bp := bit_pos k
  have e : bit k * (r / bit k) = r := by field_simp
  refine ⟨⟨⌊r / bit k⌋, by rw [bit_eq]; ring⟩, ?_, ?_⟩
  · calc bit k * ⌊r / bit k⌋ ≤ bit k * (r / bit k) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) bp.le
      _ = r := e
  · calc r = bit k * (r / bit k) := e.symm
      _ < bit k * (⌊r / bit k⌋ + 1) := mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) bp
      _ = _ := by ring

theorem floor_eq_of {a x : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (lo : a ≤ x) (hi : x < a + bit k) :
    bit k * ⌊x / bit k⌋ = a := by
  obtain ⟨U, hU⟩ := grid_int ga
  have e : x / bit k = x * 2 ^ k := by rw [bit_eq]; field_simp
  have p : (0:ℚ) < 2 ^ k := by positivity
  have h1 : (U : ℚ) ≤ x * 2 ^ k := by
    have := mul_le_mul_of_nonneg_right lo p.le; rw [hU] at this; exact this
  have h2 : x * 2 ^ k < U + 1 := by
    have m := mul_lt_mul_of_pos_right hi p
    have : (a + bit k) * 2 ^ k = a * 2 ^ k + 1 := by rw [bit_eq]; field_simp
    rw [this, hU] at m; exact m
  rw [e, Int.floor_eq_iff.mpr ⟨h1, h2⟩, bit_eq, ← hU]
  field_simp

theorem floor_step (r : ℚ) (k : ℕ) : ∃ z : ℕ, z ≤ 1 ∧
    bit (k+1) * ⌊r / bit (k+1)⌋ = bit k * ⌊r / bit k⌋ + z * bit (k+1) := by
  obtain ⟨g, lo, hi⟩ := floor_bounds r k
  have hb : bit k = 2 * bit (k+1) := by rw [Theorem6.bit_succ]; ring
  have g1 : EnxLimit.Grid (bit k * ⌊r / bit k⌋) (k+1) := gUp g (Nat.le_succ k)
  by_cases h : r < bit k * ⌊r / bit k⌋ + bit (k+1)
  · exact ⟨0, Nat.zero_le _, by rw [floor_eq_of g1 lo h]; simp⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [floor_eq_of (gAdd g1 (gbit le_rfl)) (by linarith [not_lt.mp h]) (by linarith)]
    simp

section CarryFacts
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- The reference holds or gains one tick; it holds before M. -/
theorem ref_drop (data : Integration.Local P v X V r n D l H) (k : ℕ) :
    ∃ z : ℕ, z ≤ 1 ∧ refAt v r n (k+1) = refAt v r n k + z * bit (k+1) ∧
      (k < M v n → z = 0) := by
  unfold refAt
  by_cases hk : M v n ≤ k
  · rw [if_pos hk, if_pos (by omega)]
    obtain ⟨z, z1, e⟩ := floor_step r k
    exact ⟨z, z1, e, fun h => absurd hk (by omega)⟩
  · rw [if_neg hk]
    refine ⟨0, Nat.zero_le _, ?_, fun _ => rfl⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h1
    · have f := data.widthOK
      unfold Integration.LocalWidth at f
      obtain ⟨f0, f1, -, -⟩ := f
      rw [width_bit] at f0 f1
      have hM : k + 1 = M v n := by omega
      rw [hM]
      apply floor_eq_of
      · unfold R0; rw [width_bit]
        exact gSub (gAdd (Splits.gridF data.fv (by unfold M; omega)) (gone _)) (gbit le_rfl)
      · unfold R0; rw [width_bit]; linarith
      · unfold R0; rw [width_bit]; linarith
    · rfl

/-- `c + R_k` is on grid k and `0 ≤ r − R_k < b_k` from the first column on. -/
theorem ref_window (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k0 v n D ≤ k) :
    EnxLimit.Grid (X + V - r + refAt v r n k) k ∧ 0 ≤ r - refAt v r n k ∧
      r - refAt v r n k < bit k := by
  have w := data.widthOK
  unfold Integration.LocalWidth at w
  obtain ⟨f0, f1, -, cases⟩ := w
  have hc : X + V - r = v + bit (hmax v) - bit (M v n) := by
    rw [data.sum, Z_eq, width_bit]; ring
  unfold k0 at hk
  unfold refAt
  split_ifs with hM
  · obtain ⟨g, lo, hi⟩ := floor_bounds r k
    refine ⟨gAdd ?_ g, by linarith, by linarith⟩
    rw [hc]
    exact gSub (gAdd (Splits.gridF data.fv (by unfold M at hM; omega))
      (gbit (by unfold M at hM; omega))) (gbit hM)
  · have kM : k < M v n := by omega
    have bl := Theorem6.bit_lt kM
    rw [width_bit] at f0 f1
    refine ⟨?_, by unfold R0; rw [width_bit]; linarith, by unfold R0; rw [width_bit]; linarith⟩
    rcases cases with ⟨_, lt, _, _⟩ | ⟨fz, _, hD⟩ | ⟨fz, _, hD⟩
    · have kk : k = hmax v + n := by unfold M at kM; omega
      have hb : bit (M v n) = bit (hmax v + n) / 2 := by
        unfold M; rw [show hmax v + 1 + n = hmax v + n + 1 by omega]; exact Theorem6.bit_succ _
      have e : X + V - r + R0 v n = v + v + 1 + bit (hmax v) - bit (hmax v + n) := by
        rw [hc]; unfold R0; rw [width_bit, hb]; ring
      rw [e, kk]
      exact gSub (gAdd (gAdd (gAdd (Splits.gridF data.fv (by omega))
        (Splits.gridF data.fv (by omega))) (gone _)) (gbit (by omega))) (gbit le_rfl)
    all_goals
      have hr : r = R0 v n := by unfold R0; rw [width_bit] at fz ⊢; linarith
      rw [← hr, show X + V - r + r = X + V by ring]
      exact gUp (sum_grid data) (by omega)

theorem off_arms (data : Integration.Local P v X V r n D l H) {k : ℕ} (kl : k ≤ l) :
    (¬ ∃ U : ℤ, (V - bit H) * 2 ^ k = U) ∧ (¬ ∃ U : ℤ, (X + bit H) * 2 ^ k = U) := by
  have lH : l < H := by have := data.deep; omega
  constructor
  · rintro ⟨U, hU⟩
    refine not_grid_arm data.gridV kl lH rfl (Or.inl ⟨U, ?_⟩)
    rw [← hU]; field_simp
  · rintro ⟨U, hU⟩
    refine not_grid_arm data.gridX kl lH rfl (Or.inr ⟨U, ?_⟩)
    rw [← hU]; field_simp

/-- Two off-grid operands whose sum exceeds a grid point by less than one tick: their roofs add
to that point plus one or two ticks. -/
theorem roof_pair {x y S ξ : ℚ} {k : ℕ} (gS : EnxLimit.Grid S k) (sum : x + y = S + ξ)
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ < bit k)
    (ox : ¬ ∃ U : ℤ, x * 2 ^ k = U) (oy : ¬ ∃ U : ℤ, y * 2 ^ k = U) :
    roof x k + roof y k = S + bit k ∨ roof x k + roof y k = S + 2 * bit k := by
  obtain ⟨m, hm⟩ := grid_int gS
  have p : (0:ℚ) < 2 ^ k := by positivity
  have hab : x * 2 ^ k + y * 2 ^ k = m + ξ * 2 ^ k := by rw [← hm, ← add_mul, sum, add_mul]
  have xi0 : 0 ≤ ξ * 2 ^ k := mul_nonneg ξ0 p.le
  have xi1 : ξ * 2 ^ k < 1 := by
    have := mul_lt_mul_of_pos_right ξ1 p
    rwa [bit_eq, one_div, inv_mul_cancel₀ p.ne'] at this
  have hS : S = m / 2 ^ k := by rw [eq_div_iff p.ne']; exact hm
  rw [roof_ceil x k, roof_ceil y k, hS, bit_eq]
  set a := x * 2 ^ k
  set b := y * 2 ^ k
  have ca : a < ⌈a⌉ := lt_of_le_of_ne (Int.le_ceil a) (fun e => ox ⟨_, e⟩)
  have cb : b < ⌈b⌉ := lt_of_le_of_ne (Int.le_ceil b) (fun e => oy ⟨_, e⟩)
  have ca' := Int.ceil_lt_add_one a
  have cb' := Int.ceil_lt_add_one b
  have lo : m < ⌈a⌉ + ⌈b⌉ := by
    have : (m : ℚ) < ((⌈a⌉ + ⌈b⌉ : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hi : ⌈a⌉ + ⌈b⌉ < m + 3 := by
    have : ((⌈a⌉ + ⌈b⌉ : ℤ) : ℚ) < ((m + 3 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  rcases (show ⌈a⌉ + ⌈b⌉ = m + 1 ∨ ⌈a⌉ + ⌈b⌉ = m + 2 by omega) with e | e
  · left
    rw [← add_div, ← Int.cast_add, e]
    push_cast
    ring
  · right
    rw [← add_div, ← Int.cast_add, e]
    push_cast
    ring

/-- The carry `e_k` is 0 or 1 from the first column through l. -/
theorem carry_val (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k0 v n D ≤ k)
    (kl : k ≤ l) : ∃ e : ℕ, e ≤ 1 ∧ carry v X V r n H k = e := by
  obtain ⟨gS, ξ0, ξ1⟩ := ref_window data hk
  obtain ⟨ox, oy⟩ := off_arms data kl
  have sum : (V - bit H) + (X + bit H) =
      (X + V - r + refAt v r n k) + (r - refAt v r n k) := by ring
  have bp := bit_pos k
  unfold carry
  rcases roof_pair gS sum ξ0 ξ1 ox oy with e | e
  · refine ⟨1, le_rfl, ?_⟩
    rw [e, add_sub_cancel_left, div_self bp.ne']; norm_num
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [e, add_sub_cancel_left, mul_div_assoc, div_self bp.ne']; norm_num

/-- At D the sum is aligned and the carry is one. -/
theorem carry_at_D (data : Integration.Local P v X V r n D l H) : carry v X V r n H D = 1 := by
  have gs : EnxLimit.Grid (V - bit H + (X + bit H)) D := by
    rw [show V - bit H + (X + bit H) = X + V by ring]; exact sum_grid data
  unfold carry
  rw [refAt_eq data le_rfl, roof_sum gs (off_arms data data.start).1,
    show V - bit H + (X + bit H) + bit D - (X + V - r + r) = bit D by ring,
    div_self (bit_pos D).ne']
  norm_num

end CarryFacts

/-- **The column identity** `x + y + e' = 2e + z` with `#lowerings = 2−x−y`: lowerings plus reference bit is `2 − 2e + e'`. -/
theorem carry_step {v X V r : ℚ} {n H k : ℕ} {e e' δF δg z : ℕ}
    (he : carry v X V r n H k = e) (he' : carry v X V r n H (k+1) = e')
    (hF : roof (V - bit H) (k+1) = roof (V - bit H) k - δF * bit (k+1))
    (hg : roof (X + bit H) (k+1) = roof (X + bit H) k - δg * bit (k+1))
    (hz : refAt v r n (k+1) = refAt v r n k + z * bit (k+1)) :
    δF + δg + z + 2 * e = 2 + e' := by
  have bp := bit_pos (k+1)
  have hb : bit k = 2 * bit (k+1) := by rw [Theorem6.bit_succ]; ring
  unfold carry at he he'
  have q1 : (roof (V - bit H) k + roof (X + bit H) k - (X + V - r + refAt v r n k)) / bit k =
      2 - e := by linarith
  have q2 : (roof (V - bit H) (k+1) + roof (X + bit H) (k+1) -
      (X + V - r + refAt v r n (k+1))) / bit (k+1) = 2 - e' := by linarith
  rw [div_eq_iff (bit_pos k).ne', hb] at q1
  rw [div_eq_iff bp.ne', hF, hg, hz] at q2
  have key : (((δF + δg + z + 2 * e : ℕ) : ℚ) - ((2 + e' : ℕ) : ℚ)) * bit (k+1) = 0 := by
    push_cast; linear_combination q1 - q2
  rcases mul_eq_zero.mp key with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd h bp.ne'

/-! ## The delayed increment: spending one (row "Spend one") -/

theorem clock_le {k p i : ℕ} : S3Core.clock k p i ≤ S3Core.clock (k+1) p i := by
  unfold S3Core.clock; split_ifs <;> omega

/-- A ceiling core on grid k is one on grid k+1 (same lag, stage, core, run). -/
def liftCore {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    S3Core.CeilingCore P v A (k+1) :=
  { c with
    lag_le := c.lag_le.trans (Nat.le_succ k)
    depth := fun e le => lt_of_lt_of_le (c.depth e le) clock_le
    run_clock := fun j0 => (c.run_clock j0).trans clock_le }

theorem clock_lift {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    S3Core.clock (k+1) c.p c.i = S3Core.clock k c.p c.i + 1 := by
  have := c.lag_le; unfold S3Core.clock; split_ifs <;> omega

/-- The increment with no lowering: same roofs, cores, projection and visit at column k+1. -/
def State.spend {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (hF : roof (V - bit H) (k+1) = roof (V - bit H) k)
    (hg : roof (X + bit H) (k+1) = roof (X + bit H) k) : State P v X V H (k+1) R where
  A := st.A
  B := st.B
  sides := by rw [hF, hg]; exact st.sides
  cA := liftCore st.cA
  cB := liftCore st.cB
  order := st.order
  s := st.s
  N := st.N
  proj := st.proj
  K := st.K
  d0 := st.d0
  visit := st.visit

section Spend
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
  (hF : roof (V - bit H) (k+1) = roof (V - bit H) k)
  (hg : roof (X + bit H) (k+1) = roof (X + bit H) k)

theorem spend_A0 : (st.spend hF hg).A0 = st.A0 - 1 := by
  show (st.K : ℤ) - (S3Core.clock (k+1) st.cA.p st.cA.i : ℕ) - st.cB.j =
    (st.K : ℤ) - (S3Core.clock k st.cA.p st.cA.i : ℕ) - st.cB.j - 1
  rw [clock_lift st.cA]; push_cast; ring

theorem spend_B0 : (st.spend hF hg).B0 = st.B0 - 1 := by
  show (st.K : ℤ) - st.s - (S3Core.clock (k+1) st.cB.p st.cB.i : ℕ) - st.cA.j =
    (st.K : ℤ) - st.s - (S3Core.clock k st.cB.p st.cB.i : ℕ) - st.cA.j - 1
  rw [clock_lift st.cB]; push_cast; ring

theorem spend_τ : (st.spend hF hg).τ = st.τ - 1 := by
  show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - st.cA.j - st.cB.j =
    st.d0 + st.K - k - st.cA.j - st.cB.j - 1
  push_cast; ring

theorem spend_level {e : ℤ} (h : st.Level e) : (st.spend hF hg).Level (e - 1) := by
  unfold State.Level at *
  rw [spend_A0, spend_B0]
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)

end Spend

theorem State.Level.mono {P v X V : ℚ} {H k : ℕ} {R : ℚ} {st : State P v X V H k R} {e e' : ℤ}
    (h : st.Level e) (le : e' ≤ e) : st.Level e' := by
  unfold State.Level at *
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)

/-! ## The carry phase from M−1 to D -/

theorem carry_phase (start : Start) (refOne : RefOne) (single : Single) (double : Double)
    (top : CarryTop) {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    (hc : hmax v + n < D) :
    ∀ j, hmax v + n + j ≤ D →
      ∃ (st : State P v X V H (hmax v + n + j) (refAt v r n (hmax v + n + j))) (e : ℤ),
        (e : ℚ) = carry v X V r n H (hmax v + n + j) ∧ CarryInv st n e := by
  have Dl := data.start
  have k0eq : k0 v n D = hmax v + n := by unfold k0; omega
  intro j
  induction j with
  | zero => intro _; simpa using (start data).2 hc
  | succ j ih =>
    intro hj
    obtain ⟨st, e, he, inv⟩ := ih (by omega)
    rw [show hmax v + n + (j+1) = hmax v + n + j + 1 by omega]
    generalize hk : hmax v + n + j = k at st he inv hj ⊢
    have kD : k < D := by omega
    have k0k : k0 v n D ≤ k := by omega
    obtain ⟨e', e'1, he'⟩ := carry_val data (k := k+1) (by omega) (by omega)
    obtain ⟨e0, e01, he0⟩ := carry_val data k0k (by omega)
    have ee : e = e0 := by exact_mod_cast he.trans he0
    subst ee
    obtain ⟨δF, δF1, hF⟩ := roof_drop (V - bit H) k
    obtain ⟨δg, δg1, hg⟩ := roof_drop (X + bit H) k
    obtain ⟨z, z1, hz, zM⟩ := ref_drop data k
    have id := carry_step he0 he' hF hg hz
    obtain ⟨lv, rest⟩ := inv
    rcases rest with ⟨re, tm⟩ | ⟨re, hM, e0z, tm⟩ | ⟨tp, kM, tm⟩
    · -- a real visit with τ ≥ e (rows)
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
      · -- reference bit zero
        have hR : refAt v r n k = refAt v r n (k+1) := by rw [hz]; simp
        rw [← hR]
        rcases (show e0 = 0 ∨ e0 = 1 by omega) with rfl | rfl
        · -- e = 0, z = 0: two lowerings ("Two moves")
          have d1 : δF = 1 := by omega
          have d2 : δg = 1 := by omega
          have e'0 : e' = 0 := by omega
          subst d1 d2 e'0
          obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
            (by rw [hF, hg]; push_cast; ring) hR st 0 le_rfl zero_le_one re (by simpa using lv)
          exact ⟨st', 0, by rw [he']; simp, lv', Or.inl ⟨re', by omega⟩⟩
        · rcases (show e' = 0 ∨ e' = 1 by omega) with rfl | rfl
          · -- e = 1, z = 0, e' = 0: no lowering ("Spend one")
            have d1 : δF = 0 := by omega
            have d2 : δg = 0 := by omega
            subst d1 d2
            have hF' : roof (V - bit H) (k+1) = roof (V - bit H) k := by simpa using hF
            have hg' : roof (X + bit H) (k+1) = roof (X + bit H) k := by simpa using hg
            refine ⟨st.spend hF' hg', 0, by rw [he']; simp, ?_, Or.inl ⟨re, ?_⟩⟩
            · simpa using spend_level st hF' hg' lv
            · rw [spend_τ]; omega
          · -- e = 1, z = 0, e' = 1: one lowering ("One move")
            obtain ⟨st', re', lv', tm'⟩ := single data k0k (by omega)
              (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
              hR st re (by simpa using lv)
            exact ⟨st', 1, by rw [he']; simp, by simpa using lv', Or.inl ⟨re', by omega⟩⟩
      · -- reference bit one: process it first
        have Mk : M v n ≤ k := by by_contra h; have := zM (by omega); omega
        obtain ⟨st1, re1, lv1, tm1⟩ := refOne data Mk kD (by rw [hz]; simp) st (e0 : ℤ)
          (by positivity) re lv tm
        rcases (show e0 = 0 ∨ e0 = 1 by omega) with rfl | rfl
        · rcases (show e' = 0 ∨ e' = 1 by omega) with rfl | rfl
          · -- e = 0, z = 1, e' = 0: reference then one move
            obtain ⟨st', re', lv', tm'⟩ := single data k0k (by omega)
              (by rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hF, hg]; push_cast; ring))
              rfl st1 re1 (by simpa using lv1)
            exact ⟨st', 0, by rw [he']; simp, lv'.mono (by norm_num), Or.inl ⟨re', by omega⟩⟩
          · -- e = 0, z = 1, e' = 1: reference then two moves
            have d1 : δF = 1 := by omega
            have d2 : δg = 1 := by omega
            subst d1 d2
            obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
              (by rw [hF, hg]; push_cast; ring) rfl st1 1 zero_le_one le_rfl re1
              (by simpa using lv1)
            exact ⟨st', 1, by rw [he']; simp, by simpa using lv', Or.inl ⟨re', by omega⟩⟩
        · -- e = 1, z = 1: no lowering, e' = 1 ("Reference pays increment")
          have d1 : δF = 0 := by omega
          have d2 : δg = 0 := by omega
          have e'1 : e' = 1 := by omega
          subst d1 d2 e'1
          have hF' : roof (V - bit H) (k+1) = roof (V - bit H) k := by simpa using hF
          have hg' : roof (X + bit H) (k+1) = roof (X + bit H) k := by simpa using hg
          refine ⟨st1.spend hF' hg', 1, by rw [he']; simp, ?_, Or.inl ⟨re1, ?_⟩⟩
          · have := spend_level st1 hF' hg' lv1; norm_num at this; exact this
          · rw [spend_τ]; omega
    · -- carry start at M−1 with e = 0 and τ ≥ −1: z = 0, two lowerings
      have z0 : z = 0 := zM (by omega)
      subst z0
      have e00 : e0 = 0 := by exact_mod_cast e0z
      subst e00
      have d1 : δF = 1 := by omega
      have d2 : δg = 1 := by omega
      have e'0 : e' = 0 := by omega
      subst d1 d2 e'0
      have hR : refAt v r n k = refAt v r n (k+1) := by rw [hz]; simp
      rw [← hR]
      obtain ⟨st', re', lv', tm'⟩ := double data k0k kD
        (by rw [hF, hg]; push_cast; ring) hR st 0 le_rfl zero_le_one re (by simpa using lv)
      exact ⟨st', 0, by rw [he']; simp, lv', Or.inl ⟨re', by omega⟩⟩
    · -- the head v
      obtain ⟨st', inv'⟩ := top data (by omega) kD kM st (e0 : ℤ) (e' : ℤ)
        (by rw [he0]; simp) (by rw [he']; simp) tp lv tm
      exact ⟨st', (e' : ℤ), by rw [he']; simp, inv'⟩

/-- **Entry from the steps.** Edge and bottom start at D; carry runs from
`M−1` to D, where the carry is one, the visit real and `τ ≥ 1`. -/
theorem entry_of_steps (start : Start) (refOne : RefOne) (single : Single) (double : Double)
    (top : CarryTop) : Entry := by
  intro P v X V r n D l H data
  by_cases hc : hmax v + n < D
  · have w := data.widthOK
    unfold Integration.LocalWidth at w
    obtain ⟨-, -, -, cases⟩ := w
    have DM : M v n < D := by
      unfold M; rcases cases with ⟨_, lt, _⟩ | ⟨_, _, hD⟩ | ⟨_, _, hD⟩ <;> omega
    have key := carry_phase start refOne single double top data hc (D - (hmax v + n)) (by omega)
    rw [show hmax v + n + (D - (hmax v + n)) = D by omega, refAt_eq data le_rfl] at key
    obtain ⟨st, e, he, lv, rest⟩ := key
    have e1 : e = 1 := by rw [carry_at_D data] at he; exact_mod_cast he
    subst e1
    rcases rest with ⟨re, tm⟩ | ⟨-, hM, -⟩ | ⟨-, kM, -⟩
    · exact ⟨st, re, lv, by omega⟩
    · omega
    · omega
  · obtain ⟨st, re, lv, tm⟩ := (start data).1 (by omega)
    exact ⟨st, re, lv, by omega⟩


/-! ## Main theorems -/

/-- **ColumnWalk, PROVED UNDER `Entry`, `Single`, `UClock`.** -/
theorem columnWalk (entry : Entry) (single : Single) (uclock : UClock) :
    WalkAdapter.ColumnWalk := by
  intro P v X V r n D l H data c s N pr _
  have key := propagate entry single data (l - D) (by have := data.start; omega)
  rw [Nat.add_sub_cancel' data.start] at key
  obtain ⟨st, re, lv, tm⟩ := key
  exact exit_count uclock data c pr st re lv tm

/-- The Walk slot of the integration under the same three inputs. -/
theorem walk (entry : Entry) (single : Single) (uclock : UClock) : Integration.Walk :=
  WalkAdapter.walk_proved (columnWalk entry single uclock)

/-- **ColumnWalk from the named steps, PROVED UNDER `Start`, `RefOne`,
`Single`, `Double`, `CarryTop`, `UClock`.** -/
theorem columnWalk_steps (start : Start) (refOne : RefOne) (single : Single) (double : Double)
    (top : CarryTop) (uclock : UClock) : WalkAdapter.ColumnWalk :=
  columnWalk (entry_of_steps start refOne single double top) single uclock

/-- The Walk slot from the named steps. -/
theorem walk_steps (start : Start) (refOne : RefOne) (single : Single) (double : Double)
    (top : CarryTop) (uclock : UClock) : Integration.Walk :=
  WalkAdapter.walk_proved (columnWalk_steps start refOne single double top uclock)

#print axioms roof_sum
#print axioms sum_grid
#print axioms one_lowering
#print axioms refAt_eq
#print axioms trace_split
#print axioms propagate
#print axioms exit_count
#print axioms columnWalk
#print axioms walk
#print axioms roof_drop
#print axioms ref_drop
#print axioms carry_val
#print axioms carry_at_D
#print axioms carry_step
#print axioms spend_level
#print axioms carry_phase
#print axioms entry_of_steps
#print axioms columnWalk_steps
#print axioms walk_steps

end
end FusibleNumber.TheoremC.HeightBridge.EB.ColumnWalkCore
