module

public import Fusible.CellErasure
public import Fusible.InfiniteRankRounding

@[expose] public section

/-!
# Pull-back of an early meeting, and the meeting order (partial)

* The pull-back of an early meeting to the first pure base
  (necessary direction). Taken as hypothesis: stopped
  synchronization at an arbitrary stop (first target), as `StoppedSync`.
* The necessary early meeting order `J(x) < J(y)`. Taken as
  hypotheses: next-infinite-distance lemma, as `NextInfinite`
  and the height identity of `DistanceProfile`.
* The dyadic inequalities of the pull-back.
* moving roofs: the excess is exactly `bit j` and exactly one roof
  moves by `bit (j+1)` at each transition.
* counting: (22) ⇒ (23), the increment count giving (24), and the
  three count contradictions (pure start, counting before the
  initial stage, no transitions).

Precision convention: a visit to `cellR y n` has precision `hmax y + n + 1`
(`CellSync.lean`, `k := hmax y+n+1`). Comparisons at one base therefore use
indices; the `hmax` term cancels.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.PullBack
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit bit_pos bit_succ bit_lt)
noncomputable section

/-! ## Small dyadic facts -/

theorem bit_anti {i j : ℕ} (h : i ≤ j) : bit j ≤ bit i := by
  rcases h.eq_or_lt with e | lt
  · rw [e]
  · exact (bit_lt lt).le

theorem bit_add (i j : ℕ) : bit (i + j) = bit i * bit j := by
  show 1 / 2 ^ (i + j) = 1 / 2 ^ i * (1 / 2 ^ j)
  rw [pow_add]; ring

/-- On one grid, a strictly larger point is at least one tick larger. -/
theorem bit_le_of_grid_lt {a Z : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k)
    (gZ : EnxLimit.Grid Z k) (lt : a < Z) : bit k ≤ Z - a := by
  have := gStep ga gZ lt
  show 1 / 2 ^ k ≤ Z - a
  linarith

theorem grid_bit (j k : ℕ) (h : j ≤ k) : EnxLimit.Grid (bit j) k := gPow j k h

theorem grid_zero (k : ℕ) : EnxLimit.Grid (0 : ℚ) k := ⟨0, by simp⟩

/-- A grid point strictly between `0` and two ticks is one tick. -/
theorem eq_bit_of_grid {E : ℚ} {k : ℕ} (g : EnxLimit.Grid E k) (pos : 0 < E)
    (lt : E < 2 * bit k) : E = bit k := by
  have lo : bit k ≤ E := by simpa using bit_le_of_grid_lt (grid_zero k) g pos
  rcases lo.eq_or_lt with e | gt
  · exact e.symm
  · have := bit_le_of_grid_lt (grid_bit k k le_rfl) g gt
    linarith

/-! ## 1. Pull-back of an early meeting -/

/-- **Hypothesis (first target).** Counted synchronization at an
arbitrary stop, in the weakened form used here: an actual walk from
`cellR a n` that reaches `cellR y i` in `d` steps is copied from index `n+e`,
reaching `cellR y j` in `D ≥ d` steps with `j ≥ i + e`. The original statement
`D ≥ d + e*L, j ≥ i + e` implies it (take `L ≥ 0`). Walks are `CellTrace`
prefixes of the actual descent `T` above the floor `1`; `trace_floor` below
converts a floor-`1` trace that ends at or above `f` into a floor-`f` trace. -/
def StoppedSync : Prop :=
  ∀ (a y : ℚ) (n e i d : ℕ), IsFusible a → 1 ≤ a → IsFusible y → 1 ≤ y →
    CellTrace 1 (cellR a n) d (cellR y i) →
    ∃ D j, CellTrace 1 (cellR a (n + e)) D (cellR y j) ∧ d ≤ D ∧ i + e ≤ j

theorem trace_le {x z : ℚ} {d : ℕ} (w : CellTrace 1 x d z) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step h _ ih => exact ih.trans (T_lt h).le

theorem trace_le_T {x z : ℚ} {d : ℕ} (w : CellTrace 1 x d z) (pos : 0 < d) : z ≤ T x := by
  cases w with
  | nil => exact absurd pos (Nat.lt_irrefl 0)
  | step _ w' => exact trace_le w'

/-- The values of a floor-`1` trace before its end are strictly above the end,
so the same trace satisfies any floor at most its end. -/
theorem trace_floor {f x z : ℚ} {d : ℕ} (w : CellTrace 1 x d z) (fz : f ≤ z) :
    CellTrace f x d z := by
  induction w with
  | nil => exact .nil _
  | @step x d z h w' ih =>
    exact .step (fz.trans ((trace_le w').trans (T_lt h).le)) (ih fz)

theorem trace_suffix {f x z : ℚ} {t : ℕ} (w : CellTrace f x t z) :
    ∀ τ ≤ t, CellTrace f (T^[τ] x) (t - τ) z := by
  induction w with
  | nil x =>
    intro τ h
    obtain rfl : τ = 0 := by omega
    simpa using CellTrace.nil (floor := f) x
  | @step x d z hx w ih =>
    intro τ h
    cases τ with
    | zero => simpa using CellTrace.step hx w
    | succ τ =>
      rw [Function.iterate_succ_apply]
      simpa [Nat.add_sub_add_right] using ih τ (by omega)

private theorem cell_ge (y : ℚ) (n : ℕ) : y + 1 ≤ cellR y n := by
  have := div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
  unfold cellR
  linarith

theorem cellR_inj {y : ℚ} {i j : ℕ} (h : cellR y i = cellR y j) : i = j := by
  unfold cellR at h
  have g := gapOf_pos y
  have h' : gapOf y / 2 ^ i = gapOf y / 2 ^ j := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h'
  have e : (2:ℚ) ^ j = 2 ^ i := mul_left_cancel₀ g.ne' h'
  have e' : (2:ℕ) ^ j = 2 ^ i := by exact_mod_cast e
  exact (Nat.pow_right_injective (le_refl 2) e').symm

/-- An actual walk visits a given base at most once, at one index. -/
theorem visit_unique {x m : ℚ} {d₁ d₂ k₁ k₂ : ℕ} (fm : IsFusible m)
    (w₁ : CellTrace 1 x d₁ (cellR m k₁)) (w₂ : CellTrace 1 x d₂ (cellR m k₂)) :
    d₁ = d₂ ∧ k₁ = k₂ := by
  have key : ∀ {d₁ d₂ k₁ k₂ : ℕ}, CellTrace 1 x d₁ (cellR m k₁) →
      CellTrace 1 x d₂ (cellR m k₂) → ¬ d₁ < d₂ := by
    intro d₁ d₂ k₁ k₂ w₁ w₂ lt
    have s := trace_suffix w₂ d₁ lt.le
    rw [w₁.at_end] at s
    have below := trace_le_T s (by omega)
    rw [T_cellR fm] at below
    have := cell_ge m k₂
    have := div_pos (gapOf_pos m) (by positivity : (0:ℚ) < 2 ^ k₁)
    linarith
  have hd : d₁ = d₂ := by
    rcases lt_trichotomy d₁ d₂ with c | c | c
    · exact absurd c (key w₁ w₂)
    · exact c
    · exact absurd c (key w₂ w₁)
  subst hd
  refine ⟨rfl, cellR_inj (y := m) ?_⟩
  rw [← w₁.at_end, ← w₂.at_end]

/-- **Pull-back of an early meeting.** Two actual walks from
`x₁, x₂` meet at base `m`: `x₁` after `t₁` steps at index `k₁`, `x₂` after
`t₂` steps at index `k₂`, with the early-meeting inequality (20)
`t₁ + K₁ > t₂ + K₂` (precisions at the common base `m`, so indices).
`x₁` visits its pure base `a` at index `n` after `τ₁ ≤ t₁` steps, and `x₂`
visits `a` with lead `e`, at index `n + e` after `τ₂` steps. Then the second
walk's visit to `a` precedes its meeting, from `a` to the meeting it has at
least the first walk's duration, the lead does not shrink, and (20) already
holds at `a`. -/
theorem pullback_early_meeting (sync : StoppedSync) {x₁ x₂ a m : ℚ}
    {n e τ₁ τ₂ t₁ t₂ k₁ k₂ : ℕ}
    (fa : IsFusible a) (a1 : 1 ≤ a) (fm : IsFusible m) (m1 : 1 ≤ m)
    (va₁ : CellTrace 1 x₁ τ₁ (cellR a n)) (va₂ : CellTrace 1 x₂ τ₂ (cellR a (n + e)))
    (vm₁ : CellTrace 1 x₁ t₁ (cellR m k₁)) (vm₂ : CellTrace 1 x₂ t₂ (cellR m k₂))
    (order : τ₁ ≤ t₁) (early : t₂ + k₂ < t₁ + k₁) :
    τ₂ ≤ t₂ ∧ t₁ - τ₁ ≤ t₂ - τ₂ ∧ k₁ + e ≤ k₂ ∧ τ₂ + (n + e) < τ₁ + n := by
  have seg := trace_suffix vm₁ τ₁ order
  rw [va₁.at_end] at seg
  obtain ⟨D, j, tr, dur, lead⟩ := sync a m n e k₁ (t₁ - τ₁) fa a1 fm m1 seg
  obtain ⟨h1, h2⟩ := visit_unique fm (va₂.append tr) vm₂
  subst h2
  omega

/-! ## 2. The necessary early meeting order -/

/-- **Hypothesis.** The distance statement for one point
`z` and cutoff `P`: the next infinite point is `z + bit D` when below `P`, and
no infinite point lies strictly between. -/
structure NextInfinite (P z : ℚ) (D : ℕ) : Prop where
  reach : z + bit D < P → InfiniteLeftRank (z + bit D)
  gap : ∀ w, z < w → w < z + bit D → w < P → ¬ InfiniteLeftRank w

/-- **Hypothesis.** The height identity and distance exponent:
`hmax z = d + 2*J + 2` and `D = d + J`, with `J` the visit precision
at base `1` and `d` the number of `T` steps through the departure from `1`. -/
structure DistanceProfile (z : ℚ) (D d J : ℕ) : Prop where
  height : hmax z = d + 2 * J + 2
  dist : D = d + J

/-- `D_Ω(x) = e`: the least-grid tick above `x` is infinite and
the open cell between contains no infinite point. -/
theorem distance_eq_of_empty_cell {P x : ℚ} {D e : ℕ} (nx : NextInfinite P x D)
    (inf : InfiniteLeftRank (x + bit e)) (below : x + bit e < P)
    (empty : ∀ w, x < w → w < x + bit e → ¬ InfiniteLeftRank w) : D = e := by
  rcases lt_trichotomy D e with c | c | c
  · exact absurd inf (nx.gap _ (by linarith [bit_pos e]) (by linarith [bit_lt c]) below)
  · exact c
  · have lt := bit_lt c
    exact absurd (nx.reach (by linarith)) (empty _ (by linarith [bit_pos D]) (by linarith))

/-- `D_Ω(y) < e`: rounding an infinite point of `(y, y + bit e)`
up to the grid-`e` point `y + bit e` would make that point infinite. -/
theorem distance_lt_of_finite_roof {P y : ℚ} {D e : ℕ} (ny : NextInfinite P y D)
    (grid : EnxLimit.Grid (y + bit e) e) (below : y + bit e < P)
    (fin : ¬ InfiniteLeftRank (y + bit e)) : D < e := by
  by_contra! h
  rcases h.eq_or_lt with c | c
  · subst c; exact fin (ny.reach below)
  · have lt := bit_lt c
    have inf := ny.reach (by linarith)
    exact fin (infinite_rank_round_up_unconditional inf grid (by linarith)
      (by linarith [bit_pos D]))

/-- **Early meeting order.** With `h(x) ≤ h(y)`, the empty open
least-grid cell above `x` and the finite grid-`e` point `y + bit e`, the final
precisions satisfy `J(x) < J(y)`. -/
theorem early_meeting_precision {P x y : ℚ} {e Dx dx Jx Dy dy Jy : ℕ}
    (nx : NextInfinite P x Dx) (px : DistanceProfile x Dx dx Jx)
    (ny : NextInfinite P y Dy) (py : DistanceProfile y Dy dy Jy)
    (heights : hmax x ≤ hmax y)
    (inf : InfiniteLeftRank (x + bit e)) (xbelow : x + bit e < P)
    (empty : ∀ w, x < w → w < x + bit e → ¬ InfiniteLeftRank w)
    (grid : EnxLimit.Grid (y + bit e) e) (ybelow : y + bit e < P)
    (fin : ¬ InfiniteLeftRank (y + bit e)) : Jx < Jy := by
  have ex := distance_eq_of_empty_cell nx inf xbelow empty
  have ey := distance_lt_of_finite_roof ny grid ybelow fin
  have := px.height; have := px.dist; have := py.height; have := py.dist
  omega

/-! ## 3. Dyadic steps of the pull-back -/

/-- `Z - a ≥ b_{f₁} > 2ρ` for `a, Z` on grid `f₁`,
`a < Z`, and `ρ < b_{f₁+1}`. -/
theorem gap_exceeds_two_rho {a Z ρ : ℚ} {f : ℕ} (ga : EnxLimit.Grid a f)
    (gZ : EnxLimit.Grid Z f) (lt : a < Z) (ρlt : ρ < bit (f + 1)) :
    bit f ≤ Z - a ∧ 2 * ρ < bit f := by
  refine ⟨bit_le_of_grid_lt ga gZ lt, ?_⟩
  rw [bit_succ] at ρlt
  linarith

/-- The crossing chain. `z' - w' < b_{M'}` is the strict chart
of scale `M'` with image `w' + 1`. `retain` is the retained distance to `Z`
after the `q* - t'` reversed steps, `2^{-t'}(Z - w') ≥ 2^{-q*}(Z - a - ρ)`. -/
theorem crossing_chain {a Z ρ w z : ℚ} {t q p M : ℕ}
    (wide : 2 * ρ < Z - a) (ρpos : 0 < ρ) (zZ : Z ≤ z) (chart : z - w < bit M)
    (retain : bit q * (Z - a - ρ) ≤ bit t * (Z - w)) (qp : q < p) :
    bit t * (z - w) < bit (t + M) ∧ bit q * (Z - a - ρ) ≤ bit t * (z - w) ∧
      bit p * (Z - a) < bit q * (Z - a - ρ) := by
  have bt := bit_pos t
  have bp := bit_pos p
  refine ⟨?_, ?_, ?_⟩
  · rw [bit_add]; exact mul_lt_mul_of_pos_left chart bt
  · nlinarith
  · have half : 2 * bit p ≤ bit q := by
      have := bit_anti (show q + 1 ≤ p from qp)
      rw [bit_succ] at this
      linarith
    nlinarith

/-- The lower-equality shift. With `z' - b_{M'} ≤ Z - b_{j*}`,
`w' ≥ a + ρ`, `ρ > 0`, `t' < p*` and `Z - a < b_{j*}`, the input shift exceeds
the removed suffix `δ = 2^{-p*}(b_{j*} - (Z - a))`. -/
theorem lower_equality_shift {a Z ρ w z : ℚ} {t p M j : ℕ}
    (floor : z - bit M ≤ Z - bit j) (lo : a + ρ ≤ w) (ρpos : 0 < ρ)
    (tp : t < p) (short : Z - a < bit j) :
    bit p * (bit j - (Z - a)) < bit t * (w - (z - bit M)) := by
  have bt := bit_pos t
  have bpt := bit_lt tp
  have bp := bit_pos p
  have X : bit j - (Z - a) + ρ ≤ w - (z - bit M) := by linarith
  nlinarith

/-- The cut formula: with `C' = p* + j*` the removed
suffix `2^{-p*}(b_{j*} - (Z - a))` equals `b_{C'} - 2^{-p*}(Z - a)`; in case 2
`C' = H` this is `u - 2^{-p*}(Z - a)` with `u = b_H`. -/
theorem delta_cut (a Z : ℚ) (p j : ℕ) :
    bit p * (bit j - (Z - a)) = bit (p + j) - bit p * (Z - a) := by
  rw [bit_add]; ring

/-- Case 1 iterates: `t' + M' < C' = p* + j*` gives (20) at `Z`
for the visits after `p* - 1` and `t' - 1` steps at precisions `j*, M'`
(`1 ≤ t'`). -/
theorem case_one_meeting {p j t M : ℕ} (t1 : 1 ≤ t) (cut : t + M < p + j) :
    (t - 1) + M < (p - 1) + j := by omega

/-! ## 4. moving roofs -/

/-- The excess of the grid-`j` upward roundings `Uⱼ, Vⱼ` over `c + Y` is
exactly `b_j`, for `D' ≤ j ≤ 𝓛` (`c + Y` on grid `j`). The roundings are
characterized by `Uⱼ ∈ G_j`, `U ≤ Uⱼ < U + b_j`. -/
theorem roof_excess {U V c Y Uj Vj : ℚ} {L j : ℕ} (hj : j ≤ L)
    (gU : EnxLimit.Grid U L) (gV : EnxLimit.Grid V L)
    (sum : U + V = c + Y + bit L) (gcY : EnxLimit.Grid (c + Y) j)
    (gUj : EnxLimit.Grid Uj j) (Ulo : U ≤ Uj) (Uhi : Uj < U + bit j)
    (gVj : EnxLimit.Grid Vj j) (Vlo : V ≤ Vj) (Vhi : Vj < V + bit j) :
    Uj + Vj = c + Y + bit j := by
  have gbj := grid_bit j L hj
  have Ustep := bit_le_of_grid_lt (gUp gUj hj) (gAdd gU gbj) Uhi
  have Vstep := bit_le_of_grid_lt (gUp gVj hj) (gAdd gV gbj) Vhi
  have gE : EnxLimit.Grid (Uj + Vj - (c + Y)) j := gSub (gAdd gUj gVj) gcY
  have bL := bit_pos L
  have E := eq_bit_of_grid gE (by linarith) (by linarith)
  linarith

/-- **Exactly one roof moves**: between grids `j+1` and `j`
(`D' ≤ j`, `j + 1 ≤ 𝓛`) exactly one of the two rounded roofs changes, by
`b_{j+1}`. -/
theorem one_roof_moves {U V c Y Uj Vj Uk Vk : ℚ} {L j : ℕ} (hj : j + 1 ≤ L)
    (gU : EnxLimit.Grid U L) (gV : EnxLimit.Grid V L)
    (sum : U + V = c + Y + bit L) (gcY : EnxLimit.Grid (c + Y) j)
    (gUj : EnxLimit.Grid Uj j) (Ujlo : U ≤ Uj) (Ujhi : Uj < U + bit j)
    (gVj : EnxLimit.Grid Vj j) (Vjlo : V ≤ Vj) (Vjhi : Vj < V + bit j)
    (gUk : EnxLimit.Grid Uk (j + 1)) (Uklo : U ≤ Uk) (Ukhi : Uk < U + bit (j + 1))
    (gVk : EnxLimit.Grid Vk (j + 1)) (Vklo : V ≤ Vk) (Vkhi : Vk < V + bit (j + 1)) :
    (Uj = Uk + bit (j + 1) ∧ Vj = Vk) ∨ (Uj = Uk ∧ Vj = Vk + bit (j + 1)) := by
  have ej := roof_excess (by omega) gU gV sum gcY gUj Ujlo Ujhi gVj Vjlo Vjhi
  have ek := roof_excess hj gU gV sum (gUp gcY ((by omega : j ≤ j + 1))) gUk Uklo Ukhi gVk Vklo Vkhi
  have half := bit_succ j
  have b1 := bit_pos (j + 1)
  -- neither roof moves up when the grid gets finer
  have mono : ∀ {W Wj Wk : ℚ}, EnxLimit.Grid Wj j → W ≤ Wj →
      EnxLimit.Grid Wk (j + 1) → Wk < W + bit (j + 1) → Wk ≤ Wj := by
    intro W Wj Wk gWj lo gWk hi
    by_contra! bad
    have := bit_le_of_grid_lt (gUp gWj ((by omega : j ≤ j + 1))) gWk bad
    linarith
  have dU := mono gUj Ujlo gUk Ukhi
  have dV := mono gVj Vjlo gVk Vkhi
  have gdU : EnxLimit.Grid (Uj - Uk) (j + 1) := gSub (gUp gUj ((by omega : j ≤ j + 1))) gUk
  rcases (sub_nonneg.mpr dU).eq_or_lt with z | pos
  · right; constructor <;> linarith
  · have := bit_le_of_grid_lt (grid_zero _) gdU pos
    left; constructor <;> linarith

/-! ## 5. counting -/

/-- (22) ⇒ (23), in additive form: `N' + p ≥ 𝓛 + σ + 1` and
`q' + s' + N' + 2 ≤ 𝓛 + σ` give `p ≥ q' + s' + 3`. -/
theorem count_23 {L p σ N' q' s' : ℕ} (h22a : L + σ + 1 ≤ N' + p)
    (h22b : q' + s' + N' + 2 ≤ L + σ) : q' + s' + 3 ≤ p := by omega

/-- Pure-start matching, scale step: with `a` on grid `k` and
a chart base `z` on grid `m'` with `0 < z - a < b_{m'}`, the scale is `m' < k`. -/
theorem matching_scale {a z : ℚ} {k m : ℕ} (ga : EnxLimit.Grid a k)
    (gz : EnxLimit.Grid z m) (az : a < z) (close : z - a < bit m) : m < k := by
  by_contra! h
  have := bit_le_of_grid_lt (gUp ga h) gz az
  linarith

/-- Pure-start matching, grid step: `z` on grid `k` cannot lie
strictly between `a` and `a + b_k` when `a` is on grid `k`. -/
theorem not_between {a z : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k)
    (gz : EnxLimit.Grid z k) (lo : a < z) (hi : z < a + bit k) : False := by
  have := bit_le_of_grid_lt ga gz lo
  linarith

/-- Excluding a pure start: the matching gives `p ≤ s' + 1`,
contrary to (23) when `q' = 0`. -/
theorem pure_start_excluded {p q' s' : ℕ} (h23 : q' + s' + 3 ≤ p) (q0 : q' = 0)
    (matching : p ≤ s' + 1) : False := by omega

/-- A transition of the V roof between consecutive grids. -/
inductive RoofMove
  | hold
  | succMove
  | limMove
  deriving DecidableEq

/-- Effective column after a list of transitions: a hold and a limit move add
one column, a successor move keeps it. -/
def colAfter : ℕ → List RoofMove → ℕ
  | c, [] => c
  | c, .succMove :: ms => colAfter c ms
  | c, _ :: ms => colAfter (c + 1) ms

theorem colAfter_count (c : ℕ) (ms : List RoofMove) :
    colAfter c ms + ms.count .succMove = c + ms.length := by
  induction ms generalizing c with
  | nil => simp [colAfter]
  | cons m ms ih =>
    cases m with
    | hold => have := ih (c + 1); simp [colAfter]; omega
    | succMove => have := ih c; simp [colAfter]; omega
    | limMove => have := ih (c + 1); simp [colAfter]; omega

/-- (24). The `𝓛 - D'` transitions from `D'` to `𝓛` take the
initial column `C₀` to `t₀ = 𝓛 - p` with `n_s` successor moves. With
`q' + K' ≥ D'` and (23) this gives `p = D' - C₀ + n_s` and
`s' ≤ n_s + K' - C₀ - 3`, in additive form. -/
theorem count_24 {L D' p C₀ q' K' s' : ℕ} (ms : List RoofMove)
    (len : D' + ms.length = L) (final : colAfter C₀ ms + p = L)
    (depth : D' ≤ q' + K') (h23 : q' + s' + 3 ≤ p) :
    L + C₀ = colAfter C₀ ms + D' + ms.count .succMove ∧
      p + C₀ = D' + ms.count .succMove ∧
      s' + C₀ + 3 ≤ ms.count .succMove + K' := by
  have := colAfter_count C₀ ms
  omega

/-- The two count contradictions:
at least `K' - C₀` steps before the initial stage plus the `n_s` later
successor moves contradict (24). -/
theorem comparison_count_contradiction {C₀ K' s' ns : ℕ}
    (h24 : s' + C₀ + 3 ≤ ns + K') (steps : K' + ns ≤ s' + C₀) : False := by omega

end

#print axioms pullback_early_meeting
#print axioms visit_unique
#print axioms trace_floor
#print axioms distance_eq_of_empty_cell
#print axioms distance_lt_of_finite_roof
#print axioms early_meeting_precision
#print axioms gap_exceeds_two_rho
#print axioms crossing_chain
#print axioms lower_equality_shift
#print axioms delta_cut
#print axioms case_one_meeting
#print axioms roof_excess
#print axioms one_roof_moves
#print axioms count_23
#print axioms matching_scale
#print axioms not_between
#print axioms pure_start_excluded
#print axioms count_24
#print axioms comparison_count_contradiction

end FusibleNumber.TheoremC.HeightBridge.EB.PullBack
