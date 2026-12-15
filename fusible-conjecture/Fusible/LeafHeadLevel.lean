-- `LeafHeadLevel`: the leaf `Leaf_headrow.HeadLevel` (margins at Y = v,
-- restricted to the head visit).
module

public import Fusible.LeafHeadRow

@[expose] public section

/-! **The level of the head visit.** At `Y = v` the head visit has `K = M` and time 0, so the
margins are `A₀ = M − m_A − j_B` and `B₀ = M − s − m_B − j_A`, with `m = k+1−p−[i>0] ≤ k+1`.
The run counts are premises (proved in `Leaf_headrow`: `runs_le_one`, `runs_zero`).

Proved here:
* `clock_le`: `m ≤ k+1`. In bottom (`k = M−2`) this funds one unit on A's side outright.
* **The one-run cases** (bottom, carry zero; "Its fixed limit mate is eligible by
  the rank-one test"): the first run step lands on a limit in `(v, Z_run v]`, hence on
  `Z_run v`, which has no left rank two (`run_top_not_left_rank_two`). Rank addition
  (`S3Link.midpoint_rank_two`) then forbids rank two on the fixed mate, so the mate is eligible
  (`eligible_b_of_runA`, `eligible_a_of_runB`).
* **The translate flag**: `m_A = k+1` iff A is a translate iff `λ = A−1−α = 0`
  (`lam_zero_of_translate`, `translate_of_lam_zero`, `clock_lt_of_lam_pos`). So at carry one
  "A is not a translate" is exactly the branch `λ > 0`; with `λ = 0` the level rests on the
  eligible exception for a (the `ρ > 0` branch).
* `head_disp`: at carry one with no runs, `λ + ρ = 2m` (`ρ = B − N`; the third bullet's
  `λ+ρ = 2r_y − 2m` with `y = v`).
* **The `λ > 0` branch of the third bullet** from its one geometric input
  `LamEdge` (`λ > 0 → λ ≥ b_{h(a)+2}`): `N(b,a) > Sa` because v is a limit above a, so the
  projection at `Sa` keeps N and lands at `v + b_{h(a)+2} ≤ v + λ ≤ Z_run v`; it is a limit, hence
  `Z_run v`, and b is eligible by rank addition (`eligible_b_of_lam`).

Named inputs (claims with no compiled object): `HeadLag` (the entry lemma's lag bound at the core
pair), `LamEdge` (first positive edge) and `RhoSide` (the `ρ > 0` branch). Main theorem: `headLevel_of_parts: HeadLag → LamEdge → RhoSide → HeadLevel`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_headrow
noncomputable section

/-! ## The named inputs -/

/-- **The entry lemma's lag bound at the core pair** (carried through the run-end bullet). At the head visit (`Y = v`, `K = M`) the frame's
lag satisfies `s + m_B ≤ k+1`, i.e. `s ≤ s₀ ≤ p_B + [i_B>0]`: the bounds
`K − s ≥ M − s₀ (j_A)` with `K = M` (a lag increase gains three net, so none
reaches the head). -/
def HeadLag : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k), fr.Y = v →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1

/-- **First positive edge of stage a**: at carry one with no runs and `Y = v`, a
positive `λ = A − 1 − α` is at least `b_{h(a)+2}`. -/
def LamEdge : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k), fr.Y = v →
    k + 1 = M v n → carry v X V r n H k = 1 → fr.cA.j = 0 → fr.cB.j = 0 →
    0 < fr.A - 1 - fr.cA.stage → bit (hmax fr.cA.core + 2) ≤ fr.A - 1 - fr.cA.stage

/-- **The `ρ > 0` branch of the third bullet**: at carry one with no runs and
`Y = v`, if `λ = 0` (so `ρ = 2m > 0`, `head_disp`) then a is eligible ("a is eligible by the same
rank test") and B's side is funded ("The image of B is not a translate, giving `s + m_B < M`"). -/
def RhoSide : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k), fr.Y = v →
    k + 1 = M v n → carry v X V r n H k = 1 → fr.cA.j = 0 → fr.cB.j = 0 →
    fr.A - 1 - fr.cA.stage = 0 →
    S3Core.Eligible fr.cA.core ∧ fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k

/-! ## Clocks and translates -/

theorem clock_le (k p i : ℕ) : S3Core.clock k p i ≤ k + 1 := by
  unfold S3Core.clock; split_ifs <;> omega

theorem prefix_zero {x z : ℚ} (h : InteriorPrefix x 0 z) : x = z := by
  cases h; rfl

/-- **A translate has `λ = 0`**: no strict step and index zero put A at `α + 1`. -/
theorem lam_zero_of_translate {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (p0 : c.p = 0) (i0 : c.i = 0) : A - 1 - c.stage = 0 := by
  have h := c.lag.2.2
  rw [p0, i0] at h
  have e := prefix_zero h
  rw [BottomTransport.cellR_zero] at e
  linarith

/-- **`λ = 0` makes A a translate** (`lag_unique` against `lag_translate`). -/
theorem translate_of_lam_zero {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (h : A - 1 - c.stage = 0) : c.p = 0 ∧ c.i = 0 := by
  have e : A = c.stage + 1 := by linarith
  have t := lag_translate c.lag.1 c.lag.2.1
  rw [← e] at t
  obtain ⟨p0, -, i0⟩ := lag_unique c.lag t
  exact ⟨p0, i0⟩

/-- **A is not a translate when `λ > 0`** ("m_A < M since A is not a translate"):
the clock is then at most k. -/
theorem clock_lt_of_lam_pos {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (h : 0 < A - 1 - c.stage) : S3Core.clock k c.p c.i ≤ k := by
  by_contra hc
  have pi : c.p = 0 ∧ c.i = 0 := by
    unfold S3Core.clock at hc; split_ifs at hc with hi <;> constructor <;> omega
  have := lam_zero_of_translate c pi.1 pi.2
  linarith

/-- The clock is maximal exactly at a translate. -/
theorem clock_eq_iff {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    S3Core.clock k c.p c.i = k + 1 ↔ A - 1 - c.stage = 0 := by
  constructor
  · intro h
    have pi : c.p = 0 ∧ c.i = 0 := by
      unfold S3Core.clock at h; split_ifs at h with hi <;> constructor <;> omega
    exact lam_zero_of_translate c pi.1 pi.2
  · intro h
    obtain ⟨p0, i0⟩ := translate_of_lam_zero c h
    unfold S3Core.clock; rw [p0, i0]; simp

/-! ## The frame at the head -/

section Frame
variable {P v X V r : ℚ} {n D l H : ℕ}

theorem Z_two (v : ℚ) : Z v = v + 2 * gapOf v := by rw [Z_eq, Splits.two_gap, bit_eq]

/-- The columns: bottom (`k = D = M−2`, carry one) or `k = M−1` off the bottom
(edge and carry), with the carry 0 or 1. -/
theorem column (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) :
    (k + 2 = M v n ∧ D + 2 = M v n ∧ e = 1) ∨
      (k + 1 = M v n ∧ D + 2 ≠ M v n ∧ (e = 0 ∨ e = 1)) := by
  have wok := data.widthOK
  unfold Integration.LocalWidth at wok
  obtain ⟨-, -, -, cases⟩ := wok
  by_cases hD : D ≤ hmax v + n
  · have kD : k = D := by rw [hk]; unfold k0; omega
    have e1 : e = 1 := by
      have h := he
      rw [kD, carry_at_D data] at h
      exact_mod_cast h
    rcases cases with ⟨-, lt, -⟩ | ⟨-, -, hD1⟩ | ⟨-, -, hD2⟩
    · omega
    · right; exact ⟨by unfold M; omega, by unfold M; omega, Or.inr e1⟩
    · left; exact ⟨by unfold M; omega, by unfold M; omega, e1⟩
  · have kM : k + 1 = M v n := by rw [hk]; unfold k0 M; omega
    have nb : D + 2 ≠ M v n := by unfold M; omega
    have kl : k0 v n D ≤ k ∧ k ≤ l := by
      have := data.start; rw [hk]; unfold k0; omega
    obtain ⟨e', e'1, ce⟩ := carry_val data kl.1 kl.2
    have : e = (e' : ℤ) := by
      have h := he.trans ce
      exact_mod_cast h
    right; exact ⟨kM, nb, by omega⟩

/-- The frame's own first point is at most B (B is a witness of stage b above a). -/
theorem N_le_B (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) : fr.N ≤ fr.B := by
  have aα : fr.cA.core ≤ fr.cA.stage := by
    have h := S3Core.sj_ge fr.cA.core fr.cA.j; rwa [fr.cA.run] at h
  have aB : fr.cA.core < fr.B := aα.trans_lt (core_order data hk fr).2
  exact fr.proj.2.1.2.2 fr.B aB (witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB))

/-! ## One run: the fixed mate is eligible -/

/-- **Larger run nonempty: b is eligible.** The first step `(b, Sa)` lands on a limit in
`(v, Z_run v]`, i.e. on `Z_run v`, which has no left rank two; rank addition with mate b. -/
theorem eligible_b_of_runA (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ}
    (he : (e : ℚ) = carry v X V r n H k) (e01 : e = 0 ∨ e = 1) (hY : fr.Y = v)
    (jA : 1 ≤ fr.cA.j) : S3Core.Eligible fr.cB.core := by
  obtain ⟨s, N, pr, NB, NP, lt, lim⟩ := step_A data hk fr jA
  have hi := star_le_Zv data hk fr he e01 NB
  have a1 := sj_le_stage fr.cA jA
  have lo := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
  have eq : (Splits.sj fr.cA.core 1 + N) / 2 = v + 2 * gapOf v := by
    rw [Z_two] at hi lo; linarith
  rw [S3Core.eligible_iff fr.cB.limit]
  intro r2
  have := S3Link.midpoint_rank_two data.ih (Splits.sj_fus fr.cA.limit.1 1).1 pr NP
    (Or.inr (Or.inr r2))
  rw [eq] at this
  exact run_top_not_left_rank_two data.fv this

/-- **Smaller run nonempty, larger empty: a is eligible.** The first step `(Sb, a)` lands on
`Z_run v`; rank addition with argument a. -/
theorem eligible_a_of_runB (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ}
    (he : (e : ℚ) = carry v X V r n H k) (e01 : e = 0 ∨ e = 1) (hY : fr.Y = v)
    (jA : fr.cA.j = 0) (jB : 1 ≤ fr.cB.j) : S3Core.Eligible fr.cA.core := by
  obtain ⟨s, N, pr, NB, NP, lt, lim⟩ := step_B data hk fr jA jB
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have hi := star_le_Zv data hk fr he e01 NB
  rw [αa] at hi
  have lo := MD.run_end_le data.fv lim (hY.symm.trans_lt lt)
  have eq : (fr.cA.core + N) / 2 = v + 2 * gapOf v := by
    rw [Z_two] at hi lo; linarith
  rw [S3Core.eligible_iff fr.cA.limit]
  intro r2
  have := S3Link.midpoint_rank_two data.ih fr.cA.limit.1 pr NP (Or.inr (Or.inl r2))
  rw [eq] at this
  exact run_top_not_left_rank_two data.fv this

/-! ## Carry one, no runs: the third bullet at `Y = v` -/

/-- **`λ + ρ = 2m` at the head** (with `y = v`, `r_y = 2m`): carry one off the
bottom, no runs, `ρ = B − N`. -/
theorem head_disp (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1)
    (nb : D + 2 ≠ M v n) (hY : fr.Y = v) (jA : fr.cA.j = 0) :
    (fr.A - 1 - fr.cA.stage) + (fr.B - fr.N) = 2 * gapOf v := by
  have h := star_eq data hk fr he fr.N
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  unfold t0 at h
  rw [if_neg nb, e1, αa, y] at h
  rw [αa]
  push_cast at h
  linarith

/-- **The `λ > 0` branch: b is eligible**, from `LamEdge`. The head v is a limit
(two limit cores give rank two), so `v ≥ Z_run a` and `N = 2v − a > Sa`. The projection at `Sa`
keeps the first point N and lands at `v + b_{h(a)+2} ≤ v + λ ≤ v + 2m = Z_run v`; it is a limit
above v, hence `Z_run v`, which has no rank two, so b has none. -/
theorem eligible_b_of_lam (hle : LamEdge) (data : Integration.Local P v X V r n D l H) {k : ℕ}
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ}
    (he : (e : ℚ) = carry v X V r n H k) (e1 : e = 1) (kM : k + 1 = M v n)
    (nb : D + 2 ≠ M v n) (hY : fr.Y = v) (jA : fr.cA.j = 0) (jB : fr.cB.j = 0)
    (pos : 0 < fr.A - 1 - fr.cA.stage) : S3Core.Eligible fr.cB.core := by
  have c1 : carry v X V r n H k = 1 := by rw [← he, e1]; norm_num
  have edge := hle data hk fr hY kM c1 jA jB pos
  have disp := head_disp data hk fr he e1 nb hY jA
  have NB := N_le_B data hk fr
  have αa : fr.cA.stage = fr.cA.core := by rw [← fr.cA.run, jA, RunWords.sj_zero]
  have la := fr.cA.limit
  have lb := fr.cB.limit
  obtain ⟨-, -, -, Bv⟩ := frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have NP : fr.N ≤ P := NB.trans BP
  have y : (fr.cA.core + fr.N) / 2 = v := hY
  -- v is a limit strictly above a
  have r2 := S3Link.midpoint_rank_two data.ih la.1 fr.proj NP (Or.inl ⟨la, lb⟩)
  rw [y] at r2
  have lv : Limit v := S3Core.limit_of_rank_one r2.pred
  have aN := fr.proj.2.1.1
  have av : fr.cA.core < v := by linarith
  have Za := MD.run_end_le la.1 lv av
  rw [Z_two] at Za
  -- the successor Sa = a + m_a lies below N
  have g : gapOf fr.cA.core = 1 / 2 ^ (hmax fr.cA.core + 1) := rfl
  have sa : Splits.sj fr.cA.core 1 = fr.cA.core + gapOf fr.cA.core := by
    rw [Splits.sj_c, Splits.two_gap, g]; ring
  have gpos := gapOf_pos fr.cA.core
  have saN : Splits.sj fr.cA.core 1 < fr.N := by rw [sa]; linarith
  -- the projection at Sa has the same first point N
  have fsa := (Splits.sj_fus la.1 1).1
  have bsa : (baseOf fr.cB).val ≤ Splits.sj fr.cA.core 1 :=
    (core_order data hk fr).1.trans (lt_sj_one _).le
  obtain ⟨s', N', pr', N'B⟩ := S3Project.projection data.ih (baseOf fr.cB) fsa bsa
    (saN.trans_le NB) BP (witness fr.cB (baseOf fr.cB) (core_le_stage fr.cB))
  have fst : S3Project.First (baseOf fr.cB) (Splits.sj fr.cA.core 1) fr.N :=
    ⟨saN, fr.proj.2.1.2.1, fun z hz wz =>
      fr.proj.2.1.2.2 z ((lt_sj_one fr.cA.core).trans hz) wz⟩
  have NN : N' = fr.N := pr'.2.1.unique fst
  rw [NN] at pr'
  -- the landing point is Z_run v
  have lim' := S3Link.limit_midpoint data.ih fsa pr' NP lb
  have bitg : bit (hmax fr.cA.core + 2) = gapOf fr.cA.core / 2 := by
    rw [g, bit_eq]; ring
  have vL : v < (Splits.sj fr.cA.core 1 + fr.N) / 2 := by rw [sa]; linarith
  have lo := MD.run_end_le data.fv lim' vL
  rw [Z_two] at lo
  have hiL : (Splits.sj fr.cA.core 1 + fr.N) / 2 ≤ v + 2 * gapOf v := by
    rw [sa]; linarith
  have eq : (Splits.sj fr.cA.core 1 + fr.N) / 2 = v + 2 * gapOf v := le_antisymm hiL lo
  rw [S3Core.eligible_iff lb]
  intro rb
  have := S3Link.midpoint_rank_two data.ih fsa pr' NP (Or.inr (Or.inr rb))
  rw [eq] at this
  exact run_top_not_left_rank_two data.fv this

/-! ## HeadLevel -/

theorem A0_eq (fr : Frame P v X V H k) {R : ℚ} {K : ℕ} {d0 : ℤ} (w : Visit v R fr.Y K d0) :
    (fr.toState w).A0 = (K : ℤ) - S3Core.clock k fr.cA.p fr.cA.i - fr.cB.j := rfl

theorem B0_eq (fr : Frame P v X V H k) {R : ℚ} {K : ℕ} {d0 : ℤ} (w : Visit v R fr.Y K d0) :
    (fr.toState w).B0 = (K : ℤ) - fr.s - S3Core.clock k fr.cB.p fr.cB.i - fr.cA.j := rfl

/-- **HeadLevel from its three named inputs** (at Y = v).
Bottom: both clocks are at most `M−1` and at most one run is nonempty; a nonempty run's fixed
mate is eligible. Carry zero: the same with one unit less on each side. Carry one and edge: no
runs; `λ > 0` funds A (not a translate) and makes b eligible (`LamEdge`); `λ = 0` (A a
translate) makes a eligible and funds B (`RhoSide`). -/
theorem headLevel_of_parts (hlag : HeadLag) (hle : LamEdge) (hrho : RhoSide) : HeadLevel := by
  intro P v X V r n D l H data k hk fr e he hY hle1 hzero w
  have lag := hlag data hk fr hY
  have mA := clock_le k fr.cA.p fr.cA.i
  unfold State.Level
  rw [A0_eq, B0_eq]
  show _ ∨ (_ ∧ _ ∧ S3Core.Eligible fr.cA.core) ∨ (_ ∧ _ ∧ S3Core.Eligible fr.cB.core)
  rcases column data hk he with ⟨kM, -, e1⟩ | ⟨kM, nb, e01⟩
  · -- bottom
    have j1 := hle1 (Or.inr e1)
    rcases Nat.eq_zero_or_pos fr.cA.j with jA | jA
    · rcases Nat.eq_zero_or_pos fr.cB.j with jB | jB
      · left; constructor <;> omega
      · right; left
        exact ⟨by omega, by omega,
          eligible_a_of_runB data hk fr he (Or.inr e1) hY jA jB⟩
    · right; right
      exact ⟨by omega, by omega, eligible_b_of_runA data hk fr he (Or.inr e1) hY jA⟩
  · rcases e01 with e0 | e1
    · -- carry zero
      have j1 := hle1 (Or.inl e0)
      rcases Nat.eq_zero_or_pos fr.cA.j with jA | jA
      · rcases Nat.eq_zero_or_pos fr.cB.j with jB | jB
        · left; constructor <;> omega
        · right; left
          exact ⟨by omega, by omega,
            eligible_a_of_runB data hk fr he (Or.inl e0) hY jA jB⟩
      · right; right
        exact ⟨by omega, by omega, eligible_b_of_runA data hk fr he (Or.inl e0) hY jA⟩
    · -- carry one and edge: no runs
      obtain ⟨jA, jB⟩ := hzero e1 nb
      have c1 : carry v X V r n H k = 1 := by rw [← he, e1]; norm_num
      rcases (lam_nonneg fr).lt_or_eq with pos | zero
      · have mA' := clock_lt_of_lam_pos fr.cA pos
        right; right
        exact ⟨by omega, by omega,
          eligible_b_of_lam hle data hk fr he e1 kM nb hY jA jB pos⟩
      · obtain ⟨ea, lagB⟩ := hrho data hk fr hY kM c1 jA jB zero.symm
        right; left
        exact ⟨by omega, by omega, ea⟩

/-- **Plug-in:** the leaf `HeadRow` from the three named inputs. -/
theorem headRow_of_parts (hlag : HeadLag) (hle : LamEdge) (hrho : RhoSide) : HeadRow :=
  headRow_of_level (headLevel_of_parts hlag hle hrho)

end Frame

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.clock_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.lam_zero_of_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.translate_of_lam_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.clock_lt_of_lam_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.clock_eq_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.column
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.N_le_B
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.eligible_b_of_runA
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.eligible_a_of_runB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.head_disp
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.eligible_b_of_lam
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.headLevel_of_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel.headRow_of_parts

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headlevel
