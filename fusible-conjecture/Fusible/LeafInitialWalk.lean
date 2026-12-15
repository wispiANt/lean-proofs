-- `LeafInitialWalk`: the leaf `CWStart.InitialWalk` of `ColumnWalk2`
-- (the walk table).
module

public import Fusible.ColumnWalk2

@[expose] public section

/-! **The initial walk.** The argument starts the base walk at the head v with precision M
and elapsed time `d₀ = d_v − 1`, where `d_v` counts from v (heads).

* Named: `HeadWalk`, the walk measured from the head cell over v (index n, so `K = M`
  there, `d = d_v`), with the table in those coordinates (τ larger by one).
* Proved: `head_step` (the head cell is one step before `R₀ = R_{k₀}`),
  `shift_down` (a visit from the head cell at time d is a visit from R₀ at time d−1, and it is
  real or the head v itself, by cell injectivity), `initialWalk : HeadWalk → InitialWalk`, and
  the converse `headWalk_of : InitialWalk → HeadWalk`, so `HeadWalk` asks exactly what the leaf
  asks.
* Proved: the displacement identity at the first column:
  `A + B = c + r + (2−e) b_k − ξ` read as `2(v − Y_*) = λ + ρ − t₀` with
  `t₀ = 2m + 2(1−e)d` at M−1 and `4m` at M−2 in bottom.

Nothing of ColumnWalkCore, CWStart, CWCarryTop or ColumnWalk2 is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart
noncomputable section

/-! ## The named input: the walk from the head cell -/

/-- **Walk start from the head.** For the frame at the first column `k₀`
(M−2 in bottom, M−1 otherwise) with carry `e = e_{k₀}`, the base walk started at the head cell
over v (index n, precision M) reaches the cell over the projection Y after `d = d_v`
steps at precision K, at level e, with the table written with
`τ_v = τ + 1` (time counted from v):

| Case | e | τ_v ≥ |
|---|---|---|
| Bottom, Edge (`D ≤ h(v)+n`) | 1 | 1 |
| Carry | 0 | 0 |
| Carry, the walk leaves v (`d ≥ 1`, i.e. Y < v) | 1 | 2 |
| Carry, still at v (`d = 0`, i.e. Y = v, K = M) | 1 | 1 | -/
def HeadWalk : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k →
  ∃ (K d : ℕ) (w : Visit v (cellR v n) fr.Y K (d : ℤ)),
    (fr.toState w).Level e ∧
    (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D →
      (e = 0 → 0 ≤ (fr.toState w).τ) ∧
      (e = 1 → 1 ≤ d → 2 ≤ (fr.toState w).τ) ∧
      (e = 1 → d = 0 → 1 ≤ (fr.toState w).τ))

/-! ## The head cell and the walk start -/

section Head
variable {P v X V r : ℚ} {n D l H : ℕ}

theorem k0_lt_M (v : ℚ) (n D : ℕ) : k0 v n D < M v n :=
  lt_of_le_of_lt (min_le_right _ _) (by unfold M; omega)

/-- **The head cell over v is one step before `R_{k₀} = R₀`**. -/
theorem head_step (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D) :
    CellTrace 2 (cellR v n) 1 (refAt v r n k) := by
  have kM : k ≤ M v n := by rw [hk]; exact (k0_lt_M v n D).le
  have e : T (cellR v n) = refAt v r n k := by
    rw [CWCarryTop.T_head data.fv, CWCarryTop.refAt_head data kM,
      show hmax v + n + 1 = M v n by unfold M; omega]
  have h2 : (2 : ℚ) ≤ cellR v n := by
    have := CWCarryTop.cell_ge (v := v) n; linarith [data.band]
  exact .step h2 (by rw [e]; exact .nil _)

end Head

section Shift
variable {P v X V : ℚ} {H k : ℕ}

theorem fusY (fr : Frame P v X V H k) : IsFusible fr.Y := fr.proj.2.2.2.2.2.1

/-- The τ of a frame's state depends only on K and d₀. -/
theorem tau_toState (fr : Frame P v X V H k) {R : ℚ} {K : ℕ} {d0 : ℤ} (w : Visit v R fr.Y K d0) :
    (fr.toState w).τ = d0 + K - k - fr.cA.j - fr.cB.j := rfl

/-- The level of a frame's state depends only on K. -/
theorem level_toState (fr : Frame P v X V H k) {R R' : ℚ} {K : ℕ} {d0 d0' : ℤ}
    (w : Visit v R fr.Y K d0) (w' : Visit v R' fr.Y K d0') (e : ℤ) :
    (fr.toState w).Level e ↔ (fr.toState w').Level e := Iff.rfl

/-- **From the head cell to the walk start.** A visit from the head cell over v at time d is a
visit from the next point R at time `d − 1`; either the walk left the head cell (`d ≥ 1`, a real
visit) or it is still there, and then Y = v by cell injectivity (the head, time −1). -/
theorem shift_down (fv : IsFusible v) (fr : Frame P v X V H k) {R : ℚ} {q K d : ℕ}
    (tr : CellTrace 2 (cellR v q) 1 R) (w : Visit v (cellR v q) fr.Y K (d : ℤ)) :
    ∃ w' : Visit v R fr.Y K ((d : ℤ) - 1), 1 ≤ d ∨ (d = 0 ∧ fr.Y = v) := by
  obtain ⟨d', kk, t, hK, hd⟩ := Visit.real w (by positivity)
  have dd : d' = d := by exact_mod_cast hd.symm
  subst dd
  rcases Nat.eq_zero_or_pos d' with rfl | dpos
  · have e := t.at_end
    rw [Function.iterate_zero_apply] at e
    obtain ⟨Yv, -⟩ := CWCarryTop.cell_inj (fusY fr) fv e.symm
    exact ⟨⟨cellR v q, 1, 0, q, kk, tr, t, hK, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
      Or.inr ⟨rfl, Yv⟩⟩
  · have t' := trace_split tr t dpos
    exact ⟨⟨R, 0, d' - 1, 0, kk, .nil _, t', hK, by omega, Or.inl rfl⟩, Or.inl dpos⟩

/-- **From the walk start back to the head cell.** A real visit from R at time d₀ is a visit
from the head cell at time `d₀ + 1`. -/
theorem shift_up_real {v : ℚ} {Y R : ℚ} {q K : ℕ} {d0 : ℤ} (tr : CellTrace 2 (cellR v q) 1 R)
    (w : Visit v R Y K d0) (re : 0 ≤ d0) :
    ∃ d : ℕ, (d : ℤ) = d0 + 1 ∧ Visit v (cellR v q) Y K (d : ℤ) := by
  obtain ⟨d', kk, t, hK, hd⟩ := Visit.real w re
  refine ⟨1 + d', by rw [hd]; push_cast; ring, ?_⟩
  exact ⟨cellR v q, 0, 1 + d', 0, kk, .nil _, tr.append t, hK, by simp, Or.inl rfl⟩

end Shift

/-! ## InitialWalk from the head walk, and back -/

/-- **`CWStart.InitialWalk` from `HeadWalk`.** The head step (`head_step`) and
`shift_down` turn the walk from v into a visit from `R_{k₀}` with τ less by one; it is real or
the head v at time −1 (`Real ∨ Top`), and the table follows row by row. -/
theorem initialWalk (hw : HeadWalk) : InitialWalk := by
  intro P v X V r n D l H data k hk fr e he
  obtain ⟨K, d, w, lv, t1, t2⟩ := hw data hk fr e he
  obtain ⟨w', hd⟩ := shift_down data.fv fr (head_step data hk) w
  have τe : (fr.toState w').τ = (fr.toState w).τ - 1 := by
    rw [tau_toState, tau_toState]; ring
  have rt : (fr.toState w').Real ∨ (fr.toState w').Top := by
    rcases hd with h1 | ⟨h0, Yv⟩
    · left; show (0 : ℤ) ≤ (d : ℤ) - 1; omega
    · right; exact ⟨Yv, by show (d : ℤ) - 1 = -1; omega⟩
  refine ⟨K, (d : ℤ) - 1, w', (level_toState fr w' w e).mpr lv, rt, ?_, ?_⟩
  · intro hD; have := t1 hD; omega
  · intro hD
    obtain ⟨a, b, c⟩ := t2 hD
    refine ⟨fun h => by have := a h; omega, fun h re => ?_, fun h tp => ?_⟩
    · have d1 : 1 ≤ d := by
        have : (0 : ℤ) ≤ (d : ℤ) - 1 := re
        omega
      have := b h d1; omega
    · have d0 : d = 0 := by
        have : (d : ℤ) - 1 = -1 := tp.2
        omega
      have := c h d0; omega

/-- **The converse: `HeadWalk` asks no more than `InitialWalk`.** A real visit from `R_{k₀}` is a
visit from the head cell one step later (`shift_up_real`); a head visit (Y = v, d₀ = −1) has
`K = M` (`CWCarryTop.head_K`) and is the head cell itself at time 0. -/
theorem headWalk_of (iw : InitialWalk) : HeadWalk := by
  intro P v X V r n D l H data k hk fr e he
  obtain ⟨K, d0, w, lv, rt, t1, t2⟩ := iw data hk fr e he
  have tr := head_step data hk
  have kM : k ≤ M v n := by rw [hk]; exact (k0_lt_M v n D).le
  rcases rt with re | tp
  · obtain ⟨d, hd, w'⟩ := shift_up_real tr w re
    have τe : (fr.toState w').τ = (fr.toState w).τ + 1 := by
      rw [tau_toState, tau_toState, hd]; ring
    refine ⟨K, d, w', (level_toState fr w' w e).mpr lv, fun hD => ?_, fun hD => ?_⟩
    · have := t1 hD; omega
    · obtain ⟨a, b, -⟩ := t2 hD
      have re' : (0 : ℤ) ≤ d0 := re
      refine ⟨fun h => by have := a h; omega, fun h _ => by have := b h re; omega,
        fun _ h0 => ?_⟩
      exfalso; rw [h0] at hd; push_cast at hd; omega
  · obtain ⟨hKM, -⟩ := CWCarryTop.head_K data kM (fr.toState w) tp
    have Yv : fr.Y = v := tp.1
    have d0e : d0 = -1 := tp.2
    have hK : K = hmax fr.Y + 1 + n := by
      have : K = M v n := hKM; rw [Yv, this]; rfl
    have w' : Visit v (cellR v n) fr.Y K ((0 : ℕ) : ℤ) := by
      refine ⟨cellR v n, 0, 0, 0, n, .nil _, ?_, hK, by simp, Or.inl rfl⟩
      rw [Yv]; exact .nil _
    have τe : (fr.toState w').τ = (fr.toState w).τ + 1 := by
      rw [tau_toState, tau_toState, d0e]; push_cast; ring
    refine ⟨K, 0, w', (level_toState fr w' w e).mpr lv, fun hD => ?_, fun hD => ?_⟩
    · have := t1 hD; omega
    · obtain ⟨a, -, c⟩ := t2 hD
      exact ⟨fun h => by have := a h; omega, fun _ h1 => absurd h1 (by norm_num),
        fun h _ => by have := c h tp; omega⟩

/-- `HeadWalk` and `InitialWalk` are equivalent. -/
theorem headWalk_iff : HeadWalk ↔ InitialWalk := ⟨initialWalk, headWalk_of⟩

/-- **Plug-in check:** `ColumnWalk2`'s walk with `InitialWalk` replaced by
`HeadWalk`. -/
theorem walk_headWalk (hw : HeadWalk) (succ : CWSingle.SuccStage) (lim : CWSingle.LimitMove)
    (one : CWDouble.OneMove) (joint : CWDouble.JointMove) (hl : ColumnWalk2.HeadLimit)
    (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  ColumnWalk2.walk_leaves (initialWalk hw) succ lim one joint hl hd atL

/-! ## The displacement identity at the first column -/

section Displacement
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- The carry relation before M: `A + B = c + R₀ + (2−e) b_k` with `c + r = X + V`,
written in v, `m = gapOf v` and `d = width v n`. -/
theorem roof_sum_before (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k < M v n)
    {e : ℚ} (he : e = carry v X V r n H k) :
    roof (V - bit H) k + roof (X + bit H) k =
      2 * v + 1 + 2 * gapOf v - 2 * Integration.width v n + (2 - e) * bit k := by
  have bp := bit_pos k
  have ref : refAt v r n k = v + 1 - Integration.width v n := by
    unfold refAt R0; rw [if_neg (by omega)]
  have hZ : Z v = v + 2 * gapOf v := rfl
  have sum := data.sum
  unfold carry at he
  rw [ref] at he
  have q : (roof (V - bit H) k + roof (X + bit H) k - (X + V - r + (v + 1 - Integration.width v n)))
      = (2 - e) * bit k := by
    rw [he, sub_sub_cancel, div_mul_cancel₀ _ bp.ne']
  rw [hZ] at sum
  linear_combination q + sum

/-- The constant `t₀`: `2m + 2(1−e)d` at M−1, `4m` at M−2 in bottom. -/
def t0 (v : ℚ) (n D : ℕ) (e : ℚ) : ℚ :=
  if D + 2 = M v n then 4 * gapOf v else 2 * gapOf v + 2 * (1 - e) * Integration.width v n

/-- **The displacement identity.** At the first column, for any stage α and
witness Z, with `Y_* = (α+Z)/2`, `λ = A−1−α`, `ρ = B−Z`: `2(v − Y_*) = λ + ρ − t₀`. -/
theorem displacement (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    {e : ℚ} (he : e = carry v X V r n H k) (α Zw : ℚ) :
    2 * (v - (α + Zw) / 2) =
      (roof (V - bit H) k - 1 - α) + (roof (X + bit H) k - Zw) - t0 v n D e := by
  have s := roof_sum_before data (by rw [hk]; exact k0_lt_M v n D) he
  have wb : Integration.width v n = bit (M v n) := width_bit v n
  have wok := data.widthOK
  unfold Integration.LocalWidth at wok
  obtain ⟨-, -, -, cases⟩ := wok
  unfold t0
  rcases cases with ⟨-, lt, -⟩ | ⟨-, n1, hD⟩ | ⟨-, n0, hD⟩
  · -- carry: k = M−1
    have kk : k + 1 = M v n := by rw [hk]; unfold k0 M; omega
    have b2 : bit k = 2 * Integration.width v n := by
      rw [wb, ← kk, Theorem6.bit_succ]; ring
    rw [if_neg (by unfold M; omega)]
    rw [b2] at s; linear_combination (-1 : ℚ) * s
  · -- edge: k = D = M−1
    have kk : k + 1 = M v n := by rw [hk]; unfold k0 M; omega
    have b2 : bit k = 2 * Integration.width v n := by
      rw [wb, ← kk, Theorem6.bit_succ]; ring
    rw [if_neg (by unfold M; omega)]
    rw [b2] at s; linear_combination (-1 : ℚ) * s
  · -- bottom: k = D = M−2, n = 0, e = 1, d = m
    subst n0
    have kD : k = D := by rw [hk]; unfold k0; omega
    have e1 : e = 1 := by rw [he, kD, carry_at_D data]
    have kk : k + 2 = M v 0 := by rw [kD]; unfold M; omega
    have b4 : bit k = 4 * Integration.width v 0 := by
      rw [wb, ← kk, show k + 2 = (k + 1) + 1 by ring, Theorem6.bit_succ, Theorem6.bit_succ]; ring
    have dm : Integration.width v 0 = gapOf v := by unfold Integration.width; simp
    rw [if_pos (by unfold M; omega)]
    rw [b4, dm, e1] at s; linear_combination (-1 : ℚ) * s

end Displacement

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.head_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.shift_down
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.shift_up_real
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.initialWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.headWalk_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.headWalk_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.walk_headWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.roof_sum_before
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk.displacement

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_initialwalk
