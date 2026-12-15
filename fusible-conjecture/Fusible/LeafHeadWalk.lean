-- `LeafHeadWalk`: the leaf `Leaf_initialwalk.HeadWalk` (head walk).
module

public import Fusible.LeafInitialWalk

@[expose] public section

/-! **The head walk, split as the argument splits it.**

* The head row ("Carry with Y = v... both runs are empty and K = M"): when the
  projection is v, the walk from the head cell has no choice. `head_visit` gives the visit (time 0,
  K = M) and `head_visit_eq` shows every visit from the head cell to Y = v is that one. What is left
  is the walk-free statement `HeadRow` (margins at K = M and the run count, `head_tau`).
* The moved rows (Y ≠ v): `MovedWalk` names the two separate bounds, the time
  bound `j_A + j_B ≤ d + h₀` with `h₀` ignored steps above v and the gain bound
  `K ≥ k + h₀ + g` from the three margin bullets, with `g` = 1 (bottom, edge),
  0 (carry, e = 0) or 2 (carry, e = 1).
* Proved: `headWalk_of_parts : HeadRow → MovedWalk → HeadWalk`, `headRow_of_headWalk` (HeadRow asks
  no more than HeadWalk), and `proj_le_head` (a real visit from the head cell forces `Y ≤ v`, the
  weak form).
* Proved: the placement of `Y_* = (α+Z)/2` for any `Z ≤ B`: `star_eq`
  (`2(v−Y_*) = λ+ρ−t₀` on the frame's own sides), `lam_nonneg`, and `Y_* ≤ Sv` (M−1, e = 1),
  `Y_* ≤ S²v` with equality only at `n = 1, λ = ρ = 0` (M−1, e = 0, n ≥ 1), `Y_* ≤ Z_run v`
  (M−1, e = 0, n = 0, and bottom).

Nothing of ColumnWalkCore, CWStart, CWCarryTop or Leaf_initialwalk is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk
noncomputable section

/-! ## Visits from the head cell -/

section HeadCell
variable {P v X V : ℚ} {H k : ℕ}

/-- **A real visit from the head cell stays at or below v** (weak form). The cell over
v lies below `Sv + 1`, the walk descends, and no fusible point lies strictly between v and Sv. -/
theorem proj_le_head (fv : IsFusible v) (fr : Frame P v X V H k) {q K : ℕ} {d : ℤ}
    (re : 0 ≤ d) (w : Visit v (cellR v q) fr.Y K d) : fr.Y ≤ v := by
  obtain ⟨d', kk, t, -, -⟩ := Visit.real w re
  have h1 := trace_le2 t
  have h2 := BottomTransport.cellR_lt v q
  have h3 := CWStart.cell_ge fr.Y kk
  by_contra hle
  have hlt : v < fr.Y := not_le.mp hle
  have g : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
  exact (succ_eq fv).2 fr.Y (fusY fr) ⟨hlt, by rw [← g]; linarith⟩

/-- **The head visit**: if the projection is v, the head cell over v is a
visit at time 0 with precision `K = M`. -/
theorem head_visit (fr : Frame P v X V H k) (hY : fr.Y = v) (n : ℕ) :
    Visit v (cellR v n) fr.Y (M v n) ((0 : ℕ) : ℤ) := by
  refine ⟨cellR v n, 0, 0, 0, n, .nil _, ?_, ?_, by simp, Or.inl rfl⟩
  · rw [hY]; exact .nil _
  · rw [hY]; rfl

/-- **The head visit is the only one** ("K = M"). A visit from the head cell to Y = v is at
time 0 with `K = M`: one step leads to `R < v+1`, below the cell over v. -/
theorem head_visit_eq (fv : IsFusible v) (fr : Frame P v X V H k) (hY : fr.Y = v) {n K d : ℕ}
    {R : ℚ} (tr : CellTrace 2 (cellR v n) 1 R) (Rv : R < v + 1)
    (w : Visit v (cellR v n) fr.Y K (d : ℤ)) : d = 0 ∧ K = M v n := by
  obtain ⟨d', kk, t, hK, hd⟩ := Visit.real w (by positivity)
  have dd : d' = d := by exact_mod_cast hd.symm
  subst dd
  rw [hY] at t hK
  rcases Nat.eq_zero_or_pos d' with rfl | dpos
  · have e := t.at_end
    rw [Function.iterate_zero_apply] at e
    obtain ⟨-, nk⟩ := CWCarryTop.cell_inj fv fv e
    refine ⟨rfl, ?_⟩
    rw [hK, ← nk]; rfl
  · exfalso
    have t' := trace_split tr t dpos
    have h1 := trace_le2 t'
    have h2 := CWStart.cell_ge v kk
    linarith

/-- A moved visit (`Y ≠ v`) from the head cell takes at least one step. -/
theorem moved_pos (fv : IsFusible v) (fr : Frame P v X V H k) (hY : fr.Y ≠ v) {n K d : ℕ}
    (w : Visit v (cellR v n) fr.Y K (d : ℤ)) : 1 ≤ d := by
  obtain ⟨d', kk, t, -, hd⟩ := Visit.real w (by positivity)
  have dd : d' = d := by exact_mod_cast hd.symm
  subst dd
  rcases Nat.eq_zero_or_pos d' with rfl | dpos
  · have e := t.at_end
    rw [Function.iterate_zero_apply] at e
    exact absurd (CWCarryTop.cell_inj fv (fusY fr) e).1.symm hY
  · exact dpos

/-- **τ at the head**: `τ_v = M − k − j_A − j_B`. -/
theorem head_tau (fr : Frame P v X V H k) {n : ℕ} (w : Visit v (cellR v n) fr.Y (M v n) ((0 : ℕ) : ℤ)) :
    (fr.toState w).τ = (M v n : ℤ) - k - fr.cA.j - fr.cB.j := by
  rw [tau_toState]; push_cast; ring

end HeadCell

/-! ## The two parts of the head walk -/

/-- **The head row.** If the frame at `k₀` projects to v, the head visit (time 0,
`K = M`, `head_visit`) is at level e, and `τ_v = M − k − j_A − j_B` (`head_tau`) meets the table:
`τ_v ≥ 1` in bottom and edge, `τ_v ≥ 0` at carry zero ("Y = v rules out two nonempty runs"),
`τ_v ≥ 1` at carry one ("both runs are empty and K = M"). No walk is involved. -/
def HeadRow : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y = v →
  ∀ w : Visit v (cellR v n) fr.Y (M v n) ((0 : ℕ) : ℤ),
    (fr.toState w).Level e ∧
    (D ≤ hmax v + n → 1 ≤ (fr.toState w).τ) ∧
    (hmax v + n < D → (e = 0 → 0 ≤ (fr.toState w).τ) ∧ (e = 1 → 1 ≤ (fr.toState w).τ))

/-- **The moved rows.** If the frame at `k₀` does not project to v, the walk from
the head cell reaches the cell over Y after d steps at precision K, at level e, with the argument's
two bounds for some count `h₀` of ignored steps above v (the argument has `h₀ ≤ 2`, not needed here):

* time: `j_A + j_B ≤ d + h₀`, i.e. `d₀ ≥ −1 + j_A + j_B − h₀`;
* gain (the three bullets): `K ≥ k + h₀ + g`, with `g = 1` in bottom and edge,
  `g = 0` in carry at e = 0 and `g = 2` in carry at e = 1.

Together they give `τ_v ≥ K − k − h₀ ≥ g`, the rows of the table in head time. -/
def MovedWalk : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (K d h0 : ℕ) (w : Visit v (cellR v n) fr.Y K (d : ℤ)),
    (fr.toState w).Level e ∧
    fr.cA.j + fr.cB.j ≤ d + h0 ∧
    (D ≤ hmax v + n → k + h0 + 1 ≤ K) ∧
    (hmax v + n < D → (e = 0 → k + h0 ≤ K) ∧ (e = 1 → k + h0 + 2 ≤ K))

/-- **HeadWalk from its two parts.** Y = v: the head visit and `HeadRow`. Y ≠ v: `MovedWalk`;
`τ_v = d + K − k − j_A − j_B ≥ K − k − h₀`. -/
theorem headWalk_of_parts (hr : HeadRow) (mw : MovedWalk) : HeadWalk := by
  intro P v X V r n D l H data k hk fr e he
  by_cases hY : fr.Y = v
  · have w := head_visit fr hY n
    obtain ⟨lv, t1, t2⟩ := hr data hk fr e he hY w
    refine ⟨M v n, 0, w, lv, t1, fun hD => ?_⟩
    obtain ⟨a, c⟩ := t2 hD
    exact ⟨a, fun _ h => absurd h (by norm_num), fun h _ => c h⟩
  · obtain ⟨K, d, h0, w, lv, tm, g1, g2⟩ := mw data hk fr e he hY
    have τe : (fr.toState w).τ = (d : ℤ) + K - k - fr.cA.j - fr.cB.j := tau_toState fr w
    refine ⟨K, d, w, lv, fun hD => ?_, fun hD => ?_⟩
    · have := g1 hD; omega
    · obtain ⟨a, b⟩ := g2 hD
      exact ⟨fun h => by have := a h; omega, fun h _ => by have := b h; omega,
        fun h _ => by have := b h; omega⟩

/-- **HeadRow asks no more than HeadWalk.** At Y = v HeadWalk's visit is the head visit
(`head_visit_eq`), and τ and the level depend only on K and d. -/
theorem headRow_of_headWalk (hw : HeadWalk) : HeadRow := by
  intro P v X V r n D l H data k hk fr e he hY w
  obtain ⟨K, d, w', lv, t1, t2⟩ := hw data hk fr e he
  have tr := head_step data hk
  have Rv := start_below (v := v) (r := r) (k0_lt_M v n D)
  rw [← hk] at Rv
  obtain ⟨d0, KM⟩ := head_visit_eq data.fv fr hY tr Rv w'
  subst d0 KM
  have τe : (fr.toState w).τ = (fr.toState w').τ := rfl
  refine ⟨(level_toState fr w w' e).mpr lv, fun hD => by rw [τe]; exact t1 hD, fun hD => ?_⟩
  obtain ⟨a, -, c⟩ := t2 hD
  exact ⟨fun h => by rw [τe]; exact a h, fun h => by rw [τe]; exact c h rfl⟩

/-- **Plug-in:** `CWStart.InitialWalk` from the two parts. -/
theorem initialWalk_of_parts (hr : HeadRow) (mw : MovedWalk) : InitialWalk :=
  initialWalk (headWalk_of_parts hr mw)

/-- **Plug-in:** `ColumnWalk2`'s walk with `InitialWalk` replaced by the two
parts of the head walk. -/
theorem walk_parts (hr : HeadRow) (mw : MovedWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_headWalk (headWalk_of_parts hr mw) succ lim one joint hl hd atL

/-! ## The placement of `Y_*` -/

section Star
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- The frame's roofs are the two arm roofs in some order. -/
theorem frame_sum {k : ℕ} (fr : Frame P v X V H k) :
    fr.A + fr.B = roof (V - bit H) k + roof (X + bit H) k := by
  rcases fr.sides with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring

/-- `λ = A − 1 − α ≥ 0`: the stage α of A's ceiling core is at most `A − 1`. -/
theorem lam_nonneg {k : ℕ} (fr : Frame P v X V H k) : 0 ≤ fr.A - 1 - fr.cA.stage := by
  have := fr.cA.above; linarith

/-- **The displacement identity on the frame**: for the frame's own sides A, B, the
stage α of A, and any witness Z, `2(v − Y_*) = λ + ρ − t₀` with `Y_* = (α+Z)/2`, `λ = A−1−α`,
`ρ = B − Z`. -/
theorem star_eq (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k) (Zw : ℚ) :
    2 * (v - (fr.cA.stage + Zw) / 2) =
      (fr.A - 1 - fr.cA.stage) + (fr.B - Zw) - t0 v n D e := by
  have d := displacement data hk he fr.cA.stage Zw
  have s := frame_sum fr
  linarith

/-- **`Y_* ≤ v + t₀/2`** for every witness `Z ≤ B`: both displacements are nonnegative. -/
theorem star_le (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k) {Zw : ℚ} (ZB : Zw ≤ fr.B) :
    (fr.cA.stage + Zw) / 2 ≤ v + t0 v n D e / 2 := by
  have h := star_eq data hk fr he Zw
  have l0 := lam_nonneg fr
  linarith

theorem gap_succ (fv : IsFusible v) : gapOf (S v) = gapOf v / 2 := by
  have h := hmax_succ fv
  have g : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
  show 1 / 2 ^ (hmax (v + gapOf v) + 1) = gapOf v / 2
  rw [g, h, pow_succ 2 (hmax v + 1)]; field_simp

/-- **At M−1 with carry one, `Y_* ≤ Sv`**. -/
theorem star_le_S (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k) (e1 : e = 1)
    (nb : D + 2 ≠ M v n) {Zw : ℚ} (ZB : Zw ≤ fr.B) :
    (fr.cA.stage + Zw) / 2 ≤ S v := by
  have h := star_le data hk fr he ZB
  unfold t0 at h; rw [if_neg nb, e1] at h
  show _ ≤ v + gapOf v
  linarith

/-- **At M−1 with carry zero and n ≥ 1, `Y_* ≤ S²v`, with equality only if `n = 1` and
`λ = ρ = 0`**. -/
theorem star_le_SS (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k) (e0 : e = 0)
    (nb : D + 2 ≠ M v n) (n1 : 1 ≤ n) {Zw : ℚ} (ZB : Zw ≤ fr.B) :
    (fr.cA.stage + Zw) / 2 ≤ S (S v) ∧
      ((fr.cA.stage + Zw) / 2 = S (S v) →
        n = 1 ∧ fr.A - 1 - fr.cA.stage = 0 ∧ fr.B - Zw = 0) := by
  have h := star_eq data hk fr he Zw
  have l0 := lam_nonneg fr
  unfold t0 at h; rw [if_neg nb, e0] at h
  have ss : S (S v) = v + gapOf v + gapOf v / 2 := by
    rw [show S (S v) = S v + gapOf (S v) from rfl, gap_succ data.fv]
  have g0 := gapOf_pos v
  have wd : Integration.width v n = gapOf v / 2 ^ n := rfl
  have p2 : (2 : ℚ) ≤ 2 ^ n := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) n1
  have wle : Integration.width v n ≤ gapOf v / 2 := by
    rw [wd]; exact div_le_div_of_nonneg_left g0.le (by norm_num) p2
  refine ⟨by rw [ss]; linarith, fun eq => ?_⟩
  rw [ss] at eq
  have wq : Integration.width v n = gapOf v / 2 := by linarith
  have l1 : fr.A - 1 - fr.cA.stage = 0 := by linarith
  refine ⟨?_, l1, by linarith⟩
  by_contra hn
  have n2 : 2 ≤ n := by omega
  have p4 : (4 : ℚ) ≤ 2 ^ n := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) n2
  have : Integration.width v n ≤ gapOf v / 4 := by
    rw [wd]; exact div_le_div_of_nonneg_left g0.le (by norm_num) p4
  linarith

/-- **At M−1 with carry zero and n = 0, `Y_* ≤ Z_run v = v + 2m`**. -/
theorem star_le_Z_carry (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k) (e0 : e = 0)
    (nb : D + 2 ≠ M v n) (n0 : n = 0) {Zw : ℚ} (ZB : Zw ≤ fr.B) :
    (fr.cA.stage + Zw) / 2 ≤ Z v := by
  have h := star_le data hk fr he ZB
  unfold t0 at h; rw [if_neg nb, e0] at h
  have wd : Integration.width v n = gapOf v := by rw [n0]; show gapOf v / 2 ^ 0 = _; simp
  rw [wd] at h
  show _ ≤ v + 2 * gapOf v
  linarith

/-- **In bottom, `Y_* ≤ Z_run v = v + 2m`** (`t₀ = 4m`). -/
theorem star_le_Z_bottom (data : Integration.Local P v X V r n D l H) {k : ℕ} (hk : k = k0 v n D)
    (fr : Frame P v X V H k) {e : ℚ} (he : e = carry v X V r n H k)
    (bt : D + 2 = M v n) {Zw : ℚ} (ZB : Zw ≤ fr.B) :
    (fr.cA.stage + Zw) / 2 ≤ Z v := by
  have h := star_le data hk fr he ZB
  unfold t0 at h; rw [if_pos bt] at h
  show _ ≤ v + 2 * gapOf v
  linarith

end Star

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.proj_le_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.head_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.head_visit_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.moved_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.head_tau
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.headWalk_of_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.headRow_of_headWalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.initialWalk_of_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.walk_parts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_le_S
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_le_SS
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_le_Z_carry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk.star_le_Z_bottom

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_headwalk
