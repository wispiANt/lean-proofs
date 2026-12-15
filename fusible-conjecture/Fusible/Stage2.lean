module

public import Fusible.Big
public import Fusible.StageTransfer

@[expose] public section

/-!
# `Stage2`: `BigRows.StageFacts` (split and transfer)

It uses the small-stage base classification `SE1.chain_mem`.

* `split_of_ih`: under `IH P`, an infinite point of `(2,P)` is `Big` or has an
  exact low stage `(i,j)`. Its maximal stage exists (`orderedOmegaDerivative_profile_exists`);
  a base below `3/2` lies in `[1, 1+4g(1)) = [1,3/2)`, where `SE1.chain_mem` gives
  exactly the values `3/2 − b_(i+2) − b_(i+j+2)`.
* `transfer`: the stage of `V` reaches `R` through the legal split `P₀ = V ∼ X` and
  the window chart at `P₀`, and at the lower equality `P₀ = edge v n`
  the point `R = R₀` is a pure cell over a base at least 2.
  The split and the window position are the named
  hypothesis `FloorSplit`.

No definition is restated: `Big`, `LowStage`, `StageFacts` are `BigRows`'.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Stage2
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
open BigRows StageTransfer

noncomputable section

/-! ## Split: Big or an exact low stage -/

theorem three_halves_fusible : IsFusible (3/2 : ℚ) := by
  convert IsFusible.fuse 1 1 R2.one_fus R2.one_fus (by norm_num) using 1; norm_num

/-- The base `3/2`. -/
def omegaBaseThreeHalves : OmegaBase := ⟨3/2, three_halves_fusible, by norm_num⟩

/-- Every occupied base in `[1, 3/2)` is `3/2 − b_(i+2) − b_(i+j+2)` (SE1Struct `chain_mem` at 1). -/
theorem low_base_form {a : ℚ} (fa : IsFusible a) (a1 : 1 ≤ a) (a32 : a < 3/2) :
    ∃ i j : ℕ, a = 3/2 - bit (i+2) - bit (i+j+2) := by
  have l1 : Limit (1:ℚ) := by simpa using Theorem6.add_one_limit IsFusible.zero
  have top : (1:ℚ) + 4 * gapOf 1 = 3/2 := by rw [R2.gapOf_one]; norm_num
  obtain ⟨i, j, ha, -⟩ := SE1.chain_mem R2.one_fus (by norm_num) l1.2.2 fa a1 (by rw [top]; exact a32)
  refine ⟨i, j, ?_⟩
  rw [ha, R2.gapOf_one]
  simp only [Theorem6.bit]
  field_simp
  ring

/-- StageFacts.split (use): under `IH P` an infinite point of
`(2,P)` is Big or of some exact low stage. -/
theorem split_of_ih {P : ℚ} (ih : IH P) :
    ∀ x : ℚ, InfiniteLeftRank x → 2 < x → x < P → Big x ∨ ∃ i j, LowStage x i j := by
  intro x rank _ xP
  have ihx : IH x := fun t ft tx => ih t ft (tx.trans xP)
  obtain ⟨v, hv⟩ := orderedOmegaDerivative_profile_exists ihx rank
  by_cases big : (3/2 : ℚ) ≤ v.val
  · exact Or.inl ⟨omegaBaseThreeHalves, rfl, (hv omegaBaseThreeHalves).mpr big⟩
  · obtain ⟨i, j, e⟩ := low_base_form v.2.1 v.2.2 (lt_of_not_ge big)
    refine Or.inr ⟨i, j, v, e, (hv v).mpr le_rfl, fun h => ?_⟩
    have lt : v.val < (omegaBaseSucc v).val := lt_add_of_pos_right _ (gapOf_pos _)
    exact absurd ((hv _).mp h) (not_le_of_gt lt)

/-! ## Transfer: Big V ⇒ Big R -/

/-- The floor reduction output uses: arms `V, X` of a legal split at `P₀ ≤ P`, with `P₀`
in the half-open window `[edge v n, edge v (n+1))` over an occupied `v > 2`, and `R` the
window reference of `P₀`. Floor reduction geometry supplies it. -/
def FloorSplit (P V R : ℚ) : Prop :=
  ∃ (v : ℚ) (n : ℕ) (X P₀ : ℚ), IsFusible v ∧ 2 < v ∧ Split P₀ V X ∧
    Theorem6.edge v n ≤ P₀ ∧ P₀ < Theorem6.edge v (n+1) ∧ P₀ ≤ P ∧ ref P₀ v n = R

theorem ref_shift (P v θ : ℚ) (n : ℕ) : ref (P - θ/2) v n = ref P v n - θ := by
  unfold ref partner; ring

/-- The reference of a window bottom is `R₀ = v + 1 − b_(h(v)+n+1)`. -/
theorem ref_bottom (v : ℚ) (n : ℕ) :
    ref (Theorem6.edge v n) v n = v + 1 - bit (hmax v + n + 1) := by
  have b : bit (hmax v + n + 1) = gapOf v / 2^n := by
    unfold gapOf
    simp only [Theorem6.bit]
    rw [show hmax v + n + 1 = (hmax v + 1) + n by omega, pow_add]
    field_simp
  rw [b]
  simp only [ref, partner, Theorem6.edge, Theorem6.S, HeightBridge.S]
  ring

/-- Strict window: every stage of `V` passes through the fusion `P₀ = V ∼ X`
and the strict chart at `P₀ ≤ P` to `R = ref P₀ v n`. -/
theorem stage_strict {P P₀ V X R v : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v)
    (lo : Theorem6.edge v n < P₀) (hi : P₀ < Theorem6.edge v (n+1)) (P₀P : P₀ ≤ P)
    (sp : Split P₀ V X) (eq : ref P₀ v n = R) (b : OmegaBase) :
    OrderedOmegaDerivative b V → OrderedOmegaDerivative b R := by
  intro r
  subst eq
  exact (orderedOmegaDerivative_window_iff b ih fv lo hi P₀P).mp (r.fuse sp)

/-- Lower equality: `R₀ = v + 1 − b_(h(v)+n+1)` with `v > 2` is Big
(a pure cell over a base at least 2). -/
theorem big_bottom {v : ℚ} (fv : IsFusible v) (v2 : 2 < v) (n : ℕ) :
    Big (v + 1 - bit (hmax v + n + 1)) := by
  have hp := bottom_reference_pure fv (by linarith) n
  have b2 := bottom_reference_base_ge_two fv v2 n
  set r := v + 1 - bit (hmax v + n + 1) with hr
  have bl := Theorem6.bit_le (Nat.zero_le (hmax v + n + 1))
  have b0 : bit 0 = (1:ℚ) := by norm_num [bit]
  have fb : IsFusible (base r) := (base_spec (by linarith : (1:ℚ) ≤ r)).1
  have st := orderedOmegaDerivative_bottom omegaBaseThreeHalves (idx r) fb (by
    change (3/2:ℚ) ≤ base r; linarith)
  have edge : Theorem6.edge (base r) (idx r) = cellR (base r) (idx r) := by
    unfold Theorem6.edge cellR Theorem6.S; ring
  rw [edge, ← hp.1] at st
  exact ⟨omegaBaseThreeHalves, rfl, st⟩

/-- StageFacts.transfer, both cases of the window: Big V ⇒ Big R. -/
theorem transfer {P V R : ℚ} (ih : IH P) (floor : FloorSplit P V R) : Big V → Big R := by
  rintro ⟨b, hb, r⟩
  obtain ⟨v, n, X, P₀, fv, v2, sp, lo, hi, P₀P, eq⟩ := floor
  rcases lo.lt_or_eq with strict | bottom
  · exact ⟨b, hb, stage_strict ih fv strict hi P₀P sp eq b r⟩
  · subst bottom
    subst eq
    rw [ref_bottom]
    exact big_bottom fv v2 n

/-- `BigRows.StageFacts` from `IH P` and the floor reduction split. -/
theorem stageFacts {P V R : ℚ} (ih : IH P) (floor : FloorSplit P V R) : StageFacts P V R :=
  ⟨split_of_ih ih, transfer ih floor⟩

/-! ## On a failure: `R = r − θ`, `P₀ = P − θ/2` -/

/-- The floor split on an actual `MinimalFailure.Failed` tuple, with `r = ref P v n`,
`R = r − θ`, `θ ≥ 0`, arms `V, X` of a legal split at `P₀ = P − θ/2`, and `P₀` not below
the window bottom ("since θ ≤ f, P₀ remains in the window"). -/
theorem floorSplit_of_failed {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (h : MinimalFailure.Failed C P v F g n) {θ V X : ℚ} (θ0 : 0 ≤ θ)
    (lo : Theorem6.edge v n ≤ P - θ/2) (sp : Split (P - θ/2) V X) :
    FloorSplit P V (ref P v n - θ) := by
  have iv := h.row.iv
  have hi : P < Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge, Theorem6.S, HeightBridge.S, add_sub_cancel_left] using iv.2.2.2.2.2
  exact ⟨v, n, X, P - θ/2, iv.1, h.row.band, sp, lo, by linarith, by linarith, ref_shift P v θ n⟩

theorem transfer_of_failed {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (h : MinimalFailure.Failed C P v F g n) {θ V X : ℚ} (θ0 : 0 ≤ θ)
    (lo : Theorem6.edge v n ≤ P - θ/2) (sp : Split (P - θ/2) V X) :
    Big V → Big (ref P v n - θ) :=
  transfer h.ih (floorSplit_of_failed h θ0 lo sp)

theorem stageFacts_of_failed {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (h : MinimalFailure.Failed C P v F g n) {θ V X : ℚ} (θ0 : 0 ≤ θ)
    (lo : Theorem6.edge v n ≤ P - θ/2) (sp : Split (P - θ/2) V X) :
    StageFacts P V (ref P v n - θ) :=
  stageFacts h.ih (floorSplit_of_failed h θ0 lo sp)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Stage2

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.three_halves_fusible
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.low_base_form
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.split_of_ih
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.ref_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.ref_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.stage_strict
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.big_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.transfer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.stageFacts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.floorSplit_of_failed
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.transfer_of_failed
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Stage2.stageFacts_of_failed
