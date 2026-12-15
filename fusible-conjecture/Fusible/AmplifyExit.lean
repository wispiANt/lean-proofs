-- `AmplifyExit`: the HigherVisit leaf AmplifyExit, with amplification at b = 1.
module

public import Fusible.HigherVisitProof
public import Fusible.S3Amplify
public import Fusible.SW
public import Fusible.R2w
public import Fusible.SE1Struct

@[expose] public section

/-! AmplifyExit from S3Amplify.amplify at b = 1.

* `last_step`: `2 ≤ x → 15/8 ≤ T x`, directly from the half-open chart
  window `[edge z i, edge z (i+1))` of x, the lower equality included. The base z of x has
  z ≥ 1, and its gap is at most 1/8 (hmax z ≥ 2 for x < 9/4; z ≥ 9/8 otherwise).
* `exit_floor`: the exit time s of a core a ≥ 2 is ≥ 1 and `15/8 ≤ T^s a < 2`.
* `amplifyExit_proved`: the leaf, under the one named input `ExitLift`
  (S3Amplify.MarkLift at the exit data, b = 1).
  `1 ≤ t` is proved: a zero-step trace would put Y on the run of a, and then the gain
  contradicts `hmax Y = hmax Y' + s` (MarkLift.top). -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open S3Amplify (MarkLift up)
noncomputable section

/-! ## The last strict step from x ≥ 2 -/

/-- On the half-open window of x (lower edge included), `T x ≥ z + 1 − gap z`. -/
theorem T_lower {x : ℚ} (one : 1 ≤ x) : base x + 1 - gapOf (base x) ≤ T x := by
  have iv := strip_spec one
  have lo := iv.2.2.2.2.1
  have eqT : T x = partner (base x) (base x + gapOf (base x)) x (idx x) := rfl
  have gpos := gapOf_pos (base x)
  have hp : (1:ℚ) ≤ 2 ^ idx x := one_le_pow₀ (by norm_num)
  have hd : gapOf (base x) / 2 ^ idx x ≤ gapOf (base x) := div_le_self gpos.le hp
  have e1 : (base x + gapOf (base x) - base x) / 2 ^ idx x = gapOf (base x) / 2 ^ idx x := by
    ring
  have e2 : partner (base x) (base x + gapOf (base x)) x (idx x)
      = 2 * x - 1 - base x - 2 * gapOf (base x) + gapOf (base x) / 2 ^ idx x := by
    unfold partner
    ring
  rw [e1] at lo
  rw [eqT, e2]
  linarith

theorem fus_nine_eighths : IsFusible (9/8 : ℚ) := by
  have h := (succ_eq R2.one_fus).1
  rw [R2.hmax_one_eq] at h
  norm_num at h
  exact h

/-- The last strict step from a point ≥ 2 lands at ≥ 15/8. Only the
half-open chart formula is used, so the lower equality `x = edge z i` is included. -/
theorem last_step {x : ℚ} (two : 2 ≤ x) : 15/8 ≤ T x := by
  have one : (1:ℚ) ≤ x := by linarith
  have low := T_lower one
  rcases lt_or_ge x (9/4) with lt | ge
  · have b1 : 1 ≤ base x := SW.base_ge one R2.one_fus (by linarith)
    have h2 : 2 ≤ hmax (base x) :=
      SW.hmax_base_ge (k := 2) one R2.one_fus (by linarith)
        (by norm_num; linarith) (gOne 2) (by rw [R2.hmax_one_eq])
    have g := SW.gap_le h2
    norm_num at g
    linarith
  · have b98 : 9/8 ≤ base x := SW.base_ge one fus_nine_eighths (by linarith)
    have h1 : 1 ≤ hmax (base x) := SE1.hmax_pos (base_spec one).1 (by linarith)
    have g := SW.gap_le h1
    norm_num at g
    linarith

/-! ## The exit orbit -/

theorem orbit_fus {P a : ℚ} {s : ℕ} (ih : IH P) (fa : IsFusible a) (aP : a < P)
    (stay : ∀ t < s, 2 ≤ T^[t] a) : ∀ t ≤ s, IsFusible (T^[t] a) ∧ T^[t] a ≤ a := by
  intro t
  induction t with
  | zero => intro _; exact ⟨fa, le_rfl⟩
  | succ t rec =>
    intro le
    obtain ⟨ft, ta⟩ := rec (by omega)
    have one : (1:ℚ) ≤ T^[t] a := by linarith [stay t (by omega)]
    rw [Function.iterate_succ_apply']
    exact ⟨membership ft (strip_spec one) (fun v fv lt => ih v fv (by linarith)),
      (T_lt one).le.trans ta⟩

/-- The exit of a core a ≥ 2: at least one step, and `15/8 ≤ T^s a` (b = 1:
"the intervening bases send each input above b, so b ≤ x < b+1", sharpened by the last step). -/
theorem exit_floor {a : ℚ} {s : ℕ} (two : 2 ≤ a) (drop : T^[s] a < 2)
    (stay : ∀ t < s, 2 ≤ T^[t] a) : 1 ≤ s ∧ 15/8 ≤ T^[s] a := by
  rcases s with _ | s
  · exact absurd (show a < 2 from drop) (not_lt.mpr two)
  · refine ⟨by omega, ?_⟩
    rw [Function.iterate_succ_apply']
    exact last_step (stay s (by omega))

/-- A pure base cell determines its base and index. -/
theorem cell_labels {y : ℚ} (fy : IsFusible y) (i : ℕ) :
    base (cellR y i) = y ∧ idx (cellR y i) = i := by
  have h := Theorem6.edge_strict y (Nat.lt_succ_self i)
  rw [L_highervisit.edge_cell y i] at h
  exact window_labels fy (le_of_eq (L_highervisit.edge_cell y i)) h

/-! ## The leaf -/

/-- **Named input (`S3Amplify`'s `MarkLift` at
b = 1).** At the exit of a core a ≥ 2 with next infinite point N, the s chart steps carry a to
x = T^s a and Y = (a+N)/2 to Y' = (x+2)/2, and their inverse lifts the window (x, Y'].
`orbit_a` is `rfl`; `exitLift_of_projection` reduces the rest to the projection identity
(10), the strict lift of the midpoint and MarkLift's three window fields. -/
def ExitLift : Prop := ∀ {P a N : ℚ} {s : ℕ}, IH P → Limit a → 2 ≤ a → a < N → N < P →
  InfiniteLeftRank N → (∀ z, a < z → InfiniteLeftRank z → N ≤ z) →
  T^[s] a < 2 → (∀ t < s, 2 ≤ T^[t] a) →
  MarkLift a (T^[s] a) ((a+N)/2) ((T^[s] a + 1 + 1)/2) s

/-- The leaf `AmplifyExit` of `HigherVisitProof`, at its exact type, under `ExitLift`. -/
theorem amplifyExit_proved (lift : ExitLift) : L_highervisit.AmplifyExit := by
  intro P a N s j k ih la two aN NP infN firstN drop stay grid
  have L := lift ih la two aN NP infN firstN drop stay
  obtain ⟨_, lo⟩ := exit_floor two drop stay
  have fx := (orbit_fus ih la.1 (by linarith) stay s le_rfl).1
  obtain ⟨d, m, path, gain⟩ := S3Amplify.amplify (b := 1) L la fx lo (.inl rfl)
    (fun _ => drop) (fun h _ => absurd h (by norm_num)) j grid
  have run := MarkGain.run_facts la.1 j
  refine ⟨d, m, ?_, path.lower (by linarith [run.2.2.1]), gain⟩
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · exfalso
    have eq : cellR ((a+N)/2) k = cellR (S^[j] a) m := path.at_end
    have l1 := cell_labels L.fY k
    have l2 := cell_labels run.1 m
    rw [eq] at l1
    have hY : (a+N)/2 = S^[j] a := l1.1.symm.trans l2.1
    have hk : k = m := l1.2.symm.trans l2.2
    rw [← hY, ← hk] at gain
    have top := L.top
    omega
  · exact pos

/-- `ExitLift` from the residual inputs of `S3Amplify.MarkLift.of_projection` at b = 1:
the midpoint is fusible, the projection identity (10) `N − a = (2 − x)/2^s`, the strict
lift of the midpoint, and MarkLift's three window fields. Everything else (`orbit_a`,
fusibility of x, `|x − 1| < 1`, `Y < P`) is proved here. -/
def ExitProjection : Prop := ∀ {P a N : ℚ} {s : ℕ}, IH P → Limit a → 2 ≤ a → a < N → N < P →
  InfiniteLeftRank N → (∀ z, a < z → InfiniteLeftRank z → N ≤ z) →
  T^[s] a < 2 → (∀ t < s, 2 ≤ T^[t] a) →
  IsFusible ((a+N)/2) ∧ N - a = (1 + 1 - T^[s] a) / 2^s ∧
  InteriorPrefix ((a+N)/2) s ((T^[s] a + 1 + 1)/2) ∧
  (∀ u, T^[s] a < u → u ≤ (T^[s] a + 1 + 1)/2 → Limit u →
    Limit (up ((a+N)/2) ((T^[s] a + 1 + 1)/2) s u)) ∧
  (∀ u, T^[s] a < u → u ≤ (T^[s] a + 1 + 1)/2 → Limit u →
    hmax (up ((a+N)/2) ((T^[s] a + 1 + 1)/2) s u) = hmax u + s) ∧
  (∀ u q, T^[s] a < u → u ≤ (T^[s] a + 1 + 1)/2 → Limit u → hmax u < q →
    hmax (T^[s] a) < q →
    hmax (up ((a+N)/2) ((T^[s] a + 1 + 1)/2) s (u - bit q)) = hmax (u - bit q) + s)

theorem exitLift_of_projection (proj : ExitProjection) : ExitLift := by
  intro P a N s ih la two aN NP infN firstN drop stay
  obtain ⟨fY, hN, liftY, lim, hgt, dep⟩ := proj ih la two aN NP infN firstN drop stay
  obtain ⟨_, lo⟩ := exit_floor two drop stay
  have fx := (orbit_fus ih la.1 (by linarith) stay s le_rfl).1
  have leg : |T^[s] a - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact S3Amplify.MarkLift.of_projection ih (by linarith) fY rfl hN liftY rfl fx R2.one_fus
    leg lim hgt dep

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.T_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.last_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.orbit_fus
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.exit_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.cell_labels
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.amplifyExit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_amplifyexit.exitLift_of_projection
