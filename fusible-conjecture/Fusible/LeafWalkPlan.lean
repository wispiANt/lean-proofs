-- `LeafWalkPlan`: the explicit shift plan of the run walk and
-- AlignReach / AlignRows from it.
module

public import Fusible.LeafVisitAlign
public import Fusible.LeafRectLag
public import Fusible.LeafHeadRow
public import Fusible.LeafEntryWitness

@[expose] public section

/-! **The walk plan.**

`LeafVisitAlign` left `AlignReach`/`AlignRows` open: the entry data, the existence of the
shift plan, and the per-step grid/successor/gain conditions (`ShiftRest`). This module builds the
plan explicitly.

* `awalk_append`, `awalk_mono`: aligned walks compose, and the tracked precision never drops.
* `erase_of_grid`: the grid and successor-choice conditions of a one-bit removal hold as soon as
  the **target** Y lies on grid c (the erased bit is the last digit of the source Y).
* `larger_run_step`, `smaller_run_step`: one successor removal off either core is an `AWalk`
  step. Its alignment comes from the visit bound (the removed bit sits one place below the moving
  core's height, `iter_S`), and its gain `c ≤ h(Y')+1` comes from (10) (`frame_hA`/`frame_hB`).
  Neither uses the clock or the lag bound.
* `larger_run_walk`, `smaller_run_walk`: the two successor runs as aligned walks, with the
  precision tracked exactly (`runPrec`).
* **Order.** The plan removes the smaller run first, at the larger core α, then the larger run at
  the smaller core b. In this order every intermediate frame has its smaller core below its larger
  core (`b ≤ β ≤ α`, `b ≤ a ≤ S^i a`), so every frame exists. In the other order the frame
  `(a, β)` need not exist (β may exceed a).
* `stage_lt_N`: `α < N` always: N has infinite rank, so the run lies below it.
* `larger_frames`: the larger run's frames are **constructed** (IH P, `S3Project.projection`),
  each with the frame's own witness N (firstness). No hypothesis.
* `smaller_frames`: the smaller run's frames are constructed from one fixed lag s₁.
* `largerErase_of_grid` / `larger_erase_grid_N`: the larger run's grid conditions follow from
  `ν(N) ≤ h(a)` and force `ν(N) ≤ h(a)+1`. `smallerErase_of_grid`: the smaller run's follow
  from `A ∈ G_{h(b)+s+1}` and `T^s A ∈ G_{h(b)}`.
* `entry_frame`: the entry lemma's witness (`entry_core`) at the frame, as a virtual frame at α.
* `plan_walk`: a `WalkPlan` (entry chain, lowering γ → β, fixed lag on the smaller run,
  per-step grid conditions) gives the aligned walk to the frame, in `d₁ + j_B + j_A` steps.
* `alignReach_of_plan`, `alignRows_of_plan`, plug-ins to MovedRows / HeadWalk / Integration.Walk. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign
noncomputable section

/-! ## 1. Aligned walks compose; precision never drops -/

/-- **Aligned walks compose** (the plan is entry, lowering, then the two runs). -/
theorem awalk_append {L : ℕ} {f g : VFrame} {p q d : ℕ} (w₁ : AWalk L f p g q d) :
    ∀ {h : VFrame} {r e : ℕ}, AWalk L g q h r e → AWalk L f p h r (e + d) := by
  induction w₁ with
  | nil f p => intro h r e w₂; exact w₂
  | larger hb hN ha al rest _ ih => intro h r e w₂; exact .larger hb hN ha al rest (ih w₂)
  | smaller ha hs hb al rest _ ih => intro h r e w₂; exact .smaller ha hs hb al rest (ih w₂)

/-- **The tracked precision never drops** along an aligned walk, by each step's gain. -/
theorem awalk_mono {L : ℕ} {f g : VFrame} {p q d : ℕ} (w : AWalk L f p g q d) : p ≤ q := by
  induction w with
  | nil => exact le_rfl
  | larger _ _ _ _ rest _ ih => obtain ⟨-, -, gain⟩ := rest; omega
  | smaller _ _ _ _ rest _ ih => obtain ⟨-, -, gain⟩ := rest; omega

/-! ## 2. The grid and successor-choice conditions -/

/-- The Y-level conditions of a one-bit removal other than the gain: the source Y on grid c,
and c its least grid if it is a successor. `ShiftRest` is this plus the gain. -/
def EraseAt (y : ℚ) (c : ℕ) : Prop :=
  EnxLimit.Grid y c ∧ (IsSucc y → ∀ j < c, ¬ EnxLimit.Grid y j)

theorem plan_bit_grid (c : ℕ) : EnxLimit.Grid (bit c) c :=
  ⟨1, by show (1 : ℚ) / 2 ^ c = ((1 : ℤ) : ℚ) / 2 ^ c; norm_num⟩

/-- **The erased bit is the last digit**. If the target y' lies on grid c and
`y − y' = b_{c+1}`, then y is on grid c+1 and on no coarser grid, so both conditions hold
(whether or not y is a successor). -/
theorem erase_of_grid {y y' : ℚ} {c : ℕ} (hY : y - y' = bit (c + 1))
    (gg : EnxLimit.Grid y' c) : EraseAt y (c + 1) := by
  have e : y = y' + bit (c + 1) := by linarith
  refine ⟨by rw [e]; exact gAdd (gUp gg (by omega)) (plan_bit_grid _), fun _ j hj hgj => ?_⟩
  have d := gSub (gUp hgj (show j ≤ c by omega)) gg
  rw [hY] at d
  exact Splits.not_grid_half c d

theorem plan_half_grid {u : ℚ} {m : ℕ} (h : EnxLimit.Grid u m) : EnxLimit.Grid (u / 2) (m + 1) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, by rw [pow_succ, div_div]⟩

theorem plan_div_grid {u : ℚ} {m : ℕ} (h : EnxLimit.Grid u m) (t : ℕ) :
    EnxLimit.Grid (u / 2 ^ t) (m + t) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, by rw [pow_add, div_div]⟩

/-! ## 3. One successor removal is an aligned step -/

theorem hmax_sj {x : ℚ} (fx : IsFusible x) (j : ℕ) : hmax (Splits.sj x j) = hmax x + j := by
  obtain ⟨e, -, h⟩ := WalkAdapter.iter_S fx j
  rw [← e]; exact h

theorem fus_sj {x : ℚ} (fx : IsFusible x) (j : ℕ) : IsFusible (Splits.sj x j) := by
  obtain ⟨e, h, -⟩ := WalkAdapter.iter_S fx j
  rw [← e]; exact h

theorem sj_le_sj (x : ℚ) {i j : ℕ} (h : i ≤ j) : Splits.sj x i ≤ Splits.sj x j := by
  unfold Splits.sj
  have h2 : (2 : ℚ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  have h3 : (2 : ℚ) / 2 ^ j ≤ 2 / 2 ^ i :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hp : (0 : ℚ) < 2 ^ (hmax x + 1) := by positivity
  have h4 := div_le_div_of_nonneg_right (sub_le_sub_left h3 2) hp.le
  linarith

/-- **Removing one successor of the larger core** is an aligned step:
`S^{i+1} a → S^i a` at the same smaller core and the same witness. The removed bit is
`b_{h(a)+i+1}`, within the visit bound of the moving core; the Y-bit is `b_{h(a)+i+2}`, and the
gain holds by (10) at the target (`h(S^i a)+1 ≤ h(Y')`). -/
theorem larger_run_step {L : ℕ} {f g h : VFrame} {p r d : ℕ} {a0 : ℚ} {i : ℕ}
    (fa0 : IsFusible a0) (hfa : f.a = Splits.sj a0 (i + 1)) (hga : g.a = Splits.sj a0 i)
    (hb : f.b = g.b) (hN : f.N = g.N) (er : EraseAt f.Y (hmax a0 + i + 1 + 1))
    (tail : AWalk L g (hmax g.Y + 1 + (p - (hmax a0 + i + 1 + 1))) h r d) :
    AWalk L f p h r (d + 1) := by
  have ha : f.a - g.a = bit (hmax a0 + i + 1) := by rw [hfa, hga]; exact Leaf_runarith.sj_succ_sub a0 i
  have hf : hmax f.a = hmax a0 + (i + 1) := by rw [hfa]; exact hmax_sj fa0 _
  have hg : hmax g.a = hmax a0 + i := by rw [hga]; exact hmax_sj fa0 _
  have gA := frame_hA g
  exact .larger hb hN ha (Or.inl (by omega)) ⟨er.1, er.2, by omega⟩ tail

/-- **Removing one successor of the smaller core** at a fixed larger
core and fixed lag s is an aligned step: the Y-bit is `b_{h(b)+i+1+s+1}`, aligned by the visit
bound of the moving core, with the gain by (10) at the target (`s+1+h(S^i b) ≤ h(Y')`). -/
theorem smaller_run_step {L : ℕ} {f g h : VFrame} {p r d : ℕ} {b0 : ℚ} {i s : ℕ}
    (fb0 : IsFusible b0) (hfb : f.b.val = Splits.sj b0 (i + 1)) (hgb : g.b.val = Splits.sj b0 i)
    (ha : f.a = g.a) (hfs : f.s = s) (hgs : g.s = s) (er : EraseAt f.Y (hmax b0 + i + 1 + s + 1))
    (tail : AWalk L g (hmax g.Y + 1 + (p - (hmax b0 + i + 1 + s + 1))) h r d) :
    AWalk L f p h r (d + 1) := by
  have hb : f.b.val - g.b.val = bit (hmax b0 + i + 1) := by
    rw [hfb, hgb]; exact Leaf_runarith.sj_succ_sub b0 i
  have hf : hmax f.b.val = hmax b0 + (i + 1) := by rw [hfb]; exact hmax_sj fb0 _
  have hg : hmax g.b.val = hmax b0 + i := by rw [hgb]; exact hmax_sj fb0 _
  have gB := frame_hB g
  have m := le_max_right (hmax (T^[g.s] g.a)) (hmax g.b.val)
  rw [← hgs] at er tail
  exact .smaller ha (hfs.trans hgs.symm) hb (Or.inl (by omega)) ⟨er.1, er.2, by omega⟩ tail

/-! ## 4. The two successor runs -/

/-- The precision tracked along a run of removals: from position i+1 to i the bit `c i` comes
off and the walk continues at `h(Y i)+1+(p − c i)`. -/
def runPrec (Y : ℕ → ℚ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | i + 1, p => runPrec Y c i (hmax (Y i) + 1 + (p - c i))

/-- **The larger run** `S^j a → a` at a fixed smaller core and witness, as an aligned
walk of j steps from any precision. -/
theorem larger_run_walk {L : ℕ} {F : ℕ → VFrame} {Y : ℕ → ℚ} {a0 N : ℚ} {B : OmegaBase} {j : ℕ}
    (fa0 : IsFusible a0) (hA : ∀ i ≤ j, (F i).a = Splits.sj a0 i) (hB : ∀ i ≤ j, (F i).b = B)
    (hN : ∀ i ≤ j, (F i).N = N) (hY : ∀ i ≤ j, (F i).Y = Y i)
    (er : ∀ i < j, EraseAt (Y (i + 1)) (hmax a0 + i + 1 + 1)) :
    ∀ i ≤ j, ∀ p, AWalk L (F i) p (F 0) (runPrec Y (fun i => hmax a0 + i + 1 + 1) i p) i := by
  intro i
  induction i with
  | zero => intro _ p; exact .nil _ p
  | succ i ih =>
    intro hi p
    have e1 : (F (i + 1)).Y = Y (i + 1) := hY _ hi
    have e0 : (F i).Y = Y i := hY _ (by omega)
    have tail := ih (by omega) (hmax (F i).Y + 1 + (p - (hmax a0 + i + 1 + 1)))
    have st := larger_run_step (L := L) (p := p) fa0 (hA _ hi) (hA _ (by omega))
      ((hB _ hi).trans (hB _ (by omega)).symm) ((hN _ hi).trans (hN _ (by omega)).symm)
      (by rw [e1]; exact er i (by omega)) tail
    rw [e0] at st
    exact st

/-- **The smaller run** `S^j b → b` at a fixed larger core and fixed lag, as an
aligned walk of j steps from any precision. -/
theorem smaller_run_walk {L : ℕ} {G : ℕ → VFrame} {Y : ℕ → ℚ} {A0 b0 : ℚ} {s j : ℕ}
    (fb0 : IsFusible b0) (hA : ∀ i ≤ j, (G i).a = A0)
    (hb : ∀ i ≤ j, (G i).b.val = Splits.sj b0 i) (hs : ∀ i ≤ j, (G i).s = s)
    (hY : ∀ i ≤ j, (G i).Y = Y i)
    (er : ∀ i < j, EraseAt (Y (i + 1)) (hmax b0 + i + 1 + s + 1)) :
    ∀ i ≤ j, ∀ p, AWalk L (G i) p (G 0) (runPrec Y (fun i => hmax b0 + i + 1 + s + 1) i p) i := by
  intro i
  induction i with
  | zero => intro _ p; exact .nil _ p
  | succ i ih =>
    intro hi p
    have e1 : (G (i + 1)).Y = Y (i + 1) := hY _ hi
    have e0 : (G i).Y = Y i := hY _ (by omega)
    have tail := ih (by omega) (hmax (G i).Y + 1 + (p - (hmax b0 + i + 1 + s + 1)))
    have st := smaller_run_step (L := L) (p := p) fb0 (hb _ hi) (hb _ (by omega))
      ((hA _ hi).trans (hA _ (by omega)).symm) (hs _ hi) (hs _ (by omega))
      (by rw [e1]; exact er i (by omega)) tail
    rw [e0] at st
    exact st

/-! ## 5. The frames of the larger run exist, with the frame's witness -/

theorem vframe_ext {f g : VFrame} (ha : f.a = g.a) (hb : f.b = g.b) (hs : f.s = g.s)
    (hN : f.N = g.N) : f = g := by
  cases f; cases g
  dsimp only at ha hb hs hN
  subst ha hb hs hN
  rfl

/-- **No changed witness on the larger run** ("a nonempty run would end at a and
contain no infinite witness even there"). The frame's witness N has infinite left rank, so it is
fusible and not a successor, and the whole successor run `S^j a` lies below it
(`Walk6.run_below_limit`): `α < N`. -/
theorem stage_lt_N {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) : fr.cA.stage < fr.N := by
  obtain ⟨-, ⟨aN, wN, -⟩, -⟩ := fr.proj
  have r : HasLeftRank 1 fr.N := wN.infinite 1
  have h := Walk6.run_below_limit fr.cA.limit.1 r.fusible r.no_succ aN fr.cA.j
  rwa [fr.cA.run] at h

/-- **The larger run's frames** ("removing the larger run leaves the witness
fixed"). Every `(S^i a, b)` with `i ≤ j_A` has a virtual frame whose witness is the frame's N
(firstness, with `α < N` from `stage_lt_N`), and the frame at `i = 0` is the frame itself. -/
theorem larger_frames {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k = k0 v n D) (fr : Frame P v X V H k) :
    ∃ F : ℕ → VFrame, F 0 = toV fr ∧ ∀ i ≤ fr.cA.j,
      (F i).a = Splits.sj fr.cA.core i ∧ (F i).b = baseOf fr.cB ∧ (F i).N = fr.N := by
  have αN := stage_lt_N fr
  have NP : fr.N ≤ P := Leaf_rectlag.frame_N_le data fr
  have ba : fr.cB.core ≤ fr.cA.core := (Leaf_headrow.core_order data hk fr).1
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  obtain ⟨-, ⟨-, wN, minN⟩, -⟩ := fr.proj
  have ex : ∀ i, ∃ f : VFrame, (i = 0 → f = toV fr) ∧ (i ≤ fr.cA.j →
      f.a = Splits.sj fr.cA.core i ∧ f.b = baseOf fr.cB ∧ f.N = fr.N) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · exact ⟨toV fr, fun _ => rfl, fun _ => ⟨(Leaf_runarith.sj_zero _).symm, rfl, rfl⟩⟩
    · by_cases hi : i ≤ fr.cA.j
      · have aiα : Splits.sj fr.cA.core i ≤ fr.cA.stage := by
          rw [← fr.cA.run]; exact sj_le_sj _ hi
        have ai : IsFusible (Splits.sj fr.cA.core i) := fus_sj fa0 i
        have a0i := S3Core.sj_ge fr.cA.core i
        have bai : (baseOf fr.cB).val ≤ Splits.sj fr.cA.core i := ba.trans a0i
        obtain ⟨s', N', pr, NN⟩ :=
          S3Project.projection data.ih (baseOf fr.cB) ai bai (lt_of_le_of_lt aiα αN) NP wN
        have hN' : N' = fr.N :=
          le_antisymm NN (minN N' (by linarith [pr.2.1.1]) pr.2.1.2.1)
        exact ⟨⟨Splits.sj fr.cA.core i, baseOf fr.cB, (baseOf fr.cB).2.2.trans bai, s', N', pr⟩,
          fun h0 => absurd h0 (by omega), fun _ => ⟨rfl, rfl, hN'⟩⟩
      · exact ⟨toV fr, fun _ => rfl, fun h => absurd h hi⟩
  choose F hF0 hF using ex
  exact ⟨F, hF0 0 rfl, hF⟩

/-- **The larger run's grid conditions from one fact** ("M ≥ m_A suffices" read on Y):
if the witness N lies on grid h(a), every removal of the larger run erases the last digit of Y. -/
theorem largerErase_of_grid {a0 N : ℚ} (fa0 : IsFusible a0) (gN : EnxLimit.Grid N (hmax a0))
    (i : ℕ) : EraseAt ((Splits.sj a0 (i + 1) + N) / 2) (hmax a0 + i + 1 + 1) := by
  have hY : (Splits.sj a0 (i + 1) + N) / 2 - (Splits.sj a0 i + N) / 2 =
      bit (hmax a0 + i + 1 + 1) := by
    rw [Theorem6.bit_succ, ← Leaf_runarith.sj_succ_sub a0 i]; ring
  refine erase_of_grid hY ?_
  have g1 : EnxLimit.Grid (Splits.sj a0 i) (hmax a0 + i) :=
    Splits.gridF (fus_sj fa0 i) (le_of_eq (hmax_sj fa0 i))
  exact plan_half_grid (gAdd g1 (gUp gN (by omega)))

/-- **The larger run's grid condition is necessary** in the weaker form `ν(N) ≤ h(a)+i+1`: an
aligned larger-run step i (its `EraseAt`) forces the witness onto grid `h(a)+i+1`. So for
`j_A > 0`, `ν(N) ≤ h(a)+1` is necessary and `ν(N) ≤ h(a)` sufficient (`largerErase_of_grid`). -/
theorem larger_erase_grid_N {a0 N : ℚ} (fa0 : IsFusible a0) {i : ℕ}
    (er : EraseAt ((Splits.sj a0 (i + 1) + N) / 2) (hmax a0 + i + 1 + 1)) :
    EnxLimit.Grid N (hmax a0 + i + 1) := by
  obtain ⟨⟨U, hU⟩, -⟩ := er
  have g2 : EnxLimit.Grid (Splits.sj a0 (i + 1) + N) (hmax a0 + i + 1) := by
    refine ⟨U, ?_⟩
    linear_combination 2 * hU
  have g1 : EnxLimit.Grid (Splits.sj a0 (i + 1)) (hmax a0 + i + 1) :=
    Splits.gridF (fus_sj fa0 _) (le_of_eq (hmax_sj fa0 _))
  have := gSub g2 g1
  rwa [add_sub_cancel_left] at this

/-- The smaller run's Y at a fixed larger core A and lag s, by the displacement formula: `Y_i = A + (S^i b + 1 − T^s A)/2^(s+1)`. -/
def smallY (A b0 : ℚ) (s i : ℕ) : ℚ := A + (Splits.sj b0 i + 1 - T^[s] A) / 2 ^ (s + 1)

/-- **The smaller run's grid conditions**: at a fixed larger core A and lag s, if
A lies on grid `h(b)+s+1` and `T^s A` on grid `h(b)`, every removal of the smaller run erases the
last digit of Y. -/
theorem smallerErase_of_grid {A b0 : ℚ} {s : ℕ} (fb0 : IsFusible b0)
    (gA : EnxLimit.Grid A (hmax b0 + s + 1)) (gT : EnxLimit.Grid (T^[s] A) (hmax b0)) (i : ℕ) :
    EraseAt (smallY A b0 s (i + 1)) (hmax b0 + i + 1 + s + 1) := by
  have hY : smallY A b0 s (i + 1) - smallY A b0 s i = bit (hmax b0 + i + 1 + s + 1) := by
    have e : smallY A b0 s (i + 1) - smallY A b0 s i =
        (Splits.sj b0 (i + 1) - Splits.sj b0 i) / 2 ^ (s + 1) := by unfold smallY; ring
    rw [e, Leaf_runarith.sj_succ_sub b0 i,
      show hmax b0 + i + 1 + s + 1 = (hmax b0 + i + 1) + (s + 1) by omega]
    simp only [bit]
    rw [pow_add]
    ring
  refine erase_of_grid (c := hmax b0 + i + 1 + s) hY ?_
  unfold smallY
  have g1 : EnxLimit.Grid (Splits.sj b0 i) (hmax b0 + i) :=
    Splits.gridF (fus_sj fb0 i) (le_of_eq (hmax_sj fb0 i))
  have num : EnxLimit.Grid (Splits.sj b0 i + 1 - T^[s] A) (hmax b0 + i) :=
    gSub (gAdd g1 (gone _)) (gUp gT (by omega))
  have q := plan_div_grid num (s + 1)
  exact gAdd (gUp gA (by omega)) (gUp q (by omega))

/-! ## 6. The entry lemma's witness as the plan's start -/

theorem frame_B_grid {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) :
    EnxLimit.Grid fr.B k := by
  rcases fr.sides with ⟨-, hB⟩ | ⟨-, hB⟩ <;> rw [hB] <;> exact (roof_spec _ k).1

/-- **The entry lemma's witness at the frame** (`entry_core`): a virtual frame at the larger
stage α with smaller core γ, `β ≤ γ ≤ α`, its witness `Z ≤ B` on grid k, and lag
`s₀ + m_B ≤ k+1`. Its Y is the entry lemma's `Y_* = (α+Z)/2`. -/
theorem entry_frame {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k = k0 v n D) (fr : Frame P v X V H k) :
    ∃ E : VFrame, E.a = fr.cA.stage ∧ fr.cB.stage ≤ E.b.val ∧ E.b.val ≤ fr.cA.stage ∧
      E.N ≤ fr.B ∧ EnxLimit.Grid E.N k ∧
      E.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 := by
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have αB : fr.cA.stage < fr.B := (Leaf_headrow.core_order data hk fr).2
  obtain ⟨γ, Z, s, βγ, γα, pr, ZB, gZ, -, sm⟩ :=
    Leaf_entrywitness.entry_core data.ih fr.cA fr.cB fr.order αB BP (frame_B_grid fr)
  have a1 : 1 ≤ fr.cA.stage := by
    have := S3Core.sj_ge fr.cA.core fr.cA.j
    rw [fr.cA.run] at this
    linarith [WalkAdapter.core_one fr.cA]
  exact ⟨⟨fr.cA.stage, γ, a1, s, Z, pr⟩, rfl, βγ, γα, ZB, gZ, sm⟩

/-- **The smaller run's frames** ("otherwise the lag stays fixed"). If every
`(α, S^i b)` with `i ≤ j_B` has the same lag s₁, each has a virtual frame at lag s₁: the roof B
has exact stage β, so it is a witness of every lower base (`OrderedOmegaDerivative.mono`),
and `b ≤ S^i b ≤ β ≤ α < B ≤ P`. -/
theorem smaller_frames {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k = k0 v n D) (fr : Frame P v X V H k)
    {s1 : ℕ} (lag : ∀ i ≤ fr.cB.j, ∀ b : OmegaBase, b.val = Splits.sj fr.cB.core i →
      S3Project.Lag b fr.cA.stage s1) :
    ∃ G : ℕ → VFrame, ∀ i ≤ fr.cB.j,
      (G i).a = fr.cA.stage ∧ (G i).b.val = Splits.sj fr.cB.core i ∧ (G i).s = s1 := by
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have αB : fr.cA.stage < fr.B := (Leaf_headrow.core_order data hk fr).2
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have b1 : 1 ≤ fr.cB.core := WalkAdapter.core_one fr.cB
  have fα : IsFusible fr.cA.stage := by rw [← fr.cA.run]; exact fus_sj fa0 _
  have α1 : 1 ≤ fr.cA.stage := by
    have := S3Core.sj_ge fr.cA.core fr.cA.j
    rw [fr.cA.run] at this
    linarith [WalkAdapter.core_one fr.cA]
  have fβ : IsFusible fr.cB.stage := by rw [← fr.cB.run]; exact fus_sj fb0 _
  have β1 : 1 ≤ fr.cB.stage := by
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    linarith
  have wβ : OrderedOmegaDerivative ⟨fr.cB.stage, fβ, β1⟩ fr.B :=
    ((fr.cB.exact_stage ⟨fr.cB.stage, fβ, β1⟩).mpr rfl).1
  have ex : ∀ i, ∃ f : VFrame, i ≤ fr.cB.j →
      f.a = fr.cA.stage ∧ f.b.val = Splits.sj fr.cB.core i ∧ f.s = s1 := by
    intro i
    by_cases hi : i ≤ fr.cB.j
    · have biβ : Splits.sj fr.cB.core i ≤ fr.cB.stage := by
        rw [← fr.cB.run]; exact sj_le_sj _ hi
      let bi : OmegaBase := ⟨Splits.sj fr.cB.core i, fus_sj fb0 i,
        b1.trans (S3Core.sj_ge fr.cB.core i)⟩
      have wi : OrderedOmegaDerivative bi fr.B := wβ.mono biβ
      obtain ⟨s', N', pr, -⟩ :=
        S3Project.projection data.ih bi fα (biβ.trans fr.order) αB BP wi
      have hs : s' = s1 := S3Project.Lag.unique pr.1 (lag i hi bi rfl)
      rw [hs] at pr
      exact ⟨⟨fr.cA.stage, bi, α1, s1, N', pr⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨toV fr, fun h => absurd h hi⟩
  choose G hG using ex
  exact ⟨G, hG⟩

/-! ## 7. The plan and the aligned walk to the frame -/

/-- **The walk plan of a frame** (entry, shifts).
* Entry: a point `x ≤ v` on a grid at most M with a chain to a virtual frame E (the entry lemma's witness,
  `entry_frame`, or the first frame at or below v), and the lowering of the smaller
  core from γ to β as an aligned walk from E to a frame `top` at `(α, β)`.
* Smaller run (frames built, `smaller_frames`): one fixed lag `s₁` on `(α, S^i b)`, `i ≤ j_B`, and its per-step grid conditions (`smallerErase_of_grid` gives them from two grids).
* Larger run (frames built, `larger_frames`; no changed witness by `stage_lt_N`):
  only its per-step grid conditions (`largerErase_of_grid` gives them from `ν(N) ≤ h(a)`). -/
structure WalkPlan {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n : ℕ) where
  x : ℚ
  g : ℕ
  E : VFrame
  top : VFrame
  p0 : ℕ
  d0 : ℕ
  L : ℕ
  q1 : ℕ
  d1 : ℕ
  s1 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  Lp : L ≤ p0
  topA : top.a = fr.cA.stage
  topB : top.b.val = fr.cB.stage
  lower : AWalk L E p0 top q1 d1
  lag : ∀ i ≤ fr.cB.j, ∀ b : OmegaBase, b.val = Splits.sj fr.cB.core i →
    S3Project.Lag b fr.cA.stage s1
  sErase : ∀ i < fr.cB.j,
    EraseAt (smallY fr.cA.stage fr.cB.core s1 (i + 1)) (hmax fr.cB.core + i + 1 + s1 + 1)
  aErase : ∀ i < fr.cA.j,
    EraseAt ((Splits.sj fr.cA.core (i + 1) + fr.N) / 2) (hmax fr.cA.core + i + 1 + 1)

/-- The precision the plan tracks at the frame: through the smaller run, then the larger run. -/
def planPrec {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {n : ℕ} (pl : WalkPlan fr n) : ℕ :=
  runPrec (fun i => (Splits.sj fr.cA.core i + fr.N) / 2)
    (fun i => hmax fr.cA.core + i + 1 + 1) fr.cA.j
    (runPrec (smallY fr.cA.stage fr.cB.core pl.s1)
      (fun i => hmax fr.cB.core + i + 1 + pl.s1 + 1) fr.cB.j pl.q1)

/-- **The plan is an aligned walk to the frame**: lowering, then the `j_B`
removals of the smaller run, then the `j_A` removals of the larger run, at the tracked
precision `planPrec`. -/
theorem plan_walk {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (pl : WalkPlan fr n) :
    AWalk pl.L pl.E pl.p0 (toV fr) (planPrec fr pl) (fr.cA.j + fr.cB.j + pl.d1) := by
  obtain ⟨F, F0, hF⟩ := larger_frames data hk fr
  obtain ⟨G, hG⟩ := smaller_frames data hk fr pl.lag
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  -- the smaller run, at α and lag s₁
  have hGY : ∀ i ≤ fr.cB.j, (G i).Y = smallY fr.cA.stage fr.cB.core pl.s1 i := by
    intro i hi
    obtain ⟨Ga, Gb, Gs⟩ := hG i hi
    rw [Leaf_runarith.disp_formula, Ga, Gb, Gs]
    rfl
  have wG := smaller_run_walk (L := pl.L) fb0 (fun i hi => (hG i hi).1)
    (fun i hi => (hG i hi).2.1) (fun i hi => (hG i hi).2.2) hGY pl.sErase fr.cB.j le_rfl pl.q1
  -- the larger run, at b with the frame's witness
  have wF := larger_run_walk (L := pl.L) (Y := fun i => (Splits.sj fr.cA.core i + fr.N) / 2)
    fa0 (fun i hi => (hF i hi).1) (fun i hi => (hF i hi).2.1) (fun i hi => (hF i hi).2.2)
    (fun i hi => by unfold VFrame.Y; rw [(hF i hi).1, (hF i hi).2.2]) pl.aErase fr.cA.j le_rfl
    (runPrec (smallY fr.cA.stage fr.cB.core pl.s1)
      (fun i => hmax fr.cB.core + i + 1 + pl.s1 + 1) fr.cB.j pl.q1)
  rw [F0] at wF
  -- the lowering ends at the top of the smaller run
  have topG : pl.top = G fr.cB.j := by
    obtain ⟨Ga, Gb, Gs⟩ := hG fr.cB.j le_rfl
    have ea : pl.top.a = (G fr.cB.j).a := pl.topA.trans Ga.symm
    have eb : pl.top.b = (G fr.cB.j).b := Subtype.ext (by rw [pl.topB, Gb, fr.cB.run])
    have l1 := pl.top.proj.1
    have f1 := pl.top.proj.2.1
    have f2 := (G fr.cB.j).proj.2.1
    rw [ea, eb] at l1 f1
    exact vframe_ext ea eb (S3Project.Lag.unique l1 (G fr.cB.j).proj.1)
      (S3Project.First.unique f1 f2)
  -- the two runs meet at (α, b)
  have link : G 0 = F fr.cA.j := by
    obtain ⟨Fa, Fb, FN⟩ := hF fr.cA.j le_rfl
    obtain ⟨Ga, Gb, Gs⟩ := hG 0 (Nat.zero_le _)
    have ea : (G 0).a = (F fr.cA.j).a := by rw [Ga, Fa, fr.cA.run]
    have eb : (G 0).b = (F fr.cA.j).b := by
      rw [Fb]; apply Subtype.ext; rw [Gb, Leaf_runarith.sj_zero]; rfl
    have l1 := (G 0).proj.1
    have l2 := (F fr.cA.j).proj.1
    have f1 := (G 0).proj.2.1
    have f2 := (F fr.cA.j).proj.2.1
    rw [ea, eb] at l1 f1
    exact vframe_ext ea eb (S3Project.Lag.unique l1 l2) (S3Project.First.unique f1 f2)
  rw [link] at wG
  have low := pl.lower
  rw [topG] at low
  exact awalk_append low (awalk_append wG wF)

/-! ## 8. AlignReach and AlignRows from the plan -/

/-- **Named input `PlanReach`**: every frame of a moved state with `Y ≠ v` has a
walk plan. -/
def PlanReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → Nonempty (WalkPlan fr n)

/-- **Named input `PlanRows`**: a walk plan whose tracked precision and step count
`d₀ + d₁ + j_B + j_A` meet the rows. -/
def PlanRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ pl : WalkPlan fr n,
    Rows fr n D e (planPrec fr pl) ((pl.d0 + (fr.cA.j + fr.cB.j + pl.d1) : ℕ) : ℤ)

theorem planReach_of_rows (h : PlanRows) : PlanReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, -⟩ := h data hk fr e he hY
  exact ⟨pl⟩

/-- **AlignReach from the plan.** -/
theorem alignReach_of_plan (h : PlanReach) : AlignReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl⟩ := h data hk fr e he hY
  exact ⟨pl.x, pl.g, pl.E, pl.p0, pl.d0, pl.L, planPrec fr pl, fr.cA.j + fr.cB.j + pl.d1,
    pl.fx, pl.x1, pl.xv, pl.gx, pl.gM, pl.chain, pl.Lp, plan_walk data hk fr pl⟩

/-- **AlignRows from the plan.** -/
theorem alignRows_of_plan (h : PlanRows) : AlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨pl, rows⟩ := h data hk fr e he hY
  exact ⟨pl.x, pl.g, pl.E, pl.p0, pl.d0, pl.L, planPrec fr pl, fr.cA.j + fr.cB.j + pl.d1,
    pl.fx, pl.x1, pl.xv, pl.gx, pl.gM, pl.chain, pl.Lp, plan_walk data hk fr pl, rows⟩

/-- **Plug-in:** MovedRows from the plan. -/
theorem movedRows_of_plan (h : PlanRows) : MovedRows :=
  movedRows_of_align (alignRows_of_plan h)

/-- **Plug-in:** HeadWalk from HeadRow and the plan. -/
theorem headWalk_of_plan (hr : HeadRow) (h : PlanRows) : HeadWalk :=
  headWalk_of_align hr (alignRows_of_plan h)

/-- **Plug-in:** `ColumnWalk2`'s walk with the moved rows from the plan. -/
theorem walk_of_plan (hr : HeadRow) (h : PlanRows) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_of_align hr (alignRows_of_plan h) succ lim one joint hl hd atL

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.awalk_append
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.awalk_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.plan_bit_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.erase_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.plan_half_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.plan_div_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.hmax_sj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.fus_sj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.sj_le_sj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.larger_run_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.smaller_run_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.larger_run_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.smaller_run_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.vframe_ext
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.stage_lt_N
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.larger_frames
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.largerErase_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.larger_erase_grid_N
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.smallerErase_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.frame_B_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.smaller_frames
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.entry_frame
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.plan_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.planReach_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.alignReach_of_plan
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.alignRows_of_plan
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.movedRows_of_plan
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.headWalk_of_plan
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan.walk_of_plan

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_walkplan
