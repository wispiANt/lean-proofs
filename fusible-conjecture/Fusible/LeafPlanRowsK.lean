-- `LeafPlanRowsK`: the plan of PlanRowsK built from argument-level step data, with the
-- tracked precision explicit and bounded.
module

public import Fusible.LeafPlanRowsJ

@[expose] public section

/-! **PlanRowsK: the plan construction.**

`LeafPlanRowsJ` proved the count of a `WalkPlanK` (`planK_reach`: one per retained run step, resets
included). This module builds the plan itself from argument-level data and makes its final
precision explicit.

* **Counts are free.** Every tracked count of the plan is set to 0. `planK_reach` still gives
  the final count `c1 + iB + iA`, because a reach of a lower occupied point comes after a reach
  of a higher one (`reach_later`). So no step needs its own count.
* **Steps.** Each smaller-run step is a last-digit erasure at an
  unchanged lag (`OneS`) or, otherwise, a fresh reach of the new frame from v at a stated
  precision `rS i` (the reset after a lag increase: `rS i = 2M − s_current + 2`). Each larger-run step is a last-digit erasure at the fixed witness (`OneA`) or
  a fresh reach at `rA i`. `PlanSteps` holds exactly this, with the entry and the first
  retained frame R0 as in `WalkPlanK`.
* **The precision is explicit** (`PlanSteps.ps`, `PlanSteps.pa`, `PlanSteps.prec`): a one-bit
  step gives `h(Y')+1+(p−c)`, a reset gives its own precision. `planK_of_steps` builds the
  `WalkPlanK` with these sequences (no hypothesis beyond the fields).
* **Entry by grid visit** ("on entry at or below v use grid visit from v"):
  `grid_entry` makes R0 itself the entry, at precision M and count 0, from `R0.Y ≤ v` and R0 on
  grid M.
* **Precision bounds, proved from (10).** A one-bit step never lowers the precision: its cut
  c is at most `h(Y')+1` on both runs (`stepS_cut`, `stepA_cut`, from `frame_hB`, `frame_hA`).
  Hence `prec_floor` (the final precision is at least the least of q1 and the reset
  precisions) and `prec_gain` (with one-bit steps only, it is at least
  `q1 + Σ gS + Σ gA`, the per-step gains `h(Y_i)+1−c_i`). The "one per departure"
   is exactly `gS i ≥ 1`, `gA i ≥ 1`.
* **What is left** is the rows at the explicit precision: `StepRows` (general), or its
  fixed-lag specialisation `GainRows` with entry by grid visit. Both give `PlanRowsK`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
noncomputable section

/-! ## 1. Precision along a run, read from the top -/

/-- Precision k steps below the top position j (top precision q); `f i p` is the precision at
position i from precision p at position i+1. -/
def dn (j q : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => q
  | k + 1 => f (j - (k + 1)) (dn j q f k)

/-- Precision at position i of a run whose top is j. -/
def posPrec (j q : ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := dn j q f (j - i)

theorem posPrec_above {j q : ℕ} {f : ℕ → ℕ → ℕ} {i : ℕ} (h : j ≤ i) : posPrec j q f i = q := by
  unfold posPrec
  rw [show j - i = 0 by omega]
  rfl

theorem posPrec_step {j q : ℕ} {f : ℕ → ℕ → ℕ} {i : ℕ} (hi : i < j) :
    posPrec j q f i = f i (posPrec j q f (i + 1)) := by
  unfold posPrec
  rw [show j - i = (j - (i + 1)) + 1 by omega]
  show f (j - ((j - (i + 1)) + 1)) (dn j q f (j - (i + 1))) = f i (dn j q f (j - (i + 1)))
  rw [show j - ((j - (i + 1)) + 1) = i by omega]

/-- A floor kept by every step is kept along the run. -/
theorem posPrec_floor {j q L : ℕ} {f : ℕ → ℕ → ℕ} (hq : L ≤ q)
    (hf : ∀ i < j, ∀ p, L ≤ p → L ≤ f i p) : ∀ i, L ≤ posPrec j q f i := by
  have key : ∀ k i, j - i = k → L ≤ posPrec j q f i := by
    intro k
    induction k with
    | zero => intro i e; rw [posPrec_above (by omega)]; exact hq
    | succ k ih =>
      intro i e
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact hf i hij _ (ih (i + 1) (by omega))
  exact fun i => key _ i rfl

/-- Gains add up along the run. -/
theorem posPrec_gain {j q : ℕ} {f : ℕ → ℕ → ℕ} (gn : ℕ → ℕ)
    (hf : ∀ i < j, ∀ p, p + gn i ≤ f i p) :
    ∀ i ≤ j, q + ∑ t ∈ Finset.Ico i j, gn t ≤ posPrec j q f i := by
  have key : ∀ k i, j - i = k → i ≤ j → q + ∑ t ∈ Finset.Ico i j, gn t ≤ posPrec j q f i := by
    intro k
    induction k with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      rw [Finset.Ico_self, Finset.sum_empty, posPrec_above le_rfl, Nat.add_zero]
    | succ k ih =>
      intro i e hi
      have hij : i < j := by omega
      have r := ih (i + 1) (by omega) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot hij, posPrec_step hij]
      have := hf i hij (posPrec j q f (i + 1))
      omega
  exact fun i hi => key _ i rfl hi

/-! ## 2. The step data -/

/-- The larger run's Y at position i (witness N fixed, `larger_frames`). -/
def yA {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (i : ℕ) : ℚ :=
  (Splits.sj fr.cA.core i + fr.N) / 2

/-- The cut of smaller step i (from `S^{i+1} b` to `S^i b`): `h(b)+i+1+s_i+1`. -/
def cutS {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (G : ℕ → VFrame) (i : ℕ) : ℕ :=
  hmax fr.cB.core + i + 1 + (G i).s + 1

/-- The cut of larger step i (from `S^{i+1} a` to `S^i a`): `h(a)+i+1+1`. -/
def cutA {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (i : ℕ) : ℕ :=
  hmax fr.cA.core + i + 1 + 1

/-- **Smaller step i is a one-bit removal**: the lag is unchanged and
the removed bit is the last digit of the source Y. -/
def OneS {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (G : ℕ → VFrame) (i : ℕ) : Prop :=
  (G (i + 1)).s = (G i).s ∧ EraseAt (G (i + 1)).Y (cutS fr G i)

/-- **Larger step i is a one-bit removal**: the removed bit is the last
digit of the source Y (witness N kept). -/
def OneA {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (i : ℕ) : Prop :=
  EraseAt (yA fr (i + 1)) (cutA fr i)

/-- Smaller-run precision update: one-bit, else the reset precision. -/
def fS {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (G : ℕ → VFrame) (rS : ℕ → ℕ)
    (i p : ℕ) : ℕ :=
  open Classical in
  if OneS fr G i then hmax (G i).Y + 1 + (p - cutS fr G i) else rS i

/-- Larger-run precision update: one-bit, else the reset precision. -/
def fA {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (rA : ℕ → ℕ) (i p : ℕ) : ℕ :=
  open Classical in
  if OneA fr i then hmax (yA fr i) + 1 + (p - cutA fr i) else rA i

/-- **The plan's step data**. The entry and the first retained
frame R0 are those of `WalkPlanK`. Each smaller step i < iB is a one-bit removal (`OneS`) or a
fresh reach of `(α, S^i b)` from v at precision `rS i` (after a lag increase,
`rS i = 2M − s_current + 2`). Each larger step i < iA is a one-bit removal (`OneA`) or a fresh
reach of `(S^i a, b)` at precision `rA i`. No counts are asked. -/
structure PlanSteps {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (n : ℕ) where
  x : ℚ
  g : ℕ
  E : VFrame
  p0 : ℕ
  d0 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  iA : ℕ
  iB : ℕ
  hiA : iA ≤ fr.cA.j
  hiB : iB ≤ fr.cB.j
  side : iA = fr.cA.j ∨ iB = 0
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core iA
  R0b : R0.b.val = Splits.sj fr.cB.core iB
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  rS : ℕ → ℕ
  rA : ℕ → ℕ
  sAlt : ∀ i < iB, OneS fr G i ∨ ∃ c, Reach v n (G i).Y (rS i) c
  aAlt : ∀ i < iA, OneA fr i ∨ ∃ c, Reach v n (yA fr i) (rA i) c

namespace PlanSteps
variable {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k}

/-- Tracked precision on the smaller run (top iB at q1). -/
def ps (st : PlanSteps fr n) : ℕ → ℕ := posPrec st.iB st.q1 (fS fr st.G st.rS)

/-- Tracked precision on the larger run (top iA at the smaller run's end). -/
def pa (st : PlanSteps fr n) : ℕ → ℕ := posPrec st.iA (st.ps 0) (fA fr st.rA)

/-- **The plan's final precision** at the frame. -/
def prec (st : PlanSteps fr n) : ℕ := st.pa 0

end PlanSteps

/-! ## 3. The construction -/

/-- **The plan from its step data**. All counts are 0; the
count comes from `planK_reach`. -/
def planK_of_steps {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n) :
    WalkPlanK fr n where
  x := st.x
  g := st.g
  E := st.E
  p0 := st.p0
  d0 := st.d0
  fx := st.fx
  x1 := st.x1
  xv := st.xv
  gx := st.gx
  gM := st.gM
  chain := st.chain
  iA := st.iA
  iB := st.iB
  hiA := st.hiA
  hiB := st.hiB
  R0 := st.R0
  R0a := st.R0a
  R0b := st.R0b
  q1 := st.q1
  c1 := st.c1
  lower := st.lower
  G := st.G
  hGa := st.hGa
  hGb := st.hGb
  ps := st.ps
  cs := fun _ => 0
  pa := st.pa
  ca := fun _ => 0
  start := by
    rcases st.side with h | h
    · refine Or.inl ⟨h, ?_, Nat.zero_le _⟩
      show posPrec st.iB st.q1 _ st.iB ≤ st.q1
      rw [posPrec_above le_rfl]
    · refine Or.inr ⟨h, ?_, Nat.zero_le _⟩
      show posPrec st.iA (st.ps 0) _ st.iA ≤ st.q1
      rw [posPrec_above le_rfl]
      show posPrec st.iB st.q1 _ 0 ≤ st.q1
      rw [posPrec_above (by omega)]
  sStep := by
    intro i hi
    show RunStep v n (st.G (i + 1)).Y (st.G i).Y (cutS fr st.G i) ((st.G (i + 1)).s = (st.G i).s)
      (posPrec st.iB st.q1 (fS fr st.G st.rS) (i + 1)) 0
      (posPrec st.iB st.q1 (fS fr st.G st.rS) i) 0
    rw [posPrec_step hi]
    rcases st.sAlt i hi with h | ⟨c, re⟩
    · unfold fS
      rw [if_pos h]
      exact Or.inl ⟨h.1, h.2, le_rfl, Nat.zero_le _⟩
    · by_cases h : OneS fr st.G i
      · unfold fS
        rw [if_pos h]
        exact Or.inl ⟨h.1, h.2, le_rfl, Nat.zero_le _⟩
      · unfold fS
        rw [if_neg h]
        exact Or.inr (Or.inr (re.weaken le_rfl (Nat.zero_le _)))
  aTop := by
    refine ⟨?_, le_rfl⟩
    show posPrec st.iA (st.ps 0) _ fr.cA.j ≤ st.ps 0
    rw [posPrec_above st.hiA]
  aStep := by
    intro i hi
    show RunStep v n (yA fr (i + 1)) (yA fr i) (cutA fr i) True
      (posPrec st.iA (st.ps 0) (fA fr st.rA) (i + 1)) 0
      (posPrec st.iA (st.ps 0) (fA fr st.rA) i) 0
    rw [posPrec_step hi]
    by_cases h : OneA fr i
    · unfold fA
      rw [if_pos h]
      exact Or.inl ⟨trivial, h, le_rfl, Nat.zero_le _⟩
    · unfold fA
      rw [if_neg h]
      rcases st.aAlt i hi with h' | ⟨c, re⟩
      · exact absurd h' h
      · exact Or.inr (Or.inr (re.weaken le_rfl (Nat.zero_le _)))

theorem planK_of_steps_pa {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k}
    (st : PlanSteps fr n) :
    (planK_of_steps st).pa 0 = st.prec ∧ (planK_of_steps st).ca 0 = 0 ∧
      (planK_of_steps st).c1 + (planK_of_steps st).iB + (planK_of_steps st).iA =
        st.c1 + st.iB + st.iA :=
  ⟨rfl, rfl, rfl⟩

/-- **The plan reaches the frame** at its explicit precision and the counted steps
(`planK_reach`). -/
theorem steps_reach {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n) :
    Reach v n fr.Y st.prec (st.c1 + st.iB + st.iA) := by
  have h := planK_reach data hk fr (planK_of_steps st)
  exact h.weaken le_rfl (le_max_right _ _)

/-- **Entry by grid visit at the first retained frame** ("on entry at or below v use
grid visit from v": the step out of a position above v is on the current grid):
R0 is its own entry, at precision M and count 0. -/
theorem grid_entry {v : ℚ} {n : ℕ} (R0 : VFrame) :
    IsFusible R0.Y ∧ 1 ≤ R0.Y ∧ Chain R0.Y (M v n) R0.Y (M v n) 0 ∧
      JWalk v n R0 (M v n) 0 R0 (M v n) 0 :=
  ⟨R0.fusY, R0.one_lt.le, .nil _ _, .nil _ _ _⟩

/-! ## 4. The precision bounds, from (10) -/

/-- **A smaller step cuts within the target's height** (`frame_hB`, (10)):
`c_i = h(b)+i+1+s_i+1 ≤ h(Y_i)+1`. -/
theorem stepS_cut {P v X V : ℚ} {H k n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n)
    {i : ℕ} (hi : i < st.iB) : cutS fr st.G i ≤ hmax (st.G i).Y + 1 := by
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have hb : hmax (st.G i).b.val = hmax fr.cB.core + i := by
    rw [st.hGb i (by have := st.hiB; omega)]; exact hmax_sj fb0 _
  have gB := frame_hB (st.G i)
  have m := le_max_right (hmax (T^[(st.G i).s] (st.G i).a)) (hmax (st.G i).b.val)
  unfold cutS
  omega

/-- **A larger step cuts within the target's height** (`frame_hA`, (10)):
`c_i = h(a)+i+2 ≤ h(Y_i)+1`. -/
theorem stepA_cut {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {i : ℕ} (hi : i ≤ fr.cA.j) :
    cutA fr i ≤ hmax (yA fr i) + 1 := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  obtain ⟨Fa, -, FN⟩ := hF i hi
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have hy : (F i).Y = yA fr i := by unfold VFrame.Y yA; rw [Fa, FN]
  have ha : hmax (F i).a = hmax fr.cA.core + i := by rw [Fa]; exact hmax_sj fa0 _
  have gA := frame_hA (F i)
  rw [hy] at gA
  unfold cutA
  omega

/-- One-bit precision update: never below the old precision, and at least the old precision
plus the gain `h+1−c`, when `c ≤ h+1`. -/
theorem onebit_ge {h c p : ℕ} (hc : c ≤ h + 1) : p + (h + 1 - c) ≤ h + 1 + (p - c) := by
  omega

/-- **Precision floor** ("thereafter K − s_current never falls"): if the start
precision q1 and every reset precision used are at least L, so is the final precision. -/
theorem prec_floor {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n) {L : ℕ}
    (hq : L ≤ st.q1) (hS : ∀ i < st.iB, ¬ OneS fr st.G i → L ≤ st.rS i)
    (hA : ∀ i < st.iA, ¬ OneA fr i → L ≤ st.rA i) : L ≤ st.prec := by
  have s0 : L ≤ st.ps 0 := by
    refine posPrec_floor hq (fun i hi p hp => ?_) 0
    unfold fS
    by_cases h : OneS fr st.G i
    · rw [if_pos h]
      have := stepS_cut st hi
      omega
    · rw [if_neg h]; exact hS i hi h
  refine posPrec_floor s0 (fun i hi p hp => ?_) 0
  unfold fA
  by_cases h : OneA fr i
  · rw [if_pos h]
    have := stepA_cut data hk fr (i := i) (by have := st.hiA; omega)
    omega
  · rw [if_neg h]; exact hA i hi h

/-- The gain of smaller step i: `h(Y_i)+1−c_i` (≥ 1 is the "one per departure"). -/
def gainS {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (G : ℕ → VFrame) (i : ℕ) : ℕ :=
  hmax (G i).Y + 1 - cutS fr G i

/-- The gain of larger step i: `h(Y_i)+1−c_i`. -/
def gainA {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) (i : ℕ) : ℕ :=
  hmax (yA fr i) + 1 - cutA fr i

/-- **Precision as gains**: with one-bit steps only, the final
precision is at least q1 plus the gains of every retained step. -/
theorem prec_gain {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n)
    (oS : ∀ i < st.iB, OneS fr st.G i) (oA : ∀ i < st.iA, OneA fr i) :
    st.q1 + ∑ i ∈ Finset.range st.iB, gainS fr st.G i + ∑ i ∈ Finset.range st.iA, gainA fr i ≤
      st.prec := by
  have s0 : st.q1 + ∑ t ∈ Finset.Ico 0 st.iB, gainS fr st.G t ≤ st.ps 0 := by
    refine posPrec_gain (gainS fr st.G) (fun i hi p => ?_) 0 (Nat.zero_le _)
    unfold fS gainS
    rw [if_pos (oS i hi)]
    exact onebit_ge (stepS_cut st hi)
  have a0 : st.ps 0 + ∑ t ∈ Finset.Ico 0 st.iA, gainA fr t ≤ st.pa 0 := by
    refine posPrec_gain (gainA fr) (fun i hi p => ?_) 0 (Nat.zero_le _)
    unfold fA gainA
    rw [if_pos (oA i hi)]
    exact onebit_ge (stepA_cut data hk fr (by have := st.hiA; omega))
  rw [← Finset.range_eq_Ico] at s0 a0
  unfold PlanSteps.prec
  omega

/-! ## 5. The rows at the explicit precision, and PlanRowsK -/

/-- **Named input `StepRows`**: a plan given by its step data
whose explicit final precision meets the rows at the counted steps `c1 + iB + iA`. -/
def StepRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- **`StepRows` gives `PlanRowsK`.** -/
theorem planRowsK_of_stepRows (h : StepRows) : PlanRowsK := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨st, rows⟩ := h data hk fr e he hY
  refine ⟨planK_of_steps st, ?_⟩
  show Rows fr n D e st.prec ((max 0 (st.c1 + st.iB + st.iA) : ℕ) : ℤ)
  rw [Nat.zero_max]
  exact rows

/-- **Named input `GainRows`** (fixed lag, no reset): the first retained
frame R0 (on the path, `R0.Y ≤ v`, on grid M) is entered by grid visit, every retained step is
one-bit, and the rows hold at `M + Σ gS + Σ gA` with `iB + iA` counted steps. This is the
argument's fixed-lag accounting; with a lag increase use `StepRows`. -/
def GainRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (iA iB : ℕ) (R0 : VFrame) (G : ℕ → VFrame),
    iA ≤ fr.cA.j ∧ iB ≤ fr.cB.j ∧ (iA = fr.cA.j ∨ iB = 0) ∧
    R0.a = Splits.sj fr.cA.core iA ∧ R0.b.val = Splits.sj fr.cB.core iB ∧
    R0.Y ≤ v ∧ EnxLimit.Grid R0.Y (M v n) ∧
    (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) ∧
    (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) ∧
    (∀ i < iB, OneS fr G i) ∧ (∀ i < iA, OneA fr i) ∧
    Rows fr n D e (M v n + ∑ i ∈ Finset.range iB, gainS fr G i + ∑ i ∈ Finset.range iA, gainA fr i)
      ((iB + iA : ℕ) : ℤ)

/-- **`GainRows` gives `StepRows`** (entry by `grid_entry`, precision by `prec_gain`). -/
theorem stepRows_of_gainRows (h : GainRows) : StepRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨iA, iB, R0, G, hiA, hiB, side, R0a, R0b, Rv, gR, hGa, hGb, oS, oA, rows⟩ :=
    h data hk fr e he hY
  obtain ⟨fR, R1, ch, lw⟩ := grid_entry (v := v) (n := n) R0
  let st : PlanSteps fr n :=
    { x := R0.Y, g := M v n, E := R0, p0 := M v n, d0 := 0, fx := fR, x1 := R1, xv := Rv,
      gx := gR, gM := le_rfl, chain := ch, iA := iA, iB := iB, hiA := hiA, hiB := hiB,
      side := side, R0 := R0, R0a := R0a, R0b := R0b, q1 := M v n, c1 := 0, lower := lw,
      G := G, hGa := hGa, hGb := hGb, rS := fun _ => 0, rA := fun _ => 0,
      sAlt := fun i hi => Or.inl (oS i hi), aAlt := fun i hi => Or.inl (oA i hi) }
  refine ⟨st, ?_⟩
  have g := prec_gain data hk fr st oS oA
  refine rows.mono g ?_
  show ((iB + iA : ℕ) : ℤ) ≤ ((0 + iB + iA : ℕ) : ℤ)
  push_cast; omega

/-- **`GainRows` gives `PlanRowsK`.** -/
theorem planRowsK_of_gainRows (h : GainRows) : PlanRowsK :=
  planRowsK_of_stepRows (stepRows_of_gainRows h)

/-- **One-bit steps from the grid conditions** (`LeafWalkJump`'s `smaller_runStep_of_grid` and
`largerErase_of_grid`, read on Y): at one lag s on the whole smaller run, α on grid
`h(b)+s+1` and `T^s α` on grid `h(b)` make every smaller step one-bit; the witness N on grid
`h(a)` makes every larger step one-bit. -/
theorem oneS_of_grid {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) {s : ℕ}
    (hs : ∀ i ≤ fr.cB.j, (G i).s = s)
    (gα : EnxLimit.Grid fr.cA.stage (hmax fr.cB.core + s + 1))
    (gT : EnxLimit.Grid (T^[s] fr.cA.stage) (hmax fr.cB.core)) :
    ∀ i < fr.cB.j, OneS fr G i := by
  intro i hi
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have s1 := hs (i + 1) hi
  have s0 := hs i (by omega)
  refine ⟨s1.trans s0.symm, ?_⟩
  have er := smallerErase_of_grid fb0 gα gT i
  have hY : (G (i + 1)).Y = smallY fr.cA.stage fr.cB.core s (i + 1) := by
    rw [disp_formula (G (i + 1)), hGa (i + 1) hi, s1, hGb (i + 1) hi]; rfl
  unfold cutS
  rw [hY, s0]
  exact er

theorem oneA_of_grid {P v X V : ℚ} {H k : ℕ} (fr : Frame P v X V H k)
    (gN : EnxLimit.Grid fr.N (hmax fr.cA.core)) : ∀ i, OneA fr i :=
  fun i => largerErase_of_grid fr.cA.limit.1 gN i

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.posPrec_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.posPrec_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.planK_of_steps
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.planK_of_steps_pa
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.steps_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.grid_entry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.stepS_cut
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.stepA_cut
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.prec_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.prec_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.planRowsK_of_stepRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.stepRows_of_gainRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.planRowsK_of_gainRows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.oneS_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_planrowsk.oneA_of_grid
