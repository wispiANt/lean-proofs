-- `LeafAboveV2`: the inputs of Leaf_abovev (EntryGridV, ResetReach, LossV, TimeV gain).
module

public import Fusible.LeafAboveV
public import Fusible.LeafResetReach

@[expose] public section

/-! **The `LeafAboveV` inputs of `Leaf_abovev`.**

* `window_hmax`: a fusible z with `v < z ≤ Z v` on grid M (`M ≥ h(v)+1`) has height at most M
  ("successor parity or the run-end height"). The successor run
  `S^i v` is the only fusible set in `(v, Z v)` (`no_between`), `h(S^i v) = h(v)+i`, and the run end
  has height at most `h(v)+1` (`runEnd_hmax`).
* `chain_grid`: down a run whose steps land on the old grid ((10), `larger_target_grid`,
  `smaller_target_grid`), every position above v stays on grid M and `≤ Z v`, so the first
  position at or below v is on grid M (EntryGridV).
* `Entry2`, `Entry1` and their builders: each order's first retained position, on grid M.
* `ordersV_of_entries`: `OrdersV` with every reset field discharged by Leaf_resetreach's run
  lemmas, read from the entry instead of the top (ResetReach).
* `col33V_first`: when both orders enter on their first runs ("below the run end
  neither bound loses a unit"), `LossV` and the gain hold with no hypothesis. `below_succ`:
  under a top at most `S v`, every later position is at or below v (adjacency). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e Leaf_entry
open Leaf_resetreach Leaf_abovev
noncomputable section

/-! ## 1. Heights in the window `(v, Z v]` -/

/-- **The run end has height at most `h(v)+1`** ("at `Z_run v` use `p+1 ≤ M`"). A
successor `v = p + m(p)` has the run end of p; a limit has `h(Z v) = h(v)+1` (`lim_full`). -/
theorem runEnd_hmax : ∀ (h : ℕ) {v : ℚ}, IsFusible v → 0 < v → hmax v = h →
    hmax (v + 2 * gapOf v) ≤ h + 1 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro v fv v0 hv
    by_cases sv : IsSucc v
    · obtain ⟨p, fp, rfl⟩ := sv
      have hp : hmax (p + gapOf p) = hmax p + 1 := FusibleNumber.hmax_succ fp
      have gq : gapOf (p + gapOf p) = gapOf p / 2 := by
        show 1 / 2 ^ (hmax (p + gapOf p) + 1) = 1 / 2 ^ (hmax p + 1) / 2
        rw [hp, pow_succ (2 : ℚ) (hmax p + 1)]
        ring
      have e : p + gapOf p + 2 * gapOf (p + gapOf p) = p + 2 * gapOf p := by rw [gq]; ring
      rw [e]
      rcases (FusibleNumber.nonneg fp).lt_or_eq with p0 | p0
      · have := ih (hmax p) (by omega) fp p0 rfl
        omega
      · subst p0
        rw [SE1.one_eq]
        have := FusibleNumber.hmax_one
        omega
    · have := SE1.lim_full fv v0 sv
      omega

/-- **The successor run fills `(v, z)`** (`no_between`): a fusible `z > v` is some `S^j v`
(`1 ≤ j ≤ i`) or lies above `S^i v`. -/
theorem run_cases {v z : ℚ} (fv : IsFusible v) (fz : IsFusible z) (vz : v < z) :
    ∀ i, (∃ j, 1 ≤ j ∧ j ≤ i ∧ z = Splits.sj v j) ∨ Splits.sj v i < z := by
  intro i
  induction i with
  | zero => right; rw [Leaf_runarith.sj_zero]; exact vz
  | succ i ih =>
    rcases ih with ⟨j, j1, ji, e⟩ | lt
    · exact Or.inl ⟨j, j1, by omega, e⟩
    · have ge : Splits.sj v (i + 1) ≤ z := by
        rw [Leaf_limitmove.sj_succ fv i]
        by_contra hlt
        exact MonP.no_between (fus_sj fv i) fz lt (not_le.mp hlt)
      rcases ge.lt_or_eq with g | g
      · exact Or.inr g
      · exact Or.inl ⟨i + 1, by omega, le_rfl, g.symm⟩

/-- **Successor parity**: a fusible z with `v < z ≤ Z v` on grid
`M ≥ h(v)+1` has `h(z) ≤ M`. In `(v, Z v)` the fusible points are `S^i v` (`no_between`), of
height `h(v)+i`; the first one past grid M is `S^{M−h(v)} v`, one grid step below `Z v`. -/
theorem window_hmax {v z : ℚ} {M : ℕ} (fv : IsFusible v) (v0 : 0 < v) (fz : IsFusible z)
    (vz : v < z) (zZ : z ≤ v + 2 * gapOf v) (gz : EnxLimit.Grid z M) (hM : hmax v + 1 ≤ M) :
    hmax z ≤ M := by
  have key := run_cases fv fz vz
  rcases key (M - hmax v) with ⟨j, j1, ji, rfl⟩ | lt
  · rw [hmax_sj fv]; omega
  · have hs : hmax (Splits.sj v (M - hmax v)) = M := by rw [hmax_sj fv]; omega
    have gs : EnxLimit.Grid (Splits.sj v (M - hmax v)) M := Splits.gridF (fus_sj fv _) hs.le
    have st := EnxLimit.gStep gs gz lt
    have ez : Splits.sj v (M - hmax v) + 1 / 2 ^ M = v + 2 * gapOf v := by
      rw [Splits.sj_c, show hmax v + (M - hmax v) = M by omega]
      ring
    have zeq : z = v + 2 * gapOf v := le_antisymm zZ (by rw [← ez]; exact st)
    rw [zeq]
    have := runEnd_hmax (hmax v) fv v0 rfl
    omega

/-- **Adjacency** ("hence at most v by adjacency"): a fusible point below `S v` is at most
v. So under a top at most `S v` every later position is retained. -/
theorem below_succ {v z : ℚ} (fv : IsFusible v) (fz : IsFusible z) (lt : z < v + gapOf v) :
    z ≤ v := by
  by_contra h
  exact MonP.no_between fv fz (not_le.mp h) lt

/-- **TopWindow from the list** (above v the top is `S v`,
`S² v` with `n ≥ 1`, or `Z_run v`; in all cases at most `S^{n+1} v` or equal to `Z v`). Such a
top is on grid M and at most `Z v`. -/
theorem topWindow_of_list {v y : ℚ} {n : ℕ} (fv : IsFusible v) (v0 : 0 < v) (fy : IsFusible y)
    (vy : v < y) (list : y ≤ Splits.sj v (n + 1) ∨ y = v + 2 * gapOf v) :
    EnxLimit.Grid y (M v n) ∧ y ≤ v + 2 * gapOf v := by
  have hZ : Splits.sj v (n + 1) ≤ v + 2 * gapOf v := by
    rw [Splits.sj_c]
    have : (0 : ℚ) < 1 / 2 ^ (hmax v + (n + 1)) := by positivity
    linarith
  rcases list with le | eq
  · rcases run_cases fv fy vy (n + 1) with ⟨j, j1, jn, rfl⟩ | lt
    · refine ⟨Splits.gridF (fus_sj fv j) ?_, le.trans hZ⟩
      rw [hmax_sj fv]; unfold M; omega
    · exact absurd le (not_le.mpr lt)
  · refine ⟨Splits.gridF fy ?_, eq.le⟩
    have := runEnd_hmax (hmax v) fv v0 rfl
    rw [eq]; unfold M; omega

/-- **No limit in `(v, Z v)`** ("the intermediate point is a limit strictly below
the top, hence ≤ y"; `run_has_no_limit`). -/
theorem limit_le_v {v y : ℚ} (fv : IsFusible v) (fy : IsFusible y) (y0 : 0 < y)
    (ns : ¬ IsSucc y) (yZ : y < v + 2 * gapOf v) : y ≤ v := by
  by_contra h
  exact Theorem6.run_has_no_limit fv ⟨fy, y0, ns⟩ (not_le.mp h) yZ

/-! ## 2. Down a run, positions above v stay on grid M -/

/-- **EntryGridV along one run** ("at fixed lag every step is on the current grid,
including the step out of a starting projection above v": such a projection has
height at most M). If each step out of a position above v lands on that position's grid and does
not go up, and the run's top is on grid M and at most `Z v`, then every position whose
successors in the run are all above v is on grid M and at most `Z v`. -/
theorem chain_grid {v : ℚ} {M m : ℕ} (Q : ℕ → VFrame) (fv : IsFusible v) (v0 : 0 < v)
    (hM : hmax v + 1 ≤ M)
    (stepG : ∀ i < m, v < (Q (i + 1)).Y → EnxLimit.Grid (Q i).Y (hmax (Q (i + 1)).Y))
    (stepY : ∀ i < m, v < (Q (i + 1)).Y → (Q i).Y ≤ (Q (i + 1)).Y)
    (topG : EnxLimit.Grid (Q m).Y M) (topZ : (Q m).Y ≤ v + 2 * gapOf v) :
    ∀ i ≤ m, (∀ t, i < t → t ≤ m → v < (Q t).Y) →
      EnxLimit.Grid (Q i).Y M ∧ (Q i).Y ≤ v + 2 * gapOf v := by
  have key : ∀ d i, m - i = d → i ≤ m → (∀ t, i < t → t ≤ m → v < (Q t).Y) →
      EnxLimit.Grid (Q i).Y M ∧ (Q i).Y ≤ v + 2 * gapOf v := by
    intro d
    induction d with
    | zero =>
      intro i e hi _
      obtain rfl : i = m := by omega
      exact ⟨topG, topZ⟩
    | succ d ih =>
      intro i e hi ab
      have him : i < m := by omega
      obtain ⟨g1, z1⟩ := ih (i + 1) (by omega) (by omega) (fun t ht htm => ab t (by omega) htm)
      have a1 := ab (i + 1) (by omega) (by omega)
      have hh := window_hmax fv v0 (Q (i + 1)).fusY a1 z1 g1 hM
      exact ⟨EnxLimit.gUp (stepG i him a1) hh, (stepY i him a1).trans z1⟩
  exact fun i hi ab => key _ i rfl hi ab

/-- The first retained position: the last index at or below v, all later ones above v. -/
theorem first_le {Y : ℕ → ℚ} {v : ℚ} (m : ℕ) (h0 : Y 0 ≤ v) :
    ∃ i ≤ m, Y i ≤ v ∧ ∀ t, i < t → t ≤ m → v < Y t := by
  classical
  refine ⟨Nat.findGreatest (fun i => Y i ≤ v) m, Nat.findGreatest_le m,
    Nat.findGreatest_spec (P := fun i => Y i ≤ v) (Nat.zero_le m) h0, fun t ht htm => ?_⟩
  exact not_le.mp (Nat.findGreatest_is_greatest (P := fun i => Y i ≤ v) ht htm)

section Runs
variable {P v X V : ℚ} {H k : ℕ}

/-- **A smaller run** (fixed larger argument A): with the lag fixed at each step out of a position
above v (a lag rise there is the reset), the run's positions with
all predecessors above v are on grid M. Order 2's first run (A = α) and order 1's second (A = a). -/
theorem small_grid (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j M : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (fA : IsFusible A)
    (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (fixed : ∀ i < j, v < (G (i + 1)).Y → (G (i + 1)).s = (G i).s)
    (fv : IsFusible v) (v0 : 0 < v) (hM : hmax v + 1 ≤ M)
    (topG : EnxLimit.Grid (G j).Y M) (topZ : (G j).Y ≤ v + 2 * gapOf v) :
    ∀ i ≤ j, (∀ t, i < t → t ≤ j → v < (G t).Y) →
      EnxLimit.Grid (G i).Y M ∧ (G i).Y ≤ v + 2 * gapOf v := by
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  refine chain_grid G fv v0 hM (fun i hi ab => ?_) (fun i hi ab => ?_) topG topZ
  · have ha : (G i).a = (G (i + 1)).a := (hGa i hi.le).trans (hGa (i + 1) hi).symm
    have hb : hmax (G i).b.val ≤ hmax (G (i + 1)).b.val := by
      rw [hGb i hi.le, hGb (i + 1) hi, hmax_sj fb0, hmax_sj fb0]; omega
    have fa : IsFusible (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact fA
    exact smaller_target_grid (G (i + 1)) (G i) fa ha (fixed i hi ab).symm hb
  · have e := yS_step fr (G := G) (i := i) ((hGa (i + 1) hi).trans (hGa i hi.le).symm)
      (fun m hm => by
        rcases hm with hm | hm
        · rw [hm]; exact hGb _ hi.le
        · rw [hm]; exact hGb _ hi) (fixed i hi ab)
    rw [e]; linarith [bit_pos (cutS fr G i)]

/-- **A larger run** (fixed smaller argument and witness): every step lands on the old grid
(`larger_target_grid`; the witness is kept). Order 2's second run (mate b) and
order 1's first (mate β). -/
theorem large_grid (fr : Frame P v X V H k) {F : ℕ → VFrame} {N0 : ℚ} {j M : ℕ}
    (hFa : ∀ i ≤ j, (F i).a = Splits.sj fr.cA.core i) (hFN : ∀ i ≤ j, (F i).N = N0)
    (fv : IsFusible v) (v0 : 0 < v) (hM : hmax v + 1 ≤ M)
    (topG : EnxLimit.Grid (F j).Y M) (topZ : (F j).Y ≤ v + 2 * gapOf v) :
    ∀ i ≤ j, (∀ t, i < t → t ≤ j → v < (F t).Y) →
      EnxLimit.Grid (F i).Y M ∧ (F i).Y ≤ v + 2 * gapOf v := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  refine chain_grid F fv v0 hM (fun i hi _ => ?_) (fun i hi _ => ?_) topG topZ
  · exact larger_target_grid (F (i + 1)) (F i) (by rw [hFa (i + 1) hi]; exact fus_sj fa0 _)
      (by rw [hFa i hi.le]; exact fus_sj fa0 _) ((hFN i hi.le).trans (hFN (i + 1) hi).symm)
      (by rw [hFa i hi.le, hFa (i + 1) hi, hmax_sj fa0, hmax_sj fa0]; omega)
  · show ((F i).a + (F i).N) / 2 ≤ ((F (i + 1)).a + (F (i + 1)).N) / 2
    rw [hFa i hi.le, hFa (i + 1) hi, hFN i hi.le, hFN (i + 1) hi]
    linarith [sj_le_sj fr.cA.core (Nat.le_succ i)]

/-! ## 3. The entries: each order's first retained position -/

/-- **Order 2's entry**: the first retained
position `R0 = (S^{iA} a, S^{iB} b)`, at or below v on grid M, and the first run's frames. -/
structure Entry2 (fr : Frame P v X V H k) (n : ℕ) where
  iA : ℕ
  iB : ℕ
  hiA : iA ≤ fr.cA.j
  hiB : iB ≤ fr.cB.j
  side : iA = fr.cA.j ∨ iB = 0
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core iA
  R0b : R0.b.val = Splits.sj fr.cB.core iB
  hv : R0.Y ≤ v
  gx : EnxLimit.Grid R0.Y (M v n)
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i

/-- **EntryGridV, order 2 entered on its first run**. The top `(α, β) = G j_B` is
on grid M and at most `Z v` (`TopWindow`); each step out of a position above v keeps
the lag (`fixed`). The first position `G iB` at or below v is the entry, on grid M. -/
def entry2_small {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    (fixed : ∀ i < fr.cB.j, v < (G (i + 1)).Y → (G (i + 1)).s = (G i).s)
    (topG : EnxLimit.Grid (G fr.cB.j).Y (M v n)) (topZ : (G fr.cB.j).Y ≤ v + 2 * gapOf v)
    (iB : ℕ) (hiB : iB ≤ fr.cB.j) (hv : (G iB).Y ≤ v)
    (above : ∀ t, iB < t → t ≤ fr.cB.j → v < (G t).Y) : Entry2 fr n where
  iA := fr.cA.j
  iB := iB
  hiA := le_rfl
  hiB := hiB
  side := Or.inl rfl
  R0 := G iB
  R0a := by rw [hGa iB hiB, fr.cA.run]
  R0b := hGb iB hiB
  hv := hv
  gx := (small_grid fr hGa fr.cA.lag.1 hGb fixed data.fv (by linarith [data.band])
    (by unfold M; omega) topG topZ iB hiB above).1
  G := G
  hGa := hGa
  hGb := hGb

/-- **EntryGridV, order 2 entered on its second run**: the whole first
run is above v, and the entry is the first `(S^{iA} a, b)` at or below v on the larger run. Its
frames keep the witness N (`larger_frames`); the run's top `(α, b)` is the first run's foot. -/
theorem entry2_large_grid {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    (fixed : ∀ i < fr.cB.j, v < (G (i + 1)).Y → (G (i + 1)).s = (G i).s)
    (topG : EnxLimit.Grid (G fr.cB.j).Y (M v n)) (topZ : (G fr.cB.j).Y ≤ v + 2 * gapOf v)
    (aboveB : ∀ t ≤ fr.cB.j, v < (G t).Y) {iA : ℕ} (hiA : iA ≤ fr.cA.j)
    (aboveA : ∀ t, iA < t → t ≤ fr.cA.j → v < yA fr t) :
    ∃ R0 : VFrame, R0.a = Splits.sj fr.cA.core iA ∧ R0.b.val = Splits.sj fr.cB.core 0 ∧
      R0.Y = yA fr iA ∧ EnxLimit.Grid R0.Y (M v n) := by
  have v0 : 0 < v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  obtain ⟨g0, z0⟩ := small_grid fr hGa fr.cA.lag.1 hGb fixed data.fv v0 hM topG topZ 0
    (Nat.zero_le _) (fun t _ htm => aboveB t htm)
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  have hFY : ∀ i ≤ fr.cA.j, (F i).Y = yA fr i := by
    intro i hi
    obtain ⟨Fa, -, FN⟩ := hF i hi
    unfold VFrame.Y yA; rw [Fa, FN]
  have top : (F fr.cA.j).Y = (G 0).Y := by
    rw [hFY _ le_rfl, stage_Y data hk fr hGa hGb]
  obtain ⟨gF, -⟩ := large_grid fr (F := F) (fun i hi => (hF i hi).1) (fun i hi => (hF i hi).2.2)
    data.fv v0 hM (by rw [top]; exact g0) (by rw [top]; exact z0) iA hiA
    (fun t ht htm => by rw [hFY t htm]; exact aboveA t ht htm)
  obtain ⟨Fa, Fb, -⟩ := hF iA hiA
  refine ⟨F iA, Fa, ?_, hFY iA hiA, gF⟩
  rw [Fb, Leaf_runarith.sj_zero]
  rfl

/-- `Entry2` for an entry on the second run (`entry2_large_grid`). -/
def entry2_large {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    (fixed : ∀ i < fr.cB.j, v < (G (i + 1)).Y → (G (i + 1)).s = (G i).s)
    (topG : EnxLimit.Grid (G fr.cB.j).Y (M v n)) (topZ : (G fr.cB.j).Y ≤ v + 2 * gapOf v)
    (aboveB : ∀ t ≤ fr.cB.j, v < (G t).Y) {iA : ℕ} (hiA : iA ≤ fr.cA.j)
    (aboveA : ∀ t, iA < t → t ≤ fr.cA.j → v < yA fr t) (hv : yA fr iA ≤ v) : Entry2 fr n where
  iA := iA
  iB := 0
  hiA := hiA
  hiB := Nat.zero_le _
  side := Or.inr rfl
  R0 := Classical.choose
    (entry2_large_grid data hk fr hGa hGb fixed topG topZ aboveB hiA aboveA)
  R0a := (Classical.choose_spec
    (entry2_large_grid data hk fr hGa hGb fixed topG topZ aboveB hiA aboveA)).1
  R0b := (Classical.choose_spec
    (entry2_large_grid data hk fr hGa hGb fixed topG topZ aboveB hiA aboveA)).2.1
  hv := by
    rw [(Classical.choose_spec
      (entry2_large_grid data hk fr hGa hGb fixed topG topZ aboveB hiA aboveA)).2.2.1]
    exact hv
  gx := (Classical.choose_spec
    (entry2_large_grid data hk fr hGa hGb fixed topG topZ aboveB hiA aboveA)).2.2.2
  G := G
  hGa := hGa
  hGb := hGb

/-- **Order 1's entry**: the top `(a, S^{i1} b)`
of its second run (at the limit mate a), reached at `P1 ≥ M`. -/
structure Entry1 (fr : Frame P v X V H k) (n : ℕ) where
  i1 : ℕ
  hi1 : i1 ≤ fr.cB.j
  Hm : ℕ → VFrame
  hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core
  hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i
  P1 : ℕ
  hP1 : M v n ≤ P1
  leg1 : ∃ c, Reach v n (Hm i1).Y P1 c

/-- **Order 1 entered on its second run**: the first retained
position `(a, S^{i1} b)`, at or below v on grid M, reached by grid visit at M. -/
def entry1_second (fv : IsFusible v) (fr : Frame P v X V H k) {n : ℕ} {Hm : ℕ → VFrame}
    {i1 : ℕ} (hi1 : i1 ≤ fr.cB.j) (hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core)
    (hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i) (hv : (Hm i1).Y ≤ v)
    (gx : EnxLimit.Grid (Hm i1).Y (M v n)) : Entry1 fr n where
  i1 := i1
  hi1 := hi1
  Hm := Hm
  hHa := hHa
  hHb := hHb
  P1 := M v n
  hP1 := le_rfl
  leg1 := ⟨0, entry_reach fv (Hm i1) hv gx le_rfl⟩

/-- The leg from any start `j ≤ j_A` reaches every lower frame (`lstep_reach`). -/
theorem lrun_reach_from (fr : Frame P v X V H k) {n : ℕ} {L : ℕ → VFrame} {B : OmegaBase}
    {N0 : ℚ} (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i)
    (hLb : ∀ i ≤ fr.cA.j, (L i).b = B) (hLN : ∀ i ≤ fr.cA.j, (L i).N = N0) {j q c : ℕ}
    (hj : j ≤ fr.cA.j) (top : Reach v n (L j).Y q c) :
    ∀ i ≤ j, Reach v n (L i).Y (posPrec j q (updL fr L) i) 0 := by
  have key : ∀ m i, j - i = m → i ≤ j → Reach v n (L i).Y (posPrec j q (updL fr L) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact lstep_reach fr hLa hLb hLN (lt_of_lt_of_le hij hj) (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- The leg from any start keeps its floor. -/
theorem lrun_floor_from (fr : Frame P v X V H k) {L : ℕ → VFrame}
    (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i) {j q : ℕ} (hj : j ≤ fr.cA.j) :
    ∀ i, q ≤ posPrec j q (updL fr L) i :=
  posPrec_floor le_rfl (fun i hi p hp => by
    have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
    have ha : hmax (L i).a = hmax fr.cA.core + i := by
      rw [hLa i (by omega)]; exact hmax_sj fa0 _
    have gA := frame_hA (L i)
    unfold updL
    by_cases h : OneL fr L i
    · rw [if_pos h]; unfold cutA; omega
    · rw [if_neg h]; exact hp)

/-- **Order 1 entered on its first run**: the first retained position
`L i0` of the larger run at mate β, at or below v on grid M. The leg from it loses nothing, so the
top `(a, β) = L 0` of the second run is reached at `P1 ≥ M` with the whole second run ahead. -/
def entry1_first (fv : IsFusible v) (fr : Frame P v X V H k) {n : ℕ} {L : ℕ → VFrame}
    {B : OmegaBase} {N0 : ℚ} (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i)
    (hLb : ∀ i ≤ fr.cA.j, (L i).b = B) (hLN : ∀ i ≤ fr.cA.j, (L i).N = N0)
    {i0 : ℕ} (hi0 : i0 ≤ fr.cA.j) (hv : (L i0).Y ≤ v) (gx : EnxLimit.Grid (L i0).Y (M v n))
    {Hm : ℕ → VFrame} (hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core)
    (hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i)
    (L0 : (L 0).Y = (Hm fr.cB.j).Y) : Entry1 fr n where
  i1 := fr.cB.j
  hi1 := le_rfl
  Hm := Hm
  hHa := hHa
  hHb := hHb
  P1 := posPrec i0 (M v n) (updL fr L) 0
  hP1 := lrun_floor_from fr hLa hi0 0
  leg1 := ⟨0, by
    have h := lrun_reach_from fr hLa hLb hLN hi0 (entry_reach fv (L i0) hv gx le_rfl) 0
      (Nat.zero_le _)
    rw [L0] at h
    exact h⟩

/-- **EntryGridV for order 1**: from the top `L j_A = (α, β)` on grid M and at
most `Z v`, the leg's positions (first run) and, when the whole leg is above v, the second run's
positions `Hm i` (fixed lag out of positions above v) are on grid M while their predecessors are
above v. -/
theorem order1_grid {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {L Hm : ℕ → VFrame} {N0 : ℚ}
    (hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i) (hLN : ∀ i ≤ fr.cA.j, (L i).N = N0)
    (hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core)
    (hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i)
    (L0 : (L 0).Y = (Hm fr.cB.j).Y)
    (fixed1 : ∀ i < fr.cB.j, v < (Hm (i + 1)).Y → (Hm (i + 1)).s = (Hm i).s)
    (topG : EnxLimit.Grid (L fr.cA.j).Y (M v n)) (topZ : (L fr.cA.j).Y ≤ v + 2 * gapOf v) :
    (∀ i0 ≤ fr.cA.j, (∀ t, i0 < t → t ≤ fr.cA.j → v < (L t).Y) →
      EnxLimit.Grid (L i0).Y (M v n)) ∧
    (∀ i1 ≤ fr.cB.j, (∀ t ≤ fr.cA.j, v < (L t).Y) →
      (∀ t, i1 < t → t ≤ fr.cB.j → v < (Hm t).Y) → EnxLimit.Grid (Hm i1).Y (M v n)) := by
  have v0 : 0 < v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  have lg := large_grid fr hLa hLN data.fv v0 hM topG topZ
  refine ⟨fun i0 hi0 ab => (lg i0 hi0 ab).1, fun i1 hi1 abL ab => ?_⟩
  obtain ⟨g0, z0⟩ := lg 0 (Nat.zero_le _) (fun t _ htm => abL t htm)
  rw [L0] at g0 z0
  exact (small_grid fr hHa fr.cA.limit.1 hHb fixed1 data.fv v0 hM g0 z0 i1 hi1 ab).1

/-! ## 4. ResetReach from the entry -/

/-- The larger run from any top `j ≤ j_A` reaches every lower `Y(S^i a, b)` (`astep_reach`). -/
theorem arun_reach_from {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {j q c : ℕ} (hj : j ≤ fr.cA.j)
    (top : Reach v n (yA fr j) q c) :
    ∀ i ≤ j, Reach v n (yA fr i) (posPrec j q (updA fr) i) 0 := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  have key : ∀ m i, j - i = m → i ≤ j → Reach v n (yA fr i) (posPrec j q (updA fr) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact astep_reach data hk fr hF (lt_of_lt_of_le hij hj) (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- The larger run from any top gains its length (`gainA_pos`, the limit move). -/
theorem arun_gain_from {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {j q L : ℕ} (hj : j ≤ fr.cA.j) (hq : L ≤ q) :
    ∀ i ≤ j, L + (j - i) ≤ posPrec j q (updA fr) i :=
  Leaf_rowcases.posPrec_unit hq (fun i hi p hp => by
    unfold updA
    by_cases h : OneA fr i
    · rw [if_pos h]
      have g := gainA_pos data hk fr (lt_of_lt_of_le hi hj)
      have cl := stepA_cut data hk fr (i := i) (by omega)
      unfold gainA at g
      omega
    · rw [if_neg h]; omega)

/-- `ps_agree` from any top j. -/
theorem ps_agree_from (fr : Frame P v X V H k) (G : ℕ → VFrame) (j q : ℕ) :
    ∀ i, posPrec j q (fS fr G (posPrec j q (updS fr G 0))) i = posPrec j q (updS fr G 0) i := by
  intro i
  refine posPrec_agree (g := updS fr G 0) (fun i hi => ?_) i
  unfold fS
  by_cases h : OneS fr G i
  · rw [if_pos h]; unfold updS; rw [if_pos h]
  · rw [if_neg h]; exact posPrec_step hi

/-- **Every frame of order 2's first run has `s + m_B ≤ M` when `v < N`** (`lag_mono`,
`foot_lag`, `col_lag_of_vN`): the foot `(α, b)` carries the largest lag, the frame's.
So the entry's lag bound (`OrdersV.topLag`) holds wherever the entry is. -/
theorem entry_lag_of_vN {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) (vN : v < fr.N) :
    ∀ i ≤ fr.cB.j, (G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n := by
  intro i hi
  have h0 : S3Project.Lag (G 0).b fr.cA.stage (G 0).s := by
    have := (G 0).proj.1; rwa [hGa 0 (Nat.zero_le _)] at this
  have h1 : S3Project.Lag (G i).b fr.cA.stage (G i).s := by
    have := (G i).proj.1; rwa [hGa i hi] at this
  have bb : (G 0).b.val ≤ (G i).b.val := by
    rw [hGb 0 (Nat.zero_le _), hGb i hi]; exact sj_le_sj _ (Nat.zero_le _)
  have mono := lag_mono bb h0 h1
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have lag := col_lag_of_vN data hk fr vN
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  omega

/-- Order 2's smaller-run reset precisions from the entry (top iB at M). -/
def rS2e (fr : Frame P v X V H k) (n : ℕ) (e : Entry2 fr n) : ℕ → ℕ :=
  posPrec e.iB (M v n) (updS fr e.G 0)

/-- Order 2's floor `P2` (the smaller run's foot). -/
def P2e (fr : Frame P v X V H k) (n : ℕ) (e : Entry2 fr n) : ℕ :=
  posPrec e.iB (M v n) (fS fr e.G (rS2e fr n e)) 0

/-- Order 2's larger-run reset precisions (top iA at P2). -/
def rA2e (fr : Frame P v X V H k) (n : ℕ) (e : Entry2 fr n) : ℕ → ℕ :=
  posPrec e.iA (P2e fr n e) (updA fr)

/-- On the first run the entry is `G iB`. -/
theorem entry2_G {n : ℕ} (fr : Frame P v X V H k) (e : Entry2 fr n) (hA : e.iA = fr.cA.j) :
    e.G e.iB = e.R0 :=
  vframe_eq (by rw [e.hGa _ e.hiB, e.R0a, hA, fr.cA.run]) (by rw [e.hGb _ e.hiB, e.R0b])

/-- The first run from the entry, at its tracked precision (`srun_reach` with top iB). -/
theorem entry2_srun {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (e : Entry2 fr n) (hA : e.iA = fr.cA.j) :
    ∀ i ≤ e.iB, Reach v n (e.G i).Y (rS2e fr n e i) 0 := by
  have top : Reach v n (e.G e.iB).Y (M v n) 0 := by
    rw [entry2_G fr e hA]; exact entry_reach data.fv e.R0 e.hv e.gx le_rfl
  exact srun_reach data fr (G := e.G) (j := e.iB) (fun i hi => e.hGa i (hi.trans e.hiB))
    (fun i hi => e.hGb i (hi.trans e.hiB)) fr.cA.lag.1
    (by linarith [fr.cA.stage_le, data.cut]) (Or.inl rfl) top

/-- The second run's top `Y(S^{iA} a, b)` is reached at `P2`. -/
theorem entry2_atop {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : Entry2 fr n) :
    Reach v n (yA fr e.iA) (P2e fr n e) 0 := by
  rcases Nat.lt_or_ge e.iA fr.cA.j with lt | ge
  · have hB : e.iB = 0 := e.side.resolve_left (by omega)
    have p2 : P2e fr n e = M v n := by
      unfold P2e; rw [posPrec_above (show e.iB ≤ 0 by omega)]
    obtain ⟨F, -, hF⟩ := larger_frames data hk fr
    obtain ⟨Fa, Fb, FN⟩ := hF e.iA e.hiA
    have eq : F e.iA = e.R0 := vframe_eq (by rw [Fa, e.R0a])
      (by rw [Fb, e.R0b, hB, Leaf_runarith.sj_zero]; rfl)
    have hy : yA fr e.iA = e.R0.Y := by rw [← eq]; unfold VFrame.Y yA; rw [Fa, FN]
    rw [p2, hy]
    exact entry_reach data.fv e.R0 e.hv e.gx le_rfl
  · have hA : e.iA = fr.cA.j := le_antisymm e.hiA ge
    have run := entry2_srun data fr e hA 0 (Nat.zero_le _)
    have p2 : P2e fr n e = rS2e fr n e 0 := by
      unfold P2e rS2e; exact ps_agree_from fr e.G e.iB (M v n) 0
    rw [p2, hA, ← stage_Y data hk fr e.hGa e.hGb]
    exact run

/-- **Order 2's plan steps from the entry**, with the resets at the runs' own precisions. -/
def plan2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : Entry2 fr n) : PlanSteps fr n :=
  planStepsOfEntry fr e.iA e.iB e.hiA e.hiB e.side e.R0 e.R0a e.R0b e.hv e.gx le_rfl e.G e.hGa
    e.hGb (rS2e fr n e) (rA2e fr n e)
    (fun i hi => by
      have hA : e.iA = fr.cA.j := e.side.resolve_right (by omega)
      exact Or.inr ⟨0, entry2_srun data fr e hA i hi.le⟩)
    (fun i hi => Or.inr ⟨0, arun_reach_from data hk fr e.hiA (entry2_atop data hk fr e) i hi.le⟩)

/-- **`OrdersV` with ResetReach discharged** (Leaf_resetreach's run lemmas read
from the entries). The only lag input is the entry's: `(G iB).s + m_B ≤ M`, which
`entry_lag_of_vN` proves when `v < N`. -/
def ordersV_of_entries {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : Entry2 fr n)
    (elag : (e.G e.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n) (e1 : Entry1 fr n) :
    OrdersV fr n where
  st := plan2 data hk fr e
  hq1 := le_rfl
  sStep := fun i hi _ => by
    show M v n ≤ rS2e fr n e i ∧ (e.G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ rS2e fr n e i
    exact ⟨srun_floor fr (G := e.G) (j := e.iB) (fun t ht => e.hGb t (ht.trans e.hiB)) le_rfl i,
      srun_lag fr (G := e.G) (A := fr.cA.stage) (j := e.iB)
        (fun t ht => e.hGa t (ht.trans e.hiB)) (fun t ht => e.hGb t (ht.trans e.hiB)) elag i
        (Nat.le_of_lt hi)⟩
  topLag := elag
  aStep := fun i hi _ => by
    show P2e fr n e + (e.iA - i) ≤ rA2e fr n e i
    exact arun_gain_from data hk fr e.hiA le_rfl i (Nat.le_of_lt hi)
  i1 := e1.i1
  hi1 := e1.hi1
  Hm := e1.Hm
  hHa := e1.hHa
  hHb := e1.hHb
  P1 := e1.P1
  hP1 := e1.hP1
  leg1 := e1.leg1
  rS1 := posPrec e1.i1 e1.P1 (updS fr e1.Hm 1)
  s1Step := fun i hi _ => by
    obtain ⟨c0, l1⟩ := e1.leg1
    have run := srun_reach data fr e1.hHa e1.hHb fr.cA.limit.1
      (by linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut])
      (Or.inr ⟨rfl, fr.cA.limit⟩) l1
    exact ⟨⟨0, run i hi.le⟩, srun_gain data fr e1.hHa e1.hHb le_rfl i hi.le⟩

/-- The indices of `ordersV_of_entries` are the entries'; the entry count is 0. -/
theorem ordersV_of_entries_idx {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : Entry2 fr n)
    (elag : (e.G e.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n) (e1 : Entry1 fr n) :
    (ordersV_of_entries data hk fr e elag e1).st.iA = e.iA ∧
      (ordersV_of_entries data hk fr e elag e1).st.iB = e.iB ∧
      (ordersV_of_entries data hk fr e elag e1).st.c1 = 0 ∧
      (ordersV_of_entries data hk fr e elag e1).i1 = e1.i1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Loss and gain when both orders enter on their first runs -/

/-- **No loss on first runs** ("below the run end neither bound loses a unit"):
when both orders enter on their first runs, no second-run step is ignored. -/
theorem lossV_first (fr : Frame P v X V H k) {n : ℕ} (o : OrdersV fr n)
    (hA : o.st.iA = fr.cA.j) (h1 : o.i1 = fr.cB.j) :
    LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA) :=
  Or.inl ⟨by omega, by omega⟩

/-- **The gain on first runs**: order 2 ignores only smaller steps,
`h₀ = j_B − iB ≤ j_B`, and order 1's floor is `P1 + j_B ≥ M + j_B`. -/
theorem gain_first (fr : Frame P v X V H k) {n : ℕ} (o : OrdersV fr n)
    (hA : o.st.iA = fr.cA.j) (h1 : o.i1 = fr.cB.j) :
    M v n + (fr.cA.j + fr.cB.j - (o.st.iA + o.st.iB)) ≤
      o.st.c1 + max (o.P1 + o.i1) (o.st.ps 0 + o.st.iA) := by
  have hP1 := o.hP1
  have hiB := o.st.hiB
  have m := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
  omega

/-- **`Col33V` at `e ≤ 0` with no loss or gain input** when both orders enter on their first runs. -/
def col33V_first {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n) {e : ℤ} (he : e ≤ 0)
    (hA : o.st.iA = fr.cA.j) (h1 : o.i1 = fr.cB.j) : Col33V fr n D e :=
  col33V_of_loss data hk fr o he (lossV_first fr o hA h1) (gain_first fr o hA h1)

/-- **Order 1's second-run positions below `Z v` are retained**. A
frame whose larger argument is the limit core a has a non-successor Y (`smaller_not_succ`), and
no limit lies in `(v, Z v)`. So at the run end (top `Z v`) order 1 ignores at most the top's own
departure; and when order 1's first run is nonempty its intermediate `(a, β)` is retained, so it
enters on its first run. -/
theorem mate_pos_le_v {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (f : VFrame) (ha : f.a = fr.cA.core)
    (fZ : f.Y < v + 2 * gapOf v) : f.Y ≤ v := by
  have la : Limit f.a := by rw [ha]; exact fr.cA.limit
  have NP : f.N ≤ P := by
    have h1 := Leaf_rowcases.vN_le f
    rw [ha] at h1
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  exact limit_le_v data.fv f.fusY (by linarith [f.one_lt]) (smaller_not_succ data.ih f la NP) fZ

/-- **One unit lost on order 1's side**: order 2 enters on its first
run, order 1 ignores at most one second-run step (`mate_pos_le_v`), and the limit mate a is
eligible (the rank-one test, input `el`). -/
theorem lossV_one (fr : Frame P v X V H k) {n : ℕ} (o : OrdersV fr n)
    (hA : o.st.iA = fr.cA.j) (h1 : fr.cB.j ≤ o.i1 + 1) (el : S3Core.Eligible fr.cA.core) :
    LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA) :=
  Or.inr (Or.inl ⟨by omega, by omega, el⟩)

/-- **One unit lost on order 2's side**: order 1 enters on its first
run, order 2 ignores at most one second-run step, and the limit mate b is eligible (input `el`). -/
theorem lossV_two (fr : Frame P v X V H k) {n : ℕ} (o : OrdersV fr n)
    (hA : fr.cA.j ≤ o.st.iA + 1) (h1 : o.i1 = fr.cB.j) (el : S3Core.Eligible fr.cB.core) :
    LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA) :=
  Or.inr (Or.inr ⟨by omega, by omega, el⟩)

/-- **The `LeafAboveV` rows from the entries**: both orders entered on
their first runs give one visit of the frame meeting the rows at `e ≤ 0`. -/
theorem rows_first {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e2 : Entry2 fr n)
    (elag : (e2.G e2.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n) (e1 : Entry1 fr n)
    (hA : e2.iA = fr.cA.j) (h1 : e1.i1 = fr.cB.j) {e : ℤ} (he : e ≤ 0) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) :=
  col33V_rows data hk fr (col33V_first data hk fr (ordersV_of_entries data hk fr e2 elag e1) he
    hA h1)

end Runs

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.runEnd_hmax
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.window_hmax
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.below_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.chain_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.first_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.small_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.large_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry2_small
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry2_large_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry2_large
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry1_second
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry1_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.order1_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.arun_reach_from
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.arun_gain_from
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry_lag_of_vN
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.entry2_atop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.plan2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.ordersV_of_entries
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.lossV_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.gain_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.col33V_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.rows_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.run_cases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.topWindow_of_list
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.limit_le_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.mate_pos_le_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.lossV_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev2.lossV_two
