-- `LeafAboveV`: the `LeafAboveV` branch of Leaf_entry.RowCasesTV (top R0 = (α, β) above v).
module

public import Fusible.LeafEntry

@[expose] public section

/-! **The `LeafAboveV` branch.**

When the top `R0 = (α, β)` lies above v (`Y_* = Z_run v`, `γ = β`),
the argument never visits the top: positions above v are "positions only". Each
removal order is entered by grid visit at its first position at or below v, the `h₀` steps before it are ignored, and the two
orders are joined by determinism.

* `entry_reach`: the first retained position, at or below v on a grid ≤ M, is reached at M.
* `planStepsOfEntry`: order 2 (smaller run first, then the larger run at mate b) entered at
  its first retained position `(S^{iA} a, S^{iB} b)` with `q1 = M`, `c1 = 0`.
* `leg_from`, `order1_top_larger`, `order1_top_smaller`: order 1 entered on its first run
  (the larger run at mate β, from any `i0 ≤ j_A`) or on its second run (the smaller run at the
  limit mate a). On the first run the top `(a, β)` of the mate run is reached at `≥ M`.
* `OrdersV`, `ordersV_reach`: both orders, one visit of the frame (`reach_join`).
* `ordersV_lag`: order 2's floor carries the frame lag, `s + m_B ≤ P2`.
* `marginV_of_loss`: at `e ≤ 0`, ignored steps of a **first** run cost no margin; ignored
  steps of a second run cost one unit each, so "at most one unit lost in one bound, on an
  eligible core" gives the level row.
* `timeV_of_gain`: the time rows from `K + c1 ≥ M + h₀` (plus one at `e = 1`).
* `rows_v`, `col33V_rows`: the rows at the joined visit.
* **Overstrong**: `RowCasesTV`'s `LeafAboveV` branch asks one `PlanSteps` to meet the rows at its own
  tracked precision. The argument joins two orders there, as `Col33T` does below v.
  `RowCasesTV2` adds the two-order branch `Col33V`; `tv2_of_tv` and `jAlignRows_of_tv2` plug it
  into the same consumer `JAlignRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e Leaf_entry
noncomputable section

/-! ## 1. Entry by grid visit at the first retained position -/

/-- **Grid visit to the first retained position** ("on entry at or below v use grid visit
from v"). A position at or below v on a grid at most M is reached at precision M. -/
theorem entry_reach {v : ℚ} {n g : ℕ} (fv : IsFusible v) (f : VFrame) (hv : f.Y ≤ v)
    (gx : EnxLimit.Grid f.Y g) (gM : g ≤ M v n) : Reach v n f.Y (M v n) 0 :=
  reach_entry fv n f.fusY f.one_lt.le hv gx gM (Chain.nil _ _)

section V
variable {P v X V : ℚ} {H k : ℕ}

/-- **Order 2 entered at its first retained position**. The steps above `(S^{iA} a, S^{iB} b)` are ignored; the entry is that position itself,
reached by grid visit at precision M with count 0. `side` says the ignored steps are a top
segment of the order: part of the first (smaller) run, or all of it and part of the second. -/
def planStepsOfEntry {n : ℕ} (fr : Frame P v X V H k) (iA iB : ℕ) (hiA : iA ≤ fr.cA.j)
    (hiB : iB ≤ fr.cB.j) (side : iA = fr.cA.j ∨ iB = 0) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core iA) (R0b : R0.b.val = Splits.sj fr.cB.core iB)
    {g : ℕ} (hv : R0.Y ≤ v) (gx : EnxLimit.Grid R0.Y g) (gM : g ≤ M v n)
    (G : ℕ → VFrame) (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) (rS rA : ℕ → ℕ)
    (sAlt : ∀ i < iB, OneS fr G i ∨ ∃ c, Reach v n (G i).Y (rS i) c)
    (aAlt : ∀ i < iA, OneA fr i ∨ ∃ c, Reach v n (yA fr i) (rA i) c) : PlanSteps fr n where
  x := R0.Y
  g := g
  E := R0
  p0 := M v n
  d0 := 0
  fx := R0.fusY
  x1 := R0.one_lt.le
  xv := hv
  gx := gx
  gM := gM
  chain := Chain.nil _ _
  iA := iA
  iB := iB
  hiA := hiA
  hiB := hiB
  side := side
  R0 := R0
  R0a := R0a
  R0b := R0b
  q1 := M v n
  c1 := 0
  lower := JWalk.nil _ _ _
  G := G
  hGa := hGa
  hGb := hGb
  rS := rS
  rA := rA
  sAlt := sAlt
  aAlt := aAlt

/-! ## 2. Order 1 entered below v -/

/-- **The first leg from any retained position**: the larger run at the
fixed smaller argument β, entered at `L i0` (`i0 ≤ j_A`) instead of the top. No precision is
lost below the entry. (`leg1_reach` is the case `i0 = j_A`.) -/
theorem leg_from (fr : Frame P v X V H k) {n : ℕ} {R0 : VFrame} {q1 c1 i0 : ℕ}
    (lg : Leg1 fr n R0 q1) (hi0 : i0 ≤ fr.cA.j) (r0 : Reach v n (lg.L i0).Y q1 c1) :
    q1 ≤ posPrec i0 q1 (fL fr lg.L lg.rL) 0 ∧
      Reach v n (lg.L 0).Y (posPrec i0 q1 (fL fr lg.L lg.rL) 0) 0 := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have cutL : ∀ i ≤ fr.cA.j, cutA fr i ≤ hmax (lg.L i).Y + 1 := by
    intro i hi
    have ha : hmax (lg.L i).a = hmax fr.cA.core + i := by
      rw [lg.hLa i hi]; exact hmax_sj fa0 _
    have gA := frame_hA (lg.L i)
    unfold cutA
    omega
  have fl : q1 ≤ posPrec i0 q1 (fL fr lg.L lg.rL) 0 := by
    refine posPrec_floor le_rfl (fun i hi p hp => ?_) 0
    have hi' : i < fr.cA.j := lt_of_lt_of_le hi hi0
    unfold fL
    by_cases h : OneL fr lg.L i
    · rw [if_pos h]; have := cutL i hi'.le; omega
    · rw [if_neg h]; exact (lg.lStep i hi' h).2
  have w : ∀ i < i0, JWalk v n (lg.L (i + 1))
      (posPrec i0 q1 (fL fr lg.L lg.rL) (i + 1)) 0 (lg.L i)
      (posPrec i0 q1 (fL fr lg.L lg.rL) i) 0 := by
    intro i hi
    have hi' : i < fr.cA.j := lt_of_lt_of_le hi hi0
    have hf : hmax (lg.L (i + 1)).a = hmax fr.cA.core + (i + 1) := by
      rw [lg.hLa (i + 1) hi']; exact hmax_sj fa0 _
    have hg : hmax (lg.L i).a = hmax fr.cA.core + i := by
      rw [lg.hLa i hi'.le]; exact hmax_sj fa0 _
    have gA := frame_hA (lg.L i)
    have st : RunStep v n (lg.L (i + 1)).Y (lg.L i).Y (hmax fr.cA.core + i + 1 + 1) True
        (posPrec i0 q1 (fL fr lg.L lg.rL) (i + 1)) 0
        (posPrec i0 q1 (fL fr lg.L lg.rL) i) 0 := by
      rw [posPrec_step hi]
      unfold fL
      by_cases h : OneL fr lg.L i
      · rw [if_pos h]
        exact Or.inl ⟨trivial, h, le_rfl, Nat.zero_le _⟩
      · rw [if_neg h]
        obtain ⟨c, re⟩ := (lg.lStep i hi' h).1
        exact Or.inr (Or.inr (re.weaken le_rfl (Nat.zero_le _)))
    exact larger_jstep (e := hmax fr.cA.core + i + 1)
      ((lg.hLb (i + 1) hi').trans (lg.hLb i hi'.le).symm)
      ((lg.hLN (i + 1) hi').trans (lg.hLN i hi'.le).symm)
      (by rw [lg.hLa (i + 1) hi', lg.hLa i hi'.le]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st
  have ch := jwalk_chain (Fr := lg.L) (ps := posPrec i0 q1 (fL fr lg.L lg.rL))
    (cs := fun _ => 0) w i0 le_rfl
  have top : posPrec i0 q1 (fL fr lg.L lg.rL) i0 = q1 := posPrec_above le_rfl
  have r' : Reach v n (lg.L i0).Y (posPrec i0 q1 (fL fr lg.L lg.rL) i0) 0 := by
    rw [top]; exact r0.weaken le_rfl (Nat.zero_le _)
  exact ⟨fl, jwalk_reach ch r'⟩

/-- **Order 1 entered on its first run**: the larger run at mate β
is entered by grid visit at its first position `L i0` at or below v; the top `(a, β)` of the
mate run is then reached at precision at least M, with the whole smaller run still ahead
(`i1 = j_B`). Ignored first-run steps cost no margin. -/
theorem order1_top_larger {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {R0 : VFrame} (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (lg : Leg1 fr n R0 (M v n)) {i0 g : ℕ} (hi0 : i0 ≤ fr.cA.j) (hv : (lg.L i0).Y ≤ v)
    (gx : EnxLimit.Grid (lg.L i0).Y g) (gM : g ≤ M v n) {Hm : ℕ → VFrame}
    (hHa : (Hm fr.cB.j).a = fr.cA.core)
    (hHb : (Hm fr.cB.j).b.val = Splits.sj fr.cB.core fr.cB.j) :
    ∃ P1, M v n ≤ P1 ∧ ∃ c, Reach v n (Hm fr.cB.j).Y P1 c := by
  obtain ⟨fl, re⟩ := leg_from fr lg hi0 (entry_reach data.fv (lg.L i0) hv gx gM)
  have e : lg.L 0 = Hm fr.cB.j := vframe_eq
    (by rw [lg.hLa 0 (Nat.zero_le _), hHa]; exact Leaf_runarith.sj_zero _)
    (by rw [lg.hLb 0 (Nat.zero_le _), R0b, hHb])
  rw [e] at re
  exact ⟨_, fl, 0, re⟩

/-- **Order 1 entered on its second run**: the whole larger run lies
above v and the first retained position is `(a, S^{i1} b)` on the mate run; it is reached at
precision M. The `j_B − i1` ignored steps are second-run steps: each may cost a margin unit. -/
theorem order1_top_smaller {n g : ℕ} (fv : IsFusible v) (f : VFrame) (hv : f.Y ≤ v)
    (gx : EnxLimit.Grid f.Y g) (gM : g ≤ M v n) :
    ∃ P1, M v n ≤ P1 ∧ ∃ c, Reach v n f.Y P1 c :=
  ⟨M v n, le_rfl, 0, entry_reach fv f hv gx gM⟩

/-! ## 3. Both orders, one visit -/

/-- **The two orders above v**. Order 2: plan steps entered at their
first retained position, its first run's resets carrying the floor q1 and the new lag, its
second run's resets carrying `P2 + (iA − i)`. Order 1: a top `(a, S^{i1} b)` reached at `P1 ≥ M`
(`order1_top_larger` gives `i1 = j_B`, `order1_top_smaller` any `i1`), then the smaller run at
the limit mate a. Unlike `Col33T` there is no lowering to `(α, β)`: the top is never visited. -/
structure OrdersV (fr : Frame P v X V H k) (n : ℕ) where
  st : PlanSteps fr n
  hq1 : M v n ≤ st.q1
  sStep : ∀ i < st.iB, ¬ OneS fr st.G i →
    st.q1 ≤ st.rS i ∧ (st.G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ st.rS i
  topLag : (st.G st.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ st.q1
  aStep : ∀ i < st.iA, ¬ OneA fr i → st.ps 0 + (st.iA - i) ≤ st.rA i
  i1 : ℕ
  hi1 : i1 ≤ fr.cB.j
  Hm : ℕ → VFrame
  hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core
  hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i
  P1 : ℕ
  hP1 : M v n ≤ P1
  leg1 : ∃ c, Reach v n (Hm i1).Y P1 c
  rS1 : ℕ → ℕ
  s1Step : ∀ i < i1, ¬ OneS fr Hm i → (∃ c, Reach v n (Hm i).Y (rS1 i) c) ∧ P1 + (i1 - i) ≤ rS1 i

/-- **One visit by both orders**: order 1 gives `K ≥ P1 + i1`
(`mate_prec`), order 2 gives `K ≥ P2 + iA` (`pa_gain`), and the count is order 2's. -/
theorem ordersV_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ o.P1 + o.i1 ≤ K ∧ o.st.ps 0 + o.st.iA ≤ K ∧
      o.st.c1 + o.st.iB + o.st.iA ≤ d := by
  have r2 : Reach v n fr.Y o.st.prec (o.st.c1 + o.st.iB + o.st.iA) := steps_reach data hk fr o.st
  have a2 : o.st.ps 0 + o.st.iA ≤ o.st.prec := pa_gain data hk fr o.st o.aStep
  have G0 : o.Hm 0 = toV fr := vframe_eq (o.hHa 0 (Nat.zero_le _))
    (by rw [o.hHb 0 (Nat.zero_le _)]; exact Leaf_runarith.sj_zero _)
  obtain ⟨c0, l1⟩ := o.leg1
  have r1 := mate_reach fr (rS := o.rS1) o.hHa o.hHb (by rw [G0]; rfl) (fun i hi => by
      classical
      by_cases h : OneS fr o.Hm i
      · exact Or.inl h
      · exact Or.inr (o.s1Step i hi h).1) l1
  have p1 := mate_prec data fr o.hHa o.hHb (fun i hi h => (o.s1Step i hi h).2)
  refine ⟨max (matePrec fr o.Hm o.rS1 o.i1 o.P1 0) o.st.prec,
    max 0 (o.st.c1 + o.st.iB + o.st.iA), reach_join (toV fr).fusY r1 r2, ?_, ?_, ?_⟩
  · exact p1.trans (le_max_left _ _)
  · exact a2.trans (le_max_right _ _)
  · exact le_max_right _ _

/-- **Order 2's floor carries the frame lag** ("thereafter K − s_current never
falls"): from the entry's lag bound, the resets' lag floors and `foot_lag`, `s + m_B ≤ P2`. -/
theorem ordersV_lag {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ o.st.ps 0 := by
  have pl := ps_lag o.st (mB := S3Core.clock k fr.cB.p fr.cB.i) o.topLag
    (fun i hi h => (o.sStep i hi h).2)
  have foot := foot_lag data hk fr (o.st.hGa 0 (Nat.zero_le _)) (o.st.hGb 0 (Nat.zero_le _))
  rw [← foot]; exact pl

/-- **The entry's lag when the smaller run is retained whole**: with
`iB = j_B` and `v < N`, `topLag` holds (`top_lag_of_vN`). Otherwise the ignored smaller steps may
raise the lag (`lag_mono`: the lag grows as the smaller core goes down), and the entry is the
reset reach. -/
theorem topLag_whole {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n) (hB : st.iB = fr.cB.j)
    (vN : v < fr.N) (hq : M v n ≤ st.q1) :
    (st.G st.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ st.q1 := by
  have t := top_lag_of_vN data hk fr st.hGa st.hGb vN
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  rw [hB]; omega

/-! ## 4. The rows: margins and time with ignored steps -/

/-- **The level row at the two floors**: margin 1 at order 1's floor
`F1`, margin 2 at order 2's floor `F2`, with one loss of one on an eligible core. -/
def MarginV (fr : Frame P v X V H k) (e : ℤ) (F1 F2 : ℕ) : Prop :=
  (e ≤ (F1 : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e ≤ (F2 : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ)) ∨
    (e - 1 ≤ (F1 : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e ≤ (F2 : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ) ∧
      S3Core.Eligible fr.cA.core) ∨
    (e ≤ (F1 : ℤ) - (S3Core.clock k fr.cA.p fr.cA.i : ℕ) - (fr.cB.j : ℕ) ∧
      e - 1 ≤ (F2 : ℤ) - (fr.s : ℕ) - (S3Core.clock k fr.cB.p fr.cB.i : ℕ) - (fr.cA.j : ℕ) ∧
      S3Core.Eligible fr.cB.core)

/-- **The time rows with `h₀` ignored steps** (`d₀ ≥ −1+j_A+j_B−h₀`,
`τ ≥ M−1−k+K−M−h₀`), at precision K and entry count c1. -/
def TimeV (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) (K c1 h0 : ℕ) : Prop :=
  (D ≤ hmax v + n → k + 1 + h0 ≤ c1 + K) ∧
  (hmax v + n < D → (e = 0 → k + h0 ≤ c1 + K) ∧ (e = 1 → k + 2 + h0 ≤ c1 + K))

/-- **Second-run losses**: `l1` ignored steps of order 1's second
run, `l2` of order 2's. "At most one unit lost in at most one bound", and a loss only on an
eligible core (rank transfer to the rank-one top). -/
def LossV (fr : Frame P v X V H k) (l1 l2 : ℕ) : Prop :=
  (l1 = 0 ∧ l2 = 0) ∨ (l1 ≤ 1 ∧ l2 = 0 ∧ S3Core.Eligible fr.cA.core) ∨
    (l1 = 0 ∧ l2 ≤ 1 ∧ S3Core.Eligible fr.cB.core)

/-- **At `e ≤ 0` the losses give the level row**. Ignored steps of a
first run cost no margin: order 1's floor is `P1 + i1 ≥ M + j_B − (j_B − i1)` and order 2's is
`P2 + iA ≥ s + m_B + j_A − (j_A − iA)`, since `P1 ≥ M ≥ m_A` and `P2 ≥ s + m_B`
(`ordersV_lag`). So only second-run steps, `j_B − i1` and `j_A − iA`, are charged. -/
theorem marginV_of_loss {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n) {e : ℤ} (he : e ≤ 0)
    (loss : LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA)) :
    MarginV fr e (o.P1 + o.i1) (o.st.ps 0 + o.st.iA) := by
  have lag := ordersV_lag data hk fr o
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hP1 := o.hP1
  have hi1 := o.hi1
  have hiA := o.st.hiA
  unfold MarginV
  rcases loss with ⟨l1, l2⟩ | ⟨l1, l2, el⟩ | ⟨l1, l2, el⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)

/-- **The time rows from the precision**: `K + c1 ≥
M + h₀`, and one more at `e = 1` ("with two [ignored steps] use K ≥ M+1"). -/
theorem timeV_of_gain (fr : Frame P v X V H k) {n D : ℕ} {e : ℤ} {K c1 h0 : ℕ}
    (hk : k = k0 v n D) (g : M v n + h0 ≤ c1 + K) (g1 : e = 1 → M v n + h0 + 1 ≤ c1 + K) :
    TimeV fr n D e K c1 h0 := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have kD : hmax v + n < D → k + 1 = M v n := by
    intro h; rw [hk]; unfold k0 M; omega
  refine ⟨fun _ => by omega, fun h => ⟨fun _ => by have := kD h; omega,
    fun h1 => by have := kD h; have := g1 h1; omega⟩⟩

/-- **The rows at the joined visit**. Margins at the two floors
`F1, F2 ≤ K`, and the time rows at `max F1 F2` with `h₀ = j_A + j_B − (iA + iB)` ignored steps. -/
theorem rows_v (fr : Frame P v X V H k) {n D : ℕ} {e : ℤ} {K d F1 F2 c1 iA iB : ℕ}
    (hF1 : F1 ≤ K) (hF2 : F2 ≤ K) (hiA : iA ≤ fr.cA.j) (hiB : iB ≤ fr.cB.j)
    (hd : c1 + iB + iA ≤ d) (mg : MarginV fr e F1 F2)
    (tm : TimeV fr n D e (max F1 F2) c1 (fr.cA.j + fr.cB.j - (iA + iB))) :
    Rows fr n D e K (d : ℤ) := by
  have hm : max F1 F2 ≤ K := max_le hF1 hF2
  generalize max F1 F2 = m at tm hm
  obtain ⟨t1, t2⟩ := tm
  unfold Rows
  refine ⟨?_, fun h => by have := t1 h; omega,
    fun h => ⟨fun h0 => by have := (t2 h).1 h0; omega, fun h1 => by have := (t2 h).2 h1; omega⟩⟩
  rcases mg with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)

/-! ## 5. The `LeafAboveV` data and its rows -/

/-- **The `LeafAboveV` data**: both orders entered below v, the
level row at the two floors, and the time rows with the ignored steps. `marginV_of_loss` and
`timeV_of_gain` discharge `margin` and `time` from the loss and gain statements. -/
structure Col33V (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  o : OrdersV fr n
  margin : MarginV fr e (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
  time : TimeV fr n D e (max (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)) o.st.c1
    (fr.cA.j + fr.cB.j - (o.st.iA + o.st.iB))

/-- **The `LeafAboveV` data meets the rows at one visit**. -/
theorem col33V_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33V fr n D e) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  obtain ⟨K, d, re, h1, h2, hd⟩ := ordersV_reach data hk fr c.o
  exact ⟨K, d, re, rows_v fr h1 h2 c.o.st.hiA c.o.st.hiB hd c.margin c.time⟩

/-- **`Col33V` from the statements**: at `e ≤ 0`, the
second-run losses (`LossV`) and the gain `K + c1 ≥ M + h₀` at order 2's floor. -/
def col33V_of_loss {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n) {e : ℤ} (he : e ≤ 0)
    (loss : LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA))
    (gain : M v n + (fr.cA.j + fr.cB.j - (o.st.iA + o.st.iB)) ≤
      o.st.c1 + max (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)) : Col33V fr n D e where
  o := o
  margin := marginV_of_loss data hk fr o he loss
  time := timeV_of_gain fr hk gain (fun h => by omega)

end V

/-! ## 6. The corrected consumer -/

/-- **Named input `RowCasesTV2`**: `RowCasesTV`
with the two-order data `Col33V` allowed above v. -/
def RowCasesTV2 : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ∀ R0 : VFrame, R0.a = Splits.sj fr.cA.core fr.cA.j →
      R0.b.val = Splits.sj fr.cB.core fr.cB.j →
      (R0.Y ≤ v → Nonempty (Col33T fr n D e) ∨
        ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)) ∧
      (v < R0.Y → Nonempty (Col33V fr n D e) ∨
        ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ))

/-- `RowCasesTV` gives `RowCasesTV2`: the new branch only widens what is accepted above v. -/
theorem tv2_of_tv (h : RowCasesTV) : RowCasesTV2 := by
  intro P v X V r n D l H data k hk fr e he hY R0 R0a R0b
  obtain ⟨lo, hi⟩ := h data hk fr e he hY R0 R0a R0b
  exact ⟨lo, fun hv => Or.inr (hi hv)⟩

/-- **`RowCasesTV2` gives `JAlignRows`** (and so `MovedRows`, `HeadWalk`): each branch gives one
visit of the frame meeting the rows, entered as the walk's last `JWalk.reset`. -/
theorem jAlignRows_of_tv2 (h : RowCasesTV2) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨R0, R0a, R0b⟩ := top_frame data hk fr
  obtain ⟨lo, hi⟩ := h data hk fr e he hY R0 R0a R0b
  have plan : (∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)) →
      ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 q d : ℕ),
        IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
        Chain x (M v n) f.Y p0 d0 ∧ JWalk v n f p0 d0 (toV fr) q d ∧ Rows fr n D e q (d : ℤ) := by
    rintro ⟨st, rows⟩
    have re := steps_reach data hk fr st
    exact ⟨st.x, st.g, st.E, st.p0, st.d0, st.prec, st.c1 + st.iB + st.iA, st.fx, st.x1,
      st.xv, st.gx, st.gM, st.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) _ _), rows⟩
  rcases le_or_gt R0.Y v with hv | hv
  · rcases lo hv with hc | hp
    · obtain ⟨c⟩ := hc
      obtain ⟨K, d, re, rows⟩ := col33T_rows data hk fr c
      exact ⟨c.x, c.g, c.E, c.p0, c.d0, K, d, c.fx, c.x1, c.xv, c.gx, c.gM, c.chain,
        JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
    · exact plan hp
  · rcases hi hv with hc | hp
    · obtain ⟨c⟩ := hc
      obtain ⟨K, d, re, rows⟩ := col33V_rows data hk fr c
      exact ⟨c.o.st.x, c.o.st.g, c.o.st.E, c.o.st.p0, c.o.st.d0, K, d, c.o.st.fx, c.o.st.x1,
        c.o.st.xv, c.o.st.gx, c.o.st.gM, c.o.st.chain,
        JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
    · exact plan hp

theorem movedRows_of_tv2 (h : RowCasesTV2) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_tv2 h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.entry_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.planStepsOfEntry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.leg_from
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.order1_top_larger
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.order1_top_smaller
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.ordersV_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.ordersV_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.topLag_whole
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.marginV_of_loss
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.timeV_of_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.rows_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.col33V_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.col33V_of_loss
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.tv2_of_tv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.jAlignRows_of_tv2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_abovev.movedRows_of_tv2
