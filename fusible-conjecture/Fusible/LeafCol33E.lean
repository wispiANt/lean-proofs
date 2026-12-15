-- `LeafCol33E`: the Col33E fields by the two removal orders.
module

public import Fusible.LeafCol33

@[expose] public section

/-! **The initial column by both removal orders.**

`LeafCol33`'s `Col33E` removes the runs in one order only: the smaller run first at the successor mate
α, then the larger run. Its precision `q1 + j_B + j_A` needs every smaller one-bit step to gain,
hence field 2 (the source `Y(α, S^{i+1} b)` is not a successor at `j_A > 0`), for which no
criterion is compiled. The argument does not use that. It removes the runs "in both orders", lets "the second run with fixed limit mate gain at least one per
departure", and joins the two paths by determinism: `K ≥ M + j_B` and `K − s ≥ M − s₀ + j_A`.

* `reach_join`: two reaches of one fusible point are one visit (`visit_unique`).
* Order 1 (larger run first, then the smaller run at the limit mate a): `mate_frames` builds the
  frames `(a, S^i b)`; `mate_gain` proves every one-bit step gains, with **no successor
  hypothesis** (`smaller_not_succ` at the limit a); `mate_prec`, `mate_reach`.
  Its first leg, the larger run at mate β, is `Leg1`: frames `(S^i a, β)` at the fixed witness
  `N(β, α)` (`beta_frames`), each step one-bit or a reset, no precision lost
  (`leg1_reach`, `leg1_of_larger`).
* Order 2 (`PlanSteps`, smaller run first): only a floor on the smaller run (`ps_floor`), one
  place per larger step (`pa_gain`, `gainA_pos`).
* `rows_two`: the rows from the two floors. `Col33T` is the corrected data: field 2 is gone; the
  resets carry the lag (`ps_lag`), the top only when `N ≤ v`.
  `jAlignRows_of_rowCasesT : RowCasesT → JAlignRows`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33
noncomputable section

/-! ## 1. Determinism: two reaches of one point are one visit -/

/-- **Determinism** ("Determinism makes the two orders give the same visit").
Two reaches of one fusible point combine at the larger precision and the larger count. -/
theorem reach_join {v y : ℚ} {n p d p' d' : ℕ} (fy : IsFusible y) (h : Reach v n y p d)
    (h' : Reach v n y p' d') : Reach v n y (max p p') (max d d') := by
  obtain ⟨d1, m1, t1, dd1, pp1⟩ := h
  obtain ⟨d2, m2, t2, dd2, pp2⟩ := h'
  obtain ⟨e1, e2⟩ := Leaf_walkapi.visit_unique fy (t1.lower (by norm_num : (1:ℚ) ≤ 2))
    (t2.lower (by norm_num : (1:ℚ) ≤ 2))
  subst e1 e2
  exact ⟨d1, m1, t1, max_le dd1 dd2, max_le pp1 pp2⟩

section Orders
variable {P v X V : ℚ} {H k : ℕ}

/-! ## 2. Order 1, second run: the smaller run at the limit mate a -/

/-- **The frames `(a, S^i b)`** (the smaller run "with fixed limit
mate" a). Every `(a, S^i b)` with `i ≤ i1` and `S^{i1} b ≤ a` has a virtual frame, and the one at
`i = 0` is the frame itself. -/
theorem mate_frames {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {i1 : ℕ} (hi1 : i1 ≤ fr.cB.j)
    (cross : Splits.sj fr.cB.core i1 ≤ fr.cA.core) :
    ∃ G : ℕ → VFrame, G 0 = toV fr ∧ ∀ i ≤ i1,
      (G i).a = fr.cA.core ∧ (G i).b.val = Splits.sj fr.cB.core i := by
  obtain ⟨-, -, -, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have BP : fr.B ≤ P := Bv.trans data.cut
  have αB : fr.cA.stage < fr.B := (Leaf_headrow.core_order data hk fr).2
  have aB : fr.cA.core < fr.B := lt_of_le_of_lt (Leaf_headrow.core_le_stage fr.cA) αB
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have b1 : 1 ≤ fr.cB.core := WalkAdapter.core_one fr.cB
  have fβ : IsFusible fr.cB.stage := by rw [← fr.cB.run]; exact fus_sj fb0 _
  have β1 : 1 ≤ fr.cB.stage := by
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    linarith
  have wβ : OrderedOmegaDerivative ⟨fr.cB.stage, fβ, β1⟩ fr.B :=
    ((fr.cB.exact_stage ⟨fr.cB.stage, fβ, β1⟩).mpr rfl).1
  have ex : ∀ i, ∃ f : VFrame, (i = 0 → f = toV fr) ∧ (i ≤ i1 →
      f.a = fr.cA.core ∧ f.b.val = Splits.sj fr.cB.core i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · exact ⟨toV fr, fun _ => rfl, fun _ => ⟨rfl, (Leaf_runarith.sj_zero _).symm⟩⟩
    · by_cases hi : i ≤ i1
      · have biβ : Splits.sj fr.cB.core i ≤ fr.cB.stage := by
          rw [← fr.cB.run]; exact sj_le_sj _ (hi.trans hi1)
        have bia : Splits.sj fr.cB.core i ≤ fr.cA.core := (sj_le_sj _ hi).trans cross
        let bi : OmegaBase := ⟨Splits.sj fr.cB.core i, fus_sj fb0 i,
          b1.trans (S3Core.sj_ge fr.cB.core i)⟩
        have wi : OrderedOmegaDerivative bi fr.B := wβ.mono biβ
        obtain ⟨s', N', pr, -⟩ := S3Project.projection data.ih bi fa0 bia aB BP wi
        exact ⟨⟨fr.cA.core, bi, WalkAdapter.core_one fr.cA, s', N', pr⟩,
          fun h0 => absurd h0 (by omega), fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨toV fr, fun _ => rfl, fun h => absurd h hi⟩
  choose G hG0 hG using ex
  exact ⟨G, hG0 0 rfl, hG⟩

/-- A smaller step cuts within its target's height, for any run frames (`stepS_cut`, (10)). -/
theorem cutS_le (fr : Frame P v X V H k) {G : ℕ → VFrame} {j : ℕ}
    (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i) {i : ℕ} (hi : i ≤ j) :
    cutS fr G i ≤ hmax (G i).Y + 1 := by
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have hb : hmax (G i).b.val = hmax fr.cB.core + i := by rw [hGb i hi]; exact hmax_sj fb0 _
  have gB := frame_hB (G i)
  have m := le_max_right (hmax (T^[(G i).s] (G i).a)) (hmax (G i).b.val)
  unfold cutS
  omega

/-- **One gain per departure at the limit mate**. On the run
`(a, S^i b)` every one-bit step gains a place. No successor hypothesis: the source has the limit
a as larger argument, so it is not a successor (`smaller_not_succ`). -/
theorem mate_gain {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i) {i : ℕ} (hi : i < j)
    (one : OneS fr G i) : 1 ≤ gainS fr G i := by
  have ha : (G (i + 1)).a = (G i).a := by rw [hGa (i + 1) hi, hGa i hi.le]
  have hb : ∀ m, m = i ∨ m = i + 1 → (G m).b.val = Splits.sj fr.cB.core m := by
    rintro m (rfl | rfl)
    · exact hGb _ hi.le
    · exact hGb _ hi
  have e := yS_step fr ha hb one.1
  have hc := cutS_le fr hGb hi.le
  have la : Limit (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact fr.cA.limit
  have NP : (G (i + 1)).N ≤ P := by
    have h1 := vN_le (G (i + 1))
    rw [hGa (i + 1) hi] at h1
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  have ns := smaller_not_succ data.ih (G (i + 1)) la NP
  have g := gain_pos_of_not_succ (G i).fusY e hc ns
  unfold gainS
  omega

/-- Precision along the mate run, from its top `i1` at `P1` (one-bit, else the reset's). -/
def matePrec (fr : Frame P v X V H k) (G : ℕ → VFrame) (rS : ℕ → ℕ) (i1 P1 : ℕ) : ℕ → ℕ :=
  posPrec i1 P1 (fS fr G rS)

/-- **The mate run gains its length** (`K ≥ M + j_B`): from `P1`
at the top, one place per step when each reset carries its floor. -/
theorem mate_prec {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {rS : ℕ → ℕ} {i1 P1 : ℕ}
    (hGa : ∀ i ≤ i1, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ i1, (G i).b.val = Splits.sj fr.cB.core i)
    (hS : ∀ i < i1, ¬ OneS fr G i → P1 + (i1 - i) ≤ rS i) :
    P1 + i1 ≤ matePrec fr G rS i1 P1 0 := by
  have h := posPrec_unit (j := i1) (q := P1) (f := fS fr G rS) (L := P1) le_rfl
    (fun i hi p hp => by
      unfold fS
      by_cases h : OneS fr G i
      · rw [if_pos h]
        have g := mate_gain data fr hGa hGb hi h
        have c := onebit_ge (p := p) (cutS_le fr hGb hi.le)
        unfold gainS at g
        omega
      · rw [if_neg h]; exact hS i hi h) 0 (Nat.zero_le _)
  unfold matePrec
  omega

/-- **The mate run reaches the frame**. From a reach of the top `(a, S^{i1} b)`
at `P1`, each step one-bit or a reset, the frame `(a, b)` is reached at the run's precision. -/
theorem mate_reach (fr : Frame P v X V H k) {n : ℕ} {G : ℕ → VFrame} {rS : ℕ → ℕ}
    {i1 P1 c1 : ℕ} (hGa : ∀ i ≤ i1, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ i1, (G i).b.val = Splits.sj fr.cB.core i) (G0 : (G 0).Y = fr.Y)
    (hS : ∀ i < i1, OneS fr G i ∨ ∃ c, Reach v n (G i).Y (rS i) c)
    (r1 : Reach v n (G i1).Y P1 c1) : Reach v n fr.Y (matePrec fr G rS i1 P1 0) 0 := by
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have w : ∀ i < i1, JWalk v n (G (i + 1)) (matePrec fr G rS i1 P1 (i + 1)) 0 (G i)
      (matePrec fr G rS i1 P1 i) 0 := by
    intro i hi
    have hb1 := hGb (i + 1) hi
    have hb0 := hGb i hi.le
    have hf : hmax (G (i + 1)).b.val = hmax fr.cB.core + (i + 1) := by
      rw [hb1]; exact hmax_sj fb0 _
    have hg : hmax (G i).b.val = hmax fr.cB.core + i := by rw [hb0]; exact hmax_sj fb0 _
    have gB := frame_hB (G i)
    have m := le_max_right (hmax (T^[(G i).s] (G i).a)) (hmax (G i).b.val)
    have st : RunStep v n (G (i + 1)).Y (G i).Y (hmax fr.cB.core + i + 1 + (G i).s + 1)
        ((G (i + 1)).s = (G i).s) (matePrec fr G rS i1 P1 (i + 1)) 0
        (matePrec fr G rS i1 P1 i) 0 := by
      unfold matePrec
      rw [posPrec_step hi]
      unfold fS
      by_cases h : OneS fr G i
      · rw [if_pos h]
        exact Or.inl ⟨h.1, h.2, le_rfl, Nat.zero_le _⟩
      · rw [if_neg h]
        rcases hS i hi with h' | ⟨c, re⟩
        · exact absurd h' h
        · exact Or.inr (Or.inr (re.weaken le_rfl (Nat.zero_le _)))
    exact smaller_jstep (e := hmax fr.cB.core + i + 1)
      ((hGa (i + 1) hi).trans (hGa i hi.le).symm)
      (by rw [hb1, hb0]; exact Leaf_runarith.sj_succ_sub _ i) (by omega) (by omega) st
  have ch := jwalk_chain (Fr := G) (ps := matePrec fr G rS i1 P1) (cs := fun _ => 0) w i1 le_rfl
  have top : matePrec fr G rS i1 P1 i1 = P1 := posPrec_above le_rfl
  have r1' : Reach v n (G i1).Y (matePrec fr G rS i1 P1 i1) 0 := by
    rw [top]; exact r1.weaken le_rfl (Nat.zero_le _)
  have r := jwalk_reach ch r1'
  rw [G0] at r
  exact r

/-! ## 3. Order 1, first leg: the larger run at mate β -/

/-- **The frames `(S^i a, β)` at the fixed witness** ("Larger-run removal at fixed
smaller argument keeps the witness and lag, by the absence of infinite points on that run";). Given the stage frame `R0 = (α, β)` and `β ≤ a` (no order crossing), every
`(S^i a, β)`, `i ≤ j_A`, has a virtual frame with witness `N(β, α)`. -/
theorem beta_frames {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (cross : R0.b.val ≤ fr.cA.core) :
    ∃ L : ℕ → VFrame, ∀ i ≤ fr.cA.j,
      (L i).a = Splits.sj fr.cA.core i ∧ (L i).b = R0.b ∧ (L i).N = R0.N := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have αN : R0.a < R0.N := R0.proj.2.1.1
  have NP : R0.N ≤ P := by
    have h1 := vN_le R0
    rw [R0a, fr.cA.run] at h1
    linarith [fr.cA.stage_le, data.cut]
  obtain ⟨-, ⟨-, wN, minN⟩, -⟩ := R0.proj
  have ex : ∀ i, ∃ f : VFrame, i ≤ fr.cA.j →
      f.a = Splits.sj fr.cA.core i ∧ f.b = R0.b ∧ f.N = R0.N := by
    intro i
    by_cases hi : i ≤ fr.cA.j
    · have ai : IsFusible (Splits.sj fr.cA.core i) := fus_sj fa0 i
      have bai : R0.b.val ≤ Splits.sj fr.cA.core i := cross.trans (S3Core.sj_ge _ i)
      have aiN : Splits.sj fr.cA.core i < R0.N := by
        have := sj_le_sj fr.cA.core hi
        rw [← R0a] at this
        linarith
      obtain ⟨s', N', pr, NN⟩ := S3Project.projection data.ih R0.b ai bai aiN NP wN
      have rk : HasLeftRank 1 N' := pr.2.1.2.1.infinite 1
      have aN' : fr.cA.core < N' := lt_of_le_of_lt (S3Core.sj_ge _ i) pr.2.1.1
      have run := Walk6.run_below_limit fa0 rk.fusible rk.no_succ aN' fr.cA.j
      rw [← R0a] at run
      have hN' : N' = R0.N := le_antisymm NN (minN N' run pr.2.1.2.1)
      exact ⟨⟨Splits.sj fr.cA.core i, R0.b, R0.b.2.2.trans bai, s', N', pr⟩,
        fun _ => ⟨rfl, rfl, hN'⟩⟩
    · exact ⟨R0, fun h => absurd h hi⟩
  choose L hL using ex
  exact ⟨L, hL⟩

/-- Larger step i at mate β is a one-bit removal: the bit erased is the last digit of the
source Y (as `OneA`, at the frames of the leg). -/
def OneL (fr : Frame P v X V H k) (L : ℕ → VFrame) (i : ℕ) : Prop :=
  EraseAt (L (i + 1)).Y (cutA fr i)

/-- Precision update on the leg: one-bit, else the reset's. -/
def fL (fr : Frame P v X V H k) (L : ℕ → VFrame) (rL : ℕ → ℕ) (i p : ℕ) : ℕ :=
  open Classical in
  if OneL fr L i then hmax (L i).Y + 1 + (p - cutA fr i) else rL i

/-- **The first leg of order 1**: the larger run removed at the
fixed smaller argument β, from the stage frame `R0 = (α, β)`. Each step is one-bit (`OneL`), or,
where the order reverses or the bit is not last, ordinary legal fusion taken as a reach at the
current floor. -/
structure Leg1 (fr : Frame P v X V H k) (n : ℕ) (R0 : VFrame) (q1 : ℕ) where
  L : ℕ → VFrame
  hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i
  hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b
  hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N
  rL : ℕ → ℕ
  lStep : ∀ i < fr.cA.j, ¬ OneL fr L i → (∃ c, Reach v n (L i).Y (rL i) c) ∧ q1 ≤ rL i

/-- **The first leg loses no precision** (at fixed lag every step is on
the current grid; `K` never falls). -/
theorem leg1_reach (fr : Frame P v X V H k) {n : ℕ} {R0 : VFrame} {q1 c1 : ℕ}
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (lg : Leg1 fr n R0 q1)
    (r0 : Reach v n R0.Y q1 c1) :
    q1 ≤ posPrec fr.cA.j q1 (fL fr lg.L lg.rL) 0 ∧
      Reach v n (lg.L 0).Y (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) 0) 0 := by
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have cutL : ∀ i ≤ fr.cA.j, cutA fr i ≤ hmax (lg.L i).Y + 1 := by
    intro i hi
    have ha : hmax (lg.L i).a = hmax fr.cA.core + i := by
      rw [lg.hLa i hi]; exact hmax_sj fa0 _
    have gA := frame_hA (lg.L i)
    unfold cutA
    omega
  have fl : q1 ≤ posPrec fr.cA.j q1 (fL fr lg.L lg.rL) 0 := by
    refine posPrec_floor le_rfl (fun i hi p hp => ?_) 0
    unfold fL
    by_cases h : OneL fr lg.L i
    · rw [if_pos h]; have := cutL i hi.le; omega
    · rw [if_neg h]; exact (lg.lStep i hi h).2
  have w : ∀ i < fr.cA.j, JWalk v n (lg.L (i + 1))
      (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) (i + 1)) 0 (lg.L i)
      (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) i) 0 := by
    intro i hi
    have hf : hmax (lg.L (i + 1)).a = hmax fr.cA.core + (i + 1) := by
      rw [lg.hLa (i + 1) hi]; exact hmax_sj fa0 _
    have hg : hmax (lg.L i).a = hmax fr.cA.core + i := by
      rw [lg.hLa i hi.le]; exact hmax_sj fa0 _
    have gA := frame_hA (lg.L i)
    have st : RunStep v n (lg.L (i + 1)).Y (lg.L i).Y (hmax fr.cA.core + i + 1 + 1) True
        (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) (i + 1)) 0
        (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) i) 0 := by
      rw [posPrec_step hi]
      unfold fL
      by_cases h : OneL fr lg.L i
      · rw [if_pos h]
        exact Or.inl ⟨trivial, h, le_rfl, Nat.zero_le _⟩
      · rw [if_neg h]
        obtain ⟨c, re⟩ := (lg.lStep i hi h).1
        exact Or.inr (Or.inr (re.weaken le_rfl (Nat.zero_le _)))
    exact larger_jstep (e := hmax fr.cA.core + i + 1)
      ((lg.hLb (i + 1) hi).trans (lg.hLb i hi.le).symm)
      ((lg.hLN (i + 1) hi).trans (lg.hLN i hi.le).symm)
      (by rw [lg.hLa (i + 1) hi, lg.hLa i hi.le]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st
  have ch := jwalk_chain (Fr := lg.L) (ps := posPrec fr.cA.j q1 (fL fr lg.L lg.rL))
    (cs := fun _ => 0) w fr.cA.j le_rfl
  have top : posPrec fr.cA.j q1 (fL fr lg.L lg.rL) fr.cA.j = q1 := posPrec_above le_rfl
  have Ytop : (lg.L fr.cA.j).Y = R0.Y := by
    unfold VFrame.Y; rw [lg.hLa _ le_rfl, lg.hLN _ le_rfl, R0a]
  have r' : Reach v n (lg.L fr.cA.j).Y (posPrec fr.cA.j q1 (fL fr lg.L lg.rL) fr.cA.j) 0 := by
    rw [top, Ytop]; exact r0.weaken le_rfl (Nat.zero_le _)
  exact ⟨fl, jwalk_reach ch r'⟩

/-- **Order 1's first leg from the entry**: the entry, the lowering γ → β to
`R0 = (α, β)` at `q1`, then the leg, reach the top `(a, β)` of the mate run at precision ≥ q1. -/
theorem leg1_of_larger {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {x : ℚ} {g p0 d0 q1 c1 : ℕ} {E R0 : VFrame}
    (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v) (gx : EnxLimit.Grid x g) (gM : g ≤ M v n)
    (chain : Chain x (M v n) E.Y p0 d0) (lower : JWalk v n E p0 d0 R0 q1 c1)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (lg : Leg1 fr n R0 q1) {Hm : ℕ → VFrame} (hHa : (Hm fr.cB.j).a = fr.cA.core)
    (hHb : (Hm fr.cB.j).b.val = Splits.sj fr.cB.core fr.cB.j) :
    ∃ P1, q1 ≤ P1 ∧ ∃ c, Reach v n (Hm fr.cB.j).Y P1 c := by
  have r0 := jwalk_reach lower (reach_entry data.fv n fx x1 xv gx gM chain)
  obtain ⟨fl, re⟩ := leg1_reach fr R0a lg r0
  have e : lg.L 0 = Hm fr.cB.j := vframe_eq
    (by rw [lg.hLa 0 (Nat.zero_le _), hHa]; exact Leaf_runarith.sj_zero _)
    (by rw [lg.hLb 0 (Nat.zero_le _), R0b, hHb])
  rw [e] at re
  exact ⟨_, fl, 0, re⟩

/-! ## 4. Order 2: the smaller run first (no gain asked), then the larger run at mate b -/

/-- **The first run keeps its floor**: one-bit steps never lower the precision
(`stepS_cut`), and each reset carries at least q1. No gain and no successor condition. -/
theorem ps_floor {n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n)
    (hS : ∀ i < st.iB, ¬ OneS fr st.G i → st.q1 ≤ st.rS i) : st.q1 ≤ st.ps 0 := by
  refine posPrec_floor le_rfl (fun i hi p hp => ?_) 0
  unfold fS
  by_cases h : OneS fr st.G i
  · rw [if_pos h]
    have := stepS_cut st hi
    omega
  · rw [if_neg h]; exact hS i hi h

/-- **The second run at the limit mate b gains one per step** (`K − s ≥ M − s₀ + j_A`): `gainA_pos`, and each reset carries its floor. -/
theorem pa_gain {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n)
    (hA : ∀ i < st.iA, ¬ OneA fr i → st.ps 0 + (st.iA - i) ≤ st.rA i) :
    st.ps 0 + st.iA ≤ st.prec := by
  have a0 : st.ps 0 + (st.iA - 0) ≤ st.pa 0 := by
    refine posPrec_unit le_rfl (fun i hi p hp => ?_) 0 (Nat.zero_le _)
    have hiA := st.hiA
    unfold fA
    by_cases h : OneA fr i
    · rw [if_pos h]
      have g := gainA_pos data hk fr (i := i) (by omega)
      have c := onebit_ge (p := p) (stepA_cut data hk fr (i := i) (by omega))
      unfold gainA at g
      omega
    · rw [if_neg h]
      exact hA i hi h
  unfold PlanSteps.prec
  omega

/-! ## 4b. The lag in the floor: `K − s_current` never falls -/

/-- An invariant kept by every step of a run holds at its foot. -/
theorem posPrec_inv {j q : ℕ} {f : ℕ → ℕ → ℕ} (I : ℕ → ℕ → Prop) (hq : I j q)
    (hf : ∀ i < j, ∀ p, I (i + 1) p → I i (f i p)) : ∀ i ≤ j, I i (posPrec j q f i) := by
  have key : ∀ m i, j - i = m → i ≤ j → I i (posPrec j q f i) := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      rw [posPrec_above le_rfl]
      exact hq
    | succ m ih =>
      intro i e hi
      have hij : i < j := by omega
      rw [posPrec_step hij]
      exact hf i hij _ (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

/-- **Order 2's first run keeps `K ≥ s_current + m_B`** ("Thereafter K − s_current
never falls"). One-bit steps keep the lag and do not lower K; each reset (a lag increase) carries
`s' + m_B` (`2M − s_current + 2` does when `m_B ≤ M − s_current`). -/
theorem ps_lag {n : ℕ} {fr : Frame P v X V H k} (st : PlanSteps fr n) {mB : ℕ}
    (top : (st.G st.iB).s + mB ≤ st.q1)
    (hS : ∀ i < st.iB, ¬ OneS fr st.G i → (st.G i).s + mB ≤ st.rS i) :
    (st.G 0).s + mB ≤ st.ps 0 := by
  refine posPrec_inv (fun i p => (st.G i).s + mB ≤ p) top (fun i hi p hp => ?_) 0
    (Nat.zero_le _)
  show (st.G i).s + mB ≤ fS fr st.G st.rS i p
  unfold fS
  by_cases h : OneS fr st.G i
  · rw [if_pos h]
    have := stepS_cut st hi
    have e := h.1
    have hp' : (st.G (i + 1)).s + mB ≤ p := hp
    omega
  · rw [if_neg h]; exact hS i hi h

/-- **The foot of the smaller run has the frame's lag**: `(α, b)` and
`(a, b)` have one lag, since `(a, α]` holds no stage-b witness (no infinite point on the run). -/
theorem foot_lag {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (h0a : (G 0).a = fr.cA.stage) (h0b : (G 0).b.val = Splits.sj fr.cB.core 0) :
    (G 0).s = fr.s := by
  have fa : IsFusible fr.cA.core := fr.cA.limit.1
  have eb : (G 0).b = baseOf fr.cB := Subtype.ext (by rw [h0b]; exact Leaf_runarith.sj_zero _)
  have l0 : S3Project.Lag (baseOf fr.cB) fr.cA.stage (G 0).s := by
    have := (G 0).proj.1; rwa [h0a, eb] at this
  have ba : (baseOf fr.cB).val ≤ fr.cA.core := (Leaf_headrow.core_order data hk fr).1
  have aα := Leaf_headrow.core_le_stage fr.cA
  have lα : S3Project.Lag (baseOf fr.cB) fr.cA.stage fr.s := by
    rcases aα.lt_or_eq with lt | eq
    · refine (Leaf_largerwitness.lag_iff_of_no_witness data.ih (baseOf fr.cB) fr.s fa ba lt
        (by linarith [fr.cA.stage_le, data.cut]) fun y ay yα w => ?_).mp fr.proj.1
      have rk : HasLeftRank 1 y := w.infinite 1
      have run := Walk6.run_below_limit fa rk.fusible rk.no_succ ay fr.cA.j
      rw [fr.cA.run] at run
      linarith
    · rw [← eq]; exact fr.proj.1
  exact S3Project.Lag.unique l0 lα

/-- **Above v the top already carries the lag**: with `v < N`, the lag
at `(α, β)` is at most the frame's (`lag_mono`), and the entry lemma's bound holds (`col_lag_of_vN`). -/
theorem top_lag_of_vN {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) (vN : v < fr.N) :
    (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 := by
  have h0 : S3Project.Lag (G 0).b fr.cA.stage (G 0).s := by
    have := (G 0).proj.1; rwa [hGa 0 (Nat.zero_le _)] at this
  have h1 : S3Project.Lag (G fr.cB.j).b fr.cA.stage (G fr.cB.j).s := by
    have := (G fr.cB.j).proj.1; rwa [hGa _ le_rfl] at this
  have bb : (G 0).b.val ≤ (G fr.cB.j).b.val := by
    rw [hGb 0 (Nat.zero_le _), hGb _ le_rfl]; exact sj_le_sj _ (Nat.zero_le _)
  have mono := lag_mono bb h0 h1
  have foot := foot_lag data hk fr (hGa 0 (Nat.zero_le _)) (hGb 0 (Nat.zero_le _))
  have lag := col_lag_of_vN data hk fr vN
  omega

/-! ## 5. The rows from the two orders -/

/-- **The `e = 1` margins on the two floors**. `F1` is order 1's
floor at the frame (`≥ M + j_B`), `P2` order 2's after its first run. Both start margins are at
least one, with one loss of one on an eligible core; at `D > h(v)+n` with both runs empty the
entry pays the time unit. -/
def Unit1T (fr : Frame P v X V H k) (n D F1 P2 q1 c1 : ℕ) : Prop :=
  ((S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ F1 ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ P2) ∨
    (fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ P2 ∧ S3Core.Eligible fr.cA.core) ∨
    (S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ F1 ∧ S3Core.Eligible fr.cB.core)) ∧
  (fr.cA.j = 0 → fr.cB.j = 0 → hmax v + n < D → M v n + 1 ≤ q1 + c1)

/-- **The rows from the two orders**. One visit at
precision `K ≥ F1` (order 1: `F1 ≥ M + j_B`) and `K ≥ P2 + j_A` (order 2), with count at least
`c1 + j_B + j_A`, meets the rows given `s + m_B ≤ P2` and, at `e = 1`, `Unit1T`. -/
theorem rows_two (fr : Frame P v X V H k) {n D : ℕ} {e : ℤ} {K d F1 P2 q1 c1 : ℕ}
    (hk : k = k0 v n D) (hF1 : F1 ≤ K) (hP2 : P2 + fr.cA.j ≤ K)
    (hd : c1 + fr.cB.j + fr.cA.j ≤ d) (hq : M v n ≤ q1) (hqP : q1 ≤ P2)
    (o1 : M v n + fr.cB.j ≤ F1) (lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ P2)
    (he : e ≤ 0 ∨ (e = 1 ∧ Unit1T fr n D F1 P2 q1 c1)) : Rows fr n D e K (d : ℤ) := by
  have cA := clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have kD : hmax v + n < D → k + 1 = M v n := by
    intro h; rw [hk]; unfold k0 M; omega
  unfold Rows
  rcases he with he | ⟨rfl, u⟩
  · refine ⟨Or.inl ⟨by omega, by omega⟩, fun _ => by omega,
      fun _ => ⟨fun _ => by omega, fun h => by omega⟩⟩
  · obtain ⟨mg, tm⟩ := u
    refine ⟨?_, fun _ => by omega, fun h => ⟨fun h1 => by omega, fun _ => ?_⟩⟩
    · rcases mg with ⟨m1, m2⟩ | ⟨m2, el⟩ | ⟨m1, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
    · have := kD h
      rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
      · rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
        · have := tm ja jb h; omega
        · omega
      · omega

/-! ## 6. The corrected data and its rows -/

/-- **The initial-column data by both orders**. `Col33E`:
* order 2 as before but **no successor condition** on the smaller run (field 2 dropped): its
  steps only keep the floor q1; its larger steps' resets carry the floor `P2 + (j_A − i)` above
  `P2`, the precision after the first run;
* order 1: a top `(a, S^{i1} b)` reached at `P1 ≥ M + (j_B − i1)` (`leg1`; `leg1_of_larger`
  builds it at `i1 = j_B` from a `Leg1`), then the smaller run at the limit mate a;
* no `lag` field: order 2's resets carry `s' + m_B` ("K − s_current never
  falls"), and the top `(α, β)` carries it only when `N ≤ v` (`top_lag_of_vN` above v);
* the `e = 1` margins `Unit1T` on the two floors. -/
structure Col33T (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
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
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core fr.cA.j
  R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  hq1 : M v n ≤ q1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  rS : ℕ → ℕ
  rA : ℕ → ℕ
  sStep : ∀ i < fr.cB.j, ¬ OneS fr G i → (∃ c, Reach v n (G i).Y (rS i) c) ∧ q1 ≤ rS i ∧
    (G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ rS i
  topLag : fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q1
  aStep : ∀ i < fr.cA.j, ¬ OneA fr i → (∃ c, Reach v n (yA fr i) (rA i) c) ∧
    posPrec fr.cB.j q1 (fS fr G rS) 0 + (fr.cA.j - i) ≤ rA i
  i1 : ℕ
  hi1 : i1 ≤ fr.cB.j
  Hm : ℕ → VFrame
  hHa : ∀ i ≤ i1, (Hm i).a = fr.cA.core
  hHb : ∀ i ≤ i1, (Hm i).b.val = Splits.sj fr.cB.core i
  P1 : ℕ
  leg1 : ∃ c, Reach v n (Hm i1).Y P1 c
  o1 : M v n + (fr.cB.j - i1) ≤ P1
  rS1 : ℕ → ℕ
  s1Step : ∀ i < i1, ¬ OneS fr Hm i → (∃ c, Reach v n (Hm i).Y (rS1 i) c) ∧ P1 + (i1 - i) ≤ rS1 i
  eCase : e ≤ 0 ∨ (e = 1 ∧ Unit1T fr n D (P1 + i1) (posPrec fr.cB.j q1 (fS fr G rS) 0) q1 c1)

/-- Order 2 of the data, as plan steps. -/
def Col33T.steps {n D : ℕ} {e : ℤ} {fr : Frame P v X V H k} (c : Col33T fr n D e) :
    PlanSteps fr n :=
  { x := c.x, g := c.g, E := c.E, p0 := c.p0, d0 := c.d0, fx := c.fx, x1 := c.x1,
    xv := c.xv, gx := c.gx, gM := c.gM, chain := c.chain, iA := fr.cA.j, iB := fr.cB.j,
    hiA := le_rfl, hiB := le_rfl, side := Or.inl rfl, R0 := c.R0, R0a := c.R0a,
    R0b := c.R0b, q1 := c.q1, c1 := c.c1, lower := c.lower, G := c.G, hGa := c.hGa,
    hGb := c.hGb, rS := c.rS, rA := c.rA,
    sAlt := fun i hi => by
      classical
      by_cases h : OneS fr c.G i
      · exact Or.inl h
      · exact Or.inr (c.sStep i hi h).1,
    aAlt := fun i hi => by
      classical
      by_cases h : OneA fr i
      · exact Or.inl h
      · exact Or.inr (c.aStep i hi h).1 }

/-- **Both orders reach the frame at one visit**. -/
theorem col33T_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33T fr n D e) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ c.P1 + c.i1 ≤ K ∧
      posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0 + fr.cA.j ≤ K ∧
      c.c1 + fr.cB.j + fr.cA.j ≤ d := by
  have r2 : Reach v n fr.Y c.steps.prec (c.c1 + fr.cB.j + fr.cA.j) :=
    steps_reach data hk fr c.steps
  have a2 : posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0 + fr.cA.j ≤ c.steps.prec :=
    pa_gain data hk fr c.steps (fun i hi h => (c.aStep i hi h).2)
  have G0 : c.Hm 0 = toV fr := vframe_eq (c.hHa 0 (Nat.zero_le _))
    (by rw [c.hHb 0 (Nat.zero_le _)]; exact Leaf_runarith.sj_zero _)
  obtain ⟨c0, l1⟩ := c.leg1
  have r1 := mate_reach fr (rS := c.rS1) c.hHa c.hHb (by rw [G0]; rfl) (fun i hi => by
      classical
      by_cases h : OneS fr c.Hm i
      · exact Or.inl h
      · exact Or.inr (c.s1Step i hi h).1) l1
  have p1 := mate_prec data fr c.hHa c.hHb (fun i hi h => (c.s1Step i hi h).2)
  refine ⟨max (matePrec fr c.Hm c.rS1 c.i1 c.P1 0) c.steps.prec,
    max 0 (c.c1 + fr.cB.j + fr.cA.j), reach_join (toV fr).fusY r1 r2, ?_, ?_, ?_⟩
  · exact p1.trans (le_max_left _ _)
  · exact a2.trans (le_max_right _ _)
  · exact le_max_right _ _

/-- **The corrected data meets the rows**. -/
theorem col33T_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33T fr n D e) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  obtain ⟨K, d, re, h1, h2, hd⟩ := col33T_reach data hk fr c
  have top : (c.G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.q1 := by
    by_cases vN : v < fr.N
    · have t := top_lag_of_vN data hk fr c.hGa c.hGb vN
      have q := c.hq1
      have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
      omega
    · exact c.topLag (not_lt.mp vN)
  have pl := ps_lag c.steps (mB := S3Core.clock k fr.cB.p fr.cB.i) top
    (fun i hi h => (c.sStep i hi h).2.2)
  have foot := foot_lag data hk fr (c.hGa 0 (Nat.zero_le _)) (c.hGb 0 (Nat.zero_le _))
  have lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0 := by
    rw [← foot]; exact pl
  have fl : c.q1 ≤ posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0 :=
    ps_floor c.steps (fun i hi h => (c.sStep i hi h).2.1)
  have o1 := c.o1
  have hi1 := c.hi1
  exact ⟨K, d, re, rows_two fr hk h1 h2 hd c.hq1 fl (by omega) lag c.eCase⟩

end Orders

/-! ## 7. The named input and its consumers -/

/-- **Named input `RowCasesT`**: every frame off v carries the two-order data
`Col33T`, or else a plan meeting the rows directly (as `RowCases`, `RowCasesE`). -/
def RowCasesT : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    Nonempty (Col33T fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- **`RowCasesT` gives `JAlignRows`**: the entry of order 2, then the joined visit as the walk's
last step (`JWalk.reset`). -/
theorem jAlignRows_of_rowCasesT (h : RowCasesT) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | ⟨st, rows⟩
  · obtain ⟨c⟩ := hc
    obtain ⟨K, d, re, rows⟩ := col33T_rows data hk fr c
    exact ⟨c.x, c.g, c.E, c.p0, c.d0, K, d, c.fx, c.x1, c.xv, c.gx, c.gM, c.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
  · have re := steps_reach data hk fr st
    exact ⟨st.x, st.g, st.E, st.p0, st.d0, st.prec, st.c1 + st.iB + st.iA, st.fx, st.x1,
      st.xv, st.gx, st.gM, st.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) _ _), rows⟩

/-- **`RowCasesT` gives `MovedRows`.** -/
theorem movedRows_of_rowCasesT (h : RowCasesT) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_rowCasesT h)

/-- **`RowCasesT` gives `HeadWalk`** (with `HeadRow`). -/
theorem headWalk_of_rowCasesT (hr : HeadRow) (h : RowCasesT) : HeadWalk :=
  headWalk_of_jalign hr (jAlignRows_of_rowCasesT h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.reach_join
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.mate_frames
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.mate_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.mate_prec
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.mate_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.beta_frames
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.leg1_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.leg1_of_larger
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.ps_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.pa_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.posPrec_inv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.ps_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.foot_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.top_lag_of_vN
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.rows_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.col33T_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.col33T_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.jAlignRows_of_rowCasesT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.movedRows_of_rowCasesT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_col33e.headWalk_of_rowCasesT
