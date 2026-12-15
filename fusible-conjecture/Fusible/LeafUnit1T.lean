-- `LeafUnit1T`: Col33T field 5 (eCase, Unit1T).
module

public import Fusible.LeafCol33E

@[expose] public section

/-! **The `e = 1` margins of the initial column.**

`LeafCol33E`'s field 5 asks `Unit1T` on the two floors `F1 = P1 + i1` (order 1 at the top of its
second run, plus one per step) and `P2` (order 2 after its first run). The extra unit is
not on those floors: "the second run with fixed limit mate gains", "if a has rank
two each gains at least two", and "K and K − s_current each gain at least one on
the other path". Those gains raise the joined visit's precision K, not the floors.
So `Unit1T` on the floors is stronger than the argument (MISMATCH: with `j_B = 1`,
`j_A = 0`, maximal clock A, a of rank two and the top reached at exactly M, the argument has
`K ≥ M + 2` but `Unit1T` asks `P1 ≥ M + 1`).

The corrected type, `Col33U`, asks `Unit1T` at the joined visit: `F1 = K`, `P2 = K − j_A`
(one K for both margins by determinism). It is implied by the old
one (`col33U_of_col33T`) and feeds `JAlignRows` the same way (`jAlignRows_of_rowCasesU`).

Then `unit1_of_geo` proves the corrected margins from the structure of the two orders:
* `mate_gain_two`, `gainA_two`: a second-run step at a rank-two fixed mate gains two
  (`midpoint_rank_two`, `gain_one_not_rank_two`);
* `mate_extra`, `larger_extra`: so a nonempty second run gains one extra;
* the empty-run side gains on the other order (`mate_lag`, `pa_gain`);
* eligibility is `¬ HasLeftRank 2` (`eligible_iff`).
Left as named geometry (`Unit1Geo`): order crossings, reset extras, the mate run's lag floor
at `j_A = 0`, "at most one margin short" with both runs nonempty, and the no-run case. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

section Gains
variable {P v X V : ℚ} {H k : ℕ}

/-! ## 1. A rank-two fixed mate gains two per step -/

/-- **Order 1's second run at a rank-two mate a gains two** ("If a has rank two
each gains at least two"). The source `Y(a, S^{i+1} b)` has rank two
(`midpoint_rank_two`); a gain of one would make it the run end of its target, which has no rank
two (`gain_one_not_rank_two`). -/
theorem mate_gain_two {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {j : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i) {i : ℕ} (hi : i < j)
    (one : OneS fr G i) (r2 : HasLeftRank 2 fr.cA.core) : 2 ≤ gainS fr G i := by
  have g1 := mate_gain data fr hGa hGb hi one
  have ha : (G (i + 1)).a = (G i).a := by rw [hGa (i + 1) hi, hGa i hi.le]
  have hb : ∀ m, m = i ∨ m = i + 1 → (G m).b.val = Splits.sj fr.cB.core m := by
    rintro m (rfl | rfl)
    · exact hGb _ hi.le
    · exact hGb _ hi
  have e := yS_step fr ha hb one.1
  have NP : (G (i + 1)).N ≤ P := by
    have h1 := vN_le (G (i + 1))
    rw [hGa (i + 1) hi] at h1
    linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]
  have fa : IsFusible (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact fr.cA.limit.1
  have ra : HasLeftRank 2 (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact r2
  have rY : HasLeftRank 2 (G (i + 1)).Y :=
    S3Link.midpoint_rank_two data.ih fa (G (i + 1)).proj NP (Or.inr (Or.inl ra))
  have c1 : 1 ≤ cutS fr G i := by unfold cutS; omega
  by_contra hlt
  have hh : hmax (G i).Y = cutS fr G i := by unfold gainS at g1 hlt; omega
  have zY : (G (i + 1)).Y - bit (cutS fr G i - 1 + 1) = (G i).Y := by
    rw [show cutS fr G i - 1 + 1 = cutS fr G i by omega, e]; ring
  exact S3Core.gain_one_not_rank_two (K := cutS fr G i - 1) (by rw [zY]; exact (G i).fusY)
    (by rw [zY]; omega) rY

/-- **Order 2's second run at a rank-two mate b gains two** ("Likewise for B₀
when j_A > 0 using the other order"). The source `Y(S^{i+1} a, b)` has rank two. -/
theorem gainA_two {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {i : ℕ} (hi : i < fr.cA.j)
    (r2 : HasLeftRank 2 fr.cB.core) : 2 ≤ gainA fr i := by
  have g1 := gainA_pos data hk fr hi
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  obtain ⟨Fa, Fb, FN⟩ := hF (i + 1) hi
  have pr := (F (i + 1)).proj
  rw [Fa, Fb, FN] at pr
  have fa : IsFusible (Splits.sj fr.cA.core (i + 1)) := fus_sj fr.cA.limit.1 _
  have rY : HasLeftRank 2 (yA fr (i + 1)) := by
    unfold yA
    exact S3Link.midpoint_rank_two data.ih fa pr (Leaf_rectlag.frame_N_le data fr)
      (Or.inr (Or.inr r2))
  have e := yA_step fr i
  have fY : IsFusible (yA fr i) := (yA_limit data hk fr hi.le).1
  have c1 : 1 ≤ cutA fr i := by unfold cutA; omega
  by_contra hlt
  have hh : hmax (yA fr i) = cutA fr i := by unfold gainA at g1 hlt; omega
  have zY : yA fr (i + 1) - bit (cutA fr i - 1 + 1) = yA fr i := by
    rw [show cutA fr i - 1 + 1 = cutA fr i by omega, e]; ring
  exact S3Core.gain_one_not_rank_two (K := cutA fr i - 1) (by rw [zY]; exact fY)
    (by rw [zY]; omega) rY

/-! ## 2. The extra unit of a nonempty second run -/

/-- **Order 1: a nonempty mate run at a rank-two a gives one extra place**
("failure to gain that unit forces its fixed mate eligible"). Each reset carries one extra
("any lag increase gives at least one extra"). -/
theorem mate_extra {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {rS : ℕ → ℕ} {i1 P1 : ℕ}
    (hGa : ∀ i ≤ i1, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ i1, (G i).b.val = Splits.sj fr.cB.core i) (r2 : HasLeftRank 2 fr.cA.core)
    (hS : ∀ i < i1, ¬ OneS fr G i → P1 + (i1 - i) + 1 ≤ rS i) (h1 : 1 ≤ i1) :
    P1 + i1 + 1 ≤ matePrec fr G rS i1 P1 0 := by
  obtain ⟨-, h⟩ := posPrec_inv (j := i1) (q := P1) (f := fS fr G rS)
    (fun i p => P1 + (i1 - i) ≤ p ∧ (i < i1 → P1 + (i1 - i) + 1 ≤ p))
    ⟨by omega, fun h => absurd h (lt_irrefl _)⟩
    (fun i hi p hp => by
      obtain ⟨hp1, -⟩ := hp
      have key : P1 + (i1 - i) + 1 ≤ fS fr G rS i p := by
        unfold fS
        by_cases h : OneS fr G i
        · rw [if_pos h]
          have g := mate_gain_two data fr hGa hGb hi h r2
          have c := cutS_le fr hGb hi.le
          unfold gainS at g
          omega
        · rw [if_neg h]; exact hS i hi h
      exact ⟨by omega, fun _ => key⟩) 0 (Nat.zero_le _)
  have := h (by omega)
  unfold matePrec
  omega

/-- **Order 2: a nonempty larger run at a rank-two b gives one extra place**. -/
theorem larger_extra {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (st : PlanSteps fr n)
    (r2 : HasLeftRank 2 fr.cB.core)
    (hA : ∀ i < st.iA, ¬ OneA fr i → st.ps 0 + (st.iA - i) + 1 ≤ st.rA i) (h1 : 1 ≤ st.iA) :
    st.ps 0 + st.iA + 1 ≤ st.prec := by
  have hiA := st.hiA
  obtain ⟨-, h⟩ := posPrec_inv (j := st.iA) (q := st.ps 0) (f := fA fr st.rA)
    (fun i p => st.ps 0 + (st.iA - i) ≤ p ∧ (i < st.iA → st.ps 0 + (st.iA - i) + 1 ≤ p))
    ⟨by omega, fun h => absurd h (lt_irrefl _)⟩
    (fun i hi p hp => by
      obtain ⟨hp1, -⟩ := hp
      have key : st.ps 0 + (st.iA - i) + 1 ≤ fA fr st.rA i p := by
        unfold fA
        by_cases h : OneA fr i
        · rw [if_pos h]
          have g := gainA_two data hk fr (i := i) (by omega) r2
          have c := stepA_cut data hk fr (i := i) (by omega)
          unfold gainA at g
          omega
        · rw [if_neg h]; exact hA i hi h
      exact ⟨by omega, fun _ => key⟩) 0 (Nat.zero_le _)
  have := h (by omega)
  show st.ps 0 + st.iA + 1 ≤ st.pa 0
  unfold PlanSteps.pa
  omega

/-- **Order 1 gains net of lag** ("K and K − s_current each gain at least
one on the other path"). From the top lag floor, one-bit steps keep the lag and gain one; each
reset carries its new lag and the remaining steps. -/
theorem mate_lag {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {rS : ℕ → ℕ} {i1 P1 mB : ℕ}
    (hGa : ∀ i ≤ i1, (G i).a = fr.cA.core)
    (hGb : ∀ i ≤ i1, (G i).b.val = Splits.sj fr.cB.core i)
    (top : (G i1).s + mB ≤ P1)
    (hS : ∀ i < i1, ¬ OneS fr G i → (G i).s + mB + (i1 - i) ≤ rS i) :
    (G 0).s + mB + i1 ≤ matePrec fr G rS i1 P1 0 := by
  have inv := posPrec_inv (j := i1) (q := P1) (f := fS fr G rS)
    (fun i p => (G i).s + mB + (i1 - i) ≤ p)
    (show (G i1).s + mB + (i1 - i1) ≤ P1 by omega)
    (fun i hi p hp => by
      show (G i).s + mB + (i1 - i) ≤ fS fr G rS i p
      have hp' : (G (i + 1)).s + mB + (i1 - (i + 1)) ≤ p := hp
      unfold fS
      by_cases h : OneS fr G i
      · rw [if_pos h]
        have g := mate_gain data fr hGa hGb hi h
        have c := cutS_le fr hGb hi.le
        have e := h.1
        unfold gainS at g
        omega
      · rw [if_neg h]; exact hS i hi h) 0 (Nat.zero_le _)
  have h0 : (G 0).s + mB + (i1 - 0) ≤ matePrec fr G rS i1 P1 0 := inv
  omega

end Gains

/-! ## 3. The corrected type: the margins at the joined visit -/

section Corrected
variable {P v X V : ℚ} {H k : ℕ} {fr : Frame P v X V H k} {n D : ℕ} {e : ℤ}

/-- Order 1's precision at the frame. -/
def k1 (c : Col33T fr n D e) : ℕ := matePrec fr c.Hm c.rS1 c.i1 c.P1 0

/-- Order 2's precision after its first (smaller) run: `LeafCol33E`'s floor `P2`. -/
def p2 (c : Col33T fr n D e) : ℕ := posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0

/-- Order 2's precision at the frame. -/
def k2 (c : Col33T fr n D e) : ℕ := c.steps.prec

/-- **The joined visit's precision** (the two orders are one visit). -/
def jointK (c : Col33T fr n D e) : ℕ := max (k1 c) (k2 c)

/-- **What the two orders give**: the joined
visit, order 1's floor `P1 + i1 ≥ M + j_B`, order 2's gain `P2 + j_A`, and the floor and lag of
`P2`. Assembled from `LeafCol33E`'s compiled lemmas. -/
theorem col33T_facts {r : ℚ} {l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D e) :
    Reach v n fr.Y (jointK c) (c.c1 + fr.cB.j + fr.cA.j) ∧ c.P1 + c.i1 ≤ k1 c ∧
      p2 c + fr.cA.j ≤ k2 c ∧ c.q1 ≤ p2 c ∧
      fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ p2 c ∧ M v n + fr.cB.j ≤ c.P1 + c.i1 := by
  have r2 : Reach v n fr.Y c.steps.prec (c.c1 + fr.cB.j + fr.cA.j) :=
    steps_reach data hk fr c.steps
  have G0 : c.Hm 0 = toV fr := vframe_eq (c.hHa 0 (Nat.zero_le _))
    (by rw [c.hHb 0 (Nat.zero_le _)]; exact Leaf_runarith.sj_zero _)
  obtain ⟨c0, l1⟩ := c.leg1
  have r1 := mate_reach fr (rS := c.rS1) c.hHa c.hHb (by rw [G0]; rfl) (fun i hi => by
      classical
      by_cases h : OneS fr c.Hm i
      · exact Or.inl h
      · exact Or.inr (c.s1Step i hi h).1) l1
  have rj := reach_join (toV fr).fusY r1 r2
  rw [Nat.zero_max] at rj
  have a2 : p2 c + fr.cA.j ≤ k2 c :=
    pa_gain data hk fr c.steps (fun i hi h => (c.aStep i hi h).2)
  have p1 : c.P1 + c.i1 ≤ k1 c :=
    mate_prec data fr c.hHa c.hHb (fun i hi h => (c.s1Step i hi h).2)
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
  have lag : fr.s + S3Core.clock k fr.cB.p fr.cB.i ≤ p2 c := by
    rw [← foot]; exact pl
  have fl : c.q1 ≤ p2 c := ps_floor c.steps (fun i hi h => (c.sStep i hi h).2.1)
  have o1 := c.o1
  have hi1 := c.hi1
  exact ⟨rj, p1, a2, fl, lag, by omega⟩

/-- `Unit1T` only improves with its two precisions. -/
theorem unit1T_mono {F1 P2 F1' P2' q1 c1 : ℕ} (u : Unit1T fr n D F1 P2 q1 c1)
    (h1 : F1 ≤ F1') (h2 : P2 ≤ P2') : Unit1T fr n D F1' P2' q1 c1 := by
  unfold Unit1T at u ⊢
  obtain ⟨m, t⟩ := u
  refine ⟨?_, t⟩
  rcases m with ⟨a, b⟩ | ⟨b, el⟩ | ⟨a, el⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, el⟩)
  · exact Or.inr (Or.inr ⟨by omega, el⟩)

end Corrected

section Data
variable {P v X V : ℚ} {H k : ℕ}

/-- **The corrected initial-column data**. `LeafCol33E`'s `Col33T`
unchanged (taken at `e = 0`, where its `eCase` is void), with field 5 at the joined visit:
`Unit1T` with `F1 = K` and `P2 = K − j_A`, `K = jointK`. -/
structure Col33U (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  c : Col33T fr n D 0
  eCase : e ≤ 0 ∨ (e = 1 ∧ Unit1T fr n D (jointK c) (jointK c - fr.cA.j) c.q1 c.c1)

/-- **The corrected data meets the rows**, through `LeafCol33E`'s
`rows_two` at `F1 = K`, `P2 = K − j_A`. -/
theorem col33U_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (u : Col33U fr n D e) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  obtain ⟨re, p1, a2, fl, lag, o1⟩ := col33T_facts data hk fr u.c
  have hK1 : k1 u.c ≤ jointK u.c := le_max_left _ _
  have hK2 : k2 u.c ≤ jointK u.c := le_max_right _ _
  exact ⟨jointK u.c, _, re, rows_two fr hk le_rfl (by omega) le_rfl u.c.hq1 (by omega)
    (by omega) (by omega) u.eCase⟩

/-- **The old data gives the corrected data**: `Unit1T` on the floors implies it at the joined
visit, since `K ≥ P1 + i1` and `K − j_A ≥ P2`. So `Col33U` is weaker than `Col33T`. -/
def col33U_of_col33T {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (c : Col33T fr n D e) :
    Col33U fr n D e := by
  refine ⟨{ c with eCase := Or.inl le_rfl }, ?_⟩
  show e ≤ 0 ∨ (e = 1 ∧ Unit1T fr n D (jointK c) (jointK c - fr.cA.j) c.q1 c.c1)
  obtain ⟨-, p1, a2, -, -, -⟩ := col33T_facts data hk fr c
  have h1 : k1 c ≤ jointK c := le_max_left _ _
  have h2 : k2 c ≤ jointK c := le_max_right _ _
  have hp : p2 c = posPrec fr.cB.j c.q1 (fS fr c.G c.rS) 0 := rfl
  rcases c.eCase with h | ⟨he, u⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, unit1T_mono u (by omega) (by omega)⟩

/-! ## 4. Field 5 from the two orders -/

/-- **The geometric inputs left for field 5**:
* `topIn`: a nonempty smaller run keeps a nonempty mate run in
  order 1 (on an order crossing, "ordinary legal fusion"; `leg1_of_larger` has `i1 = j_B`
  when `β ≤ a`);
* `mateExtra`, `largerExtra`: at a rank-two mate a reset of a second
  run carries one place beyond the run's floor ("any lag increase gives at least one extra
  even after reserving a place for that step");
* `mateLag`, only at `j_A = 0`: order 1's mate run carries the lag
  floor `s + m_B` from its top and at each reset;
* `twoShort`: with both runs nonempty and both mates eligible,
  at most one margin is short (the intermediate limits `Y(β,a)`, `Y(b,α)`);
* `noRuns`: with no runs, the displacement check. -/
structure Unit1Geo (fr : Frame P v X V H k) {n D : ℕ} (c : Col33T fr n D 0) : Prop where
  topIn : 1 ≤ fr.cB.j → 1 ≤ c.i1
  mateExtra : HasLeftRank 2 fr.cA.core →
    ∀ i < c.i1, ¬ OneS fr c.Hm i → c.P1 + (c.i1 - i) + 1 ≤ c.rS1 i
  largerExtra : HasLeftRank 2 fr.cB.core →
    ∀ i < fr.cA.j, ¬ OneA fr i → p2 c + (fr.cA.j - i) + 1 ≤ c.rA i
  mateLag : fr.cA.j = 0 →
    (c.Hm c.i1).s + S3Core.clock k fr.cB.p fr.cB.i ≤ c.P1 ∧
    ∀ i < c.i1, ¬ OneS fr c.Hm i →
      (c.Hm i).s + S3Core.clock k fr.cB.p fr.cB.i + (c.i1 - i) ≤ c.rS1 i
  twoShort : 1 ≤ fr.cA.j → 1 ≤ fr.cB.j → ¬ HasLeftRank 2 fr.cA.core →
    ¬ HasLeftRank 2 fr.cB.core →
    S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c
  noRuns : fr.cA.j = 0 → fr.cB.j = 0 →
    Unit1T fr n D (jointK c) (jointK c - fr.cA.j) c.q1 c.c1

/-- **Field 5 at the joined visit**. Both margins are at least one
except one short margin on an eligible core:
* A side: a non-maximal clock, a rank-two a with a nonempty mate run (`mate_extra`), or an
  empty smaller run with a nonempty larger run (order 2 gains: `pa_gain`); else a is eligible;
* B side: a rank-two b with a nonempty larger run (`larger_extra`), or an empty larger run with
  a nonempty mate run (order 1 gains net of lag: `mate_lag`); else b is eligible;
* not both short: from the same cases, and `twoShort` when both runs are nonempty. -/
theorem unit1_of_geo {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0) (g : Unit1Geo fr c) :
    Unit1T fr n D (jointK c) (jointK c - fr.cA.j) c.q1 c.c1 := by
  by_cases h0 : fr.cA.j = 0 ∧ fr.cB.j = 0
  · exact g.noRuns h0.1 h0.2
  obtain ⟨-, p1, a2, fl, lag, o1⟩ := col33T_facts data hk fr c
  have hK1 : k1 c ≤ jointK c := le_max_left _ _
  have hK2 : k2 c ≤ jointK c := le_max_right _ _
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hq := c.hq1
  have hi1 := c.hi1
  have GA : HasLeftRank 2 fr.cA.core → 1 ≤ c.i1 → c.P1 + c.i1 + 1 ≤ k1 c := fun r2 h1 =>
    mate_extra data fr c.hHa c.hHb r2 (g.mateExtra r2) h1
  have GB : HasLeftRank 2 fr.cB.core → 1 ≤ fr.cA.j → p2 c + fr.cA.j + 1 ≤ k2 c :=
    fun r2 h1 => larger_extra data hk fr c.steps r2 (g.largerExtra r2) h1
  have ML : fr.cA.j = 0 → fr.s + S3Core.clock k fr.cB.p fr.cB.i + c.i1 ≤ k1 c := fun ja => by
    have m := mate_lag data fr c.hHa c.hHb (g.mateLag ja).1 (g.mateLag ja).2
    have G0 : c.Hm 0 = toV fr := vframe_eq (c.hHa 0 (Nat.zero_le _))
      (by rw [c.hHb 0 (Nat.zero_le _)]; exact Leaf_runarith.sj_zero _)
    rw [G0] at m
    exact m
  have elA : ¬ HasLeftRank 2 fr.cA.core → S3Core.Eligible fr.cA.core :=
    (S3Core.eligible_iff fr.cA.limit).mpr
  have elB : ¬ HasLeftRank 2 fr.cB.core → S3Core.Eligible fr.cB.core :=
    (S3Core.eligible_iff fr.cB.limit).mpr
  have runs : 1 ≤ fr.cA.j ∨ 1 ≤ fr.cB.j := by
    by_contra hh
    exact h0 ⟨by omega, by omega⟩
  -- A side: margin, else a is eligible
  have mA : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      ¬ HasLeftRank 2 fr.cA.core := by
    by_cases r2 : HasLeftRank 2 fr.cA.core
    · left
      rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
      · have ja : 1 ≤ fr.cA.j := by omega
        omega
      · have := GA r2 (g.topIn jb)
        omega
    · exact Or.inr r2
  -- B side: margin, else b is eligible
  have mB : fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c ∨
      ¬ HasLeftRank 2 fr.cB.core := by
    by_cases r2 : HasLeftRank 2 fr.cB.core
    · left
      rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
      · have jb : 1 ≤ fr.cB.j := by omega
        have := ML ja
        have := g.topIn jb
        omega
      · have := GB r2 ja
        omega
    · exact Or.inr r2
  -- not both short
  have one : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c := by
    rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
    · right
      have jb : 1 ≤ fr.cB.j := by omega
      have := ML ja
      have := g.topIn jb
      omega
    · rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
      · left; omega
      · by_cases ra : HasLeftRank 2 fr.cA.core
        · left
          have := GA ra (g.topIn jb)
          omega
        · by_cases rb : HasLeftRank 2 fr.cB.core
          · right
            have := GB rb ja
            omega
          · exact g.twoShort ja jb ra rb
  unfold Unit1T
  refine ⟨?_, fun ja jb _ => absurd ⟨ja, jb⟩ h0⟩
  rcases one with a | b
  · rcases mB with b | nb
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, elB nb⟩)
  · rcases mA with a | na
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, elA na⟩)

/-- **The corrected data from the two orders and the named geometry.** -/
def col33U_of_geo {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : e ≤ 0 ∨ e = 1)
    (c : Col33T fr n D 0) (g : Unit1Geo fr c) : Col33U fr n D e :=
  ⟨c, he.imp id fun h => ⟨h, unit1_of_geo data hk fr c g⟩⟩

end Data

/-! ## 5. The named inputs and their consumers -/

/-- **Named input `RowCasesU`**: as `LeafCol33E`'s `RowCasesT`, with the corrected data. -/
def RowCasesU : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    Nonempty (Col33U fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- **Named input `RowCasesG`**: every frame off v carries `LeafCol33E`'s data at `e = 0` with the
field-5 geometry `Unit1Geo` (and a carry of 0 or 1), or a plan meeting the rows directly. -/
def RowCasesG : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ((e ≤ 0 ∨ e = 1) ∧ ∃ c : Col33T fr n D 0, Unit1Geo fr c) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

/-- `RowCasesT` (`LeafCol33E`) gives `RowCasesU`: the corrected type is weaker. -/
theorem rowCasesU_of_rowCasesT (h : RowCasesT) : RowCasesU := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | hp
  · obtain ⟨c⟩ := hc
    exact Or.inl ⟨col33U_of_col33T data hk fr c⟩
  · exact Or.inr hp

/-- `RowCasesG` gives `RowCasesU` (`unit1_of_geo`). -/
theorem rowCasesU_of_rowCasesG (h : RowCasesG) : RowCasesU := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨h01, c, g⟩ | hp
  · exact Or.inl ⟨col33U_of_geo data hk fr h01 c g⟩
  · exact Or.inr hp

/-- **`RowCasesU` gives `JAlignRows`**: order 2's entry, then the joined visit as the walk's last
step (`JWalk.reset`), as `jAlignRows_of_rowCasesT`. -/
theorem jAlignRows_of_rowCasesU (h : RowCasesU) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with hc | ⟨st, rows⟩
  · obtain ⟨u⟩ := hc
    obtain ⟨K, d, re, rows⟩ := col33U_rows data hk fr u
    exact ⟨u.c.x, u.c.g, u.c.E, u.c.p0, u.c.d0, K, d, u.c.fx, u.c.x1, u.c.xv, u.c.gx, u.c.gM,
      u.c.chain, JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
  · have re := steps_reach data hk fr st
    exact ⟨st.x, st.g, st.E, st.p0, st.d0, st.prec, st.c1 + st.iB + st.iA, st.fx, st.x1,
      st.xv, st.gx, st.gM, st.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) _ _), rows⟩

/-- **`RowCasesG` gives `JAlignRows`.** -/
theorem jAlignRows_of_rowCasesG (h : RowCasesG) : JAlignRows :=
  jAlignRows_of_rowCasesU (rowCasesU_of_rowCasesG h)

theorem movedRows_of_rowCasesG (h : RowCasesG) : MovedRows :=
  movedRows_of_jalign (jAlignRows_of_rowCasesG h)

theorem headWalk_of_rowCasesG (hr : HeadRow) (h : RowCasesG) : HeadWalk :=
  headWalk_of_jalign hr (jAlignRows_of_rowCasesG h)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.mate_gain_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.gainA_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.mate_extra
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.larger_extra
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.mate_lag
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.col33T_facts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.unit1T_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.col33U_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.col33U_of_col33T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.unit1_of_geo
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.col33U_of_geo
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.rowCasesU_of_rowCasesT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.rowCasesU_of_rowCasesG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.jAlignRows_of_rowCasesU
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.jAlignRows_of_rowCasesG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.movedRows_of_rowCasesG
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_unit1t.headWalk_of_rowCasesG
