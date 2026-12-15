module

public import Fusible.Leaves14
public import Fusible.LeafLowering
public import Fusible.LeafUnit1Geo
public import Fusible.LeafAboveV2

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves15
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach
noncomputable section

/-! ## 1. Field 5 with the corrected `topIn`

`LeafUnit1T`'s `Unit1Geo.topIn : 1 ≤ j_B → 1 ≤ i1` is used only for the A-side margin at a rank-two a
(`mate_extra` needs a nonempty mate run). On a crossing order 1 has `i1 = 0` (`LeafLegCross`), so `topIn`
fails there although the margin can hold. `Unit1GeoC` asks for the margin itself (`topA`) and keeps `topIn` only at `j_A = 0`, where `LeafUnit1Geo` proves it. -/

section Geo
variable {P v X V : ℚ} {H k : ℕ}

/-- **Field 5, corrected**: `LeafUnit1T`'s `Unit1Geo` with `topIn` and `mateExtra` replaced by
the A-side margin at a rank-two a (`topA`) and `topIn` at `j_A = 0` (`topIn0`). -/
structure Unit1GeoC (fr : Frame P v X V H k) {n D : ℕ} (c : Col33T fr n D 0) : Prop where
  topA : HasLeftRank 2 fr.cA.core → 1 ≤ fr.cB.j →
    S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c
  topIn0 : fr.cA.j = 0 → 1 ≤ fr.cB.j → 1 ≤ c.i1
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

/-- `Unit1Geo` gives `Unit1GeoC`: the corrected type is weaker (its `topA` is `mate_extra` at `i1 ≥ 1`). -/
theorem geoC_of_geo {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0) (g : Unit1Geo fr c) :
    Unit1GeoC fr c where
  topA := fun r2 jb => by
    obtain ⟨-, p1, -, -, -, o1⟩ := col33T_facts data hk fr c
    have hK1 : k1 c ≤ jointK c := le_max_left _ _
    have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
    have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
    have hi1 := c.hi1
    have := mate_extra data fr c.hHa c.hHb r2 (g.mateExtra r2) (g.topIn jb)
    change c.P1 + c.i1 + 1 ≤ k1 c at this
    omega
  topIn0 := fun _ jb => g.topIn jb
  largerExtra := g.largerExtra
  mateLag := g.mateLag
  twoShort := g.twoShort
  noRuns := g.noRuns

/-- **Field 5 at the joined visit from `Unit1GeoC`**: `LeafUnit1T`'s
`unit1_of_geo`, with `topA` in place of `topIn` + `mate_extra`. -/
theorem unit1_of_geoC {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33T fr n D 0) (g : Unit1GeoC fr c) :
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
  have mA : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      ¬ HasLeftRank 2 fr.cA.core := by
    by_cases r2 : HasLeftRank 2 fr.cA.core
    · left
      rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
      · have ja : 1 ≤ fr.cA.j := by omega
        omega
      · exact g.topA r2 jb
    · exact Or.inr r2
  have mB : fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c ∨
      ¬ HasLeftRank 2 fr.cB.core := by
    by_cases r2 : HasLeftRank 2 fr.cB.core
    · left
      rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
      · have jb : 1 ≤ fr.cB.j := by omega
        have := ML ja
        have := g.topIn0 ja jb
        omega
      · have := GB r2 ja
        omega
    · exact Or.inr r2
  have one : S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK c ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK c := by
    rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
    · right
      have jb : 1 ≤ fr.cB.j := by omega
      have := ML ja
      have := g.topIn0 ja jb
      omega
    · rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
      · left; omega
      · by_cases ra : HasLeftRank 2 fr.cA.core
        · exact Or.inl (g.topA ra jb)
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

end Geo


/-! ## 2a. Rank two gains two on the second runs

`LeafResetReach` tracks order 1's mate-run resets and order 2's larger-run resets with one place gained per
non-one-bit step (`gain_seg`). At a rank-two mate the source of every such step has rank two
(`S3Link.midpoint_rank_two`), and the limit move from a rank-two point gains two (`S3Core.rank_two_gain`):
`gain2_seg`. So the second runs are tracked with gain `g = 2` at a rank-two mate (`col33T2`). This gives
`LeafUnit1Geo`'s `mateExtra`/`largerExtra` content (the A-side and B-side units at a rank-two mate) with no input,
and every other field-5 bound only improves (`jointK_mono`). -/

section Two
variable {P v X V : ℚ} {H k : ℕ}

/-- **Rank two gains two** ("if a has rank two each gains at least two"), as a
segment: `LeafResetReach`'s `gain_seg` with `S3Core.rank_two_gain` for the limit move. From a point y of left
rank two, a point z < y on a grid at most `h(y)+1` is reached at precision p + 2. -/
theorem gain2_seg {y z : ℚ} {p G : ℕ} (fy : IsFusible y) (y0 : 0 < y) (r2 : HasLeftRank 2 y)
    (fz : IsFusible z) (z1 : 1 ≤ z) (zy : z < y) (gz : EnxLimit.Grid z G)
    (hG : G ≤ hmax y + 1) : Seg y p z (p + 2) 0 := by
  intro n hn
  have ns : ¬ IsSucc y := (S3Core.limit_of_rank_one r2.pred).2.2
  obtain ⟨fw, hT, hlt⟩ := Leaf_walkapi.limit_move fy y0 ns n
  have gyn : EnxLimit.Grid y (hmax y + n) := Splits.gridF fy (by omega)
  have g2 := (S3Core.rank_two_gain r2 gyn).2
  rw [show hmax y + n + 1 = hmax y + 1 + n by omega] at g2
  have gy : EnxLimit.Grid y (hmax y + 1 + n) := Splits.gridF fy (by omega)
  have gap : z + bit (hmax y + 1 + n) ≤ y := gStep (gUp gz (by omega)) gy zy
  obtain ⟨d, m, tr, prec, -⟩ :=
    grid_visit_trace fz fw (by linarith) (by linarith) 0 G gz (by omega)
  have start : (2 : ℚ) ≤ cellR y n := by
    have h := div_le_self (gapOf_pos y).le
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
    unfold cellR
    linarith
  refine ⟨d + 1, m, .step start ?_, Nat.zero_le _, by omega⟩
  rw [hT]
  exact tr.lower (by linarith)


theorem posPrec_mono {j q q' : ℕ} {f f' : ℕ → ℕ → ℕ} (hq : q ≤ q')
    (hf : ∀ i < j, ∀ p p', p ≤ p' → f i p ≤ f' i p') :
    ∀ i, posPrec j q f i ≤ posPrec j q' f' i := by
  have key : ∀ m i, j - i = m → posPrec j q f i ≤ posPrec j q' f' i := by
    intro m
    induction m with
    | zero =>
      intro i e
      rw [posPrec_above (by omega), posPrec_above (by omega)]
      exact hq
    | succ m ih =>
      intro i e
      have hij : i < j := by omega
      rw [posPrec_step hij, posPrec_step hij]
      exact hf i hij _ _ (ih (i + 1) (by omega))
  exact fun i => key _ i rfl

/-- The larger run's update with gain `g` per non-one-bit step (`LeafResetReach`'s `updA` is `g = 1`). -/
def updA2 (fr : Frame P v X V H k) (g i p : ℕ) : ℕ :=
  open Classical in
  if OneA fr i then hmax (yA fr i) + 1 + (p - cutA fr i) else p + g

theorem astep_reach2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {F : ℕ → VFrame}
    (hF : ∀ i ≤ fr.cA.j, (F i).a = Splits.sj fr.cA.core i ∧ (F i).b = baseOf fr.cB ∧
      (F i).N = fr.N) {g : ℕ} (gl : g = 1 ∨ (g = 2 ∧ HasLeftRank 2 fr.cB.core))
    {i p c : ℕ} (hi : i < fr.cA.j) (re : Reach v n (yA fr (i + 1)) p c) :
    Reach v n (yA fr i) (updA2 fr g i p) 0 := by
  rcases gl with rfl | ⟨rfl, r2⟩
  · exact astep_reach data hk fr hF hi re
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  obtain ⟨Fa1, Fb1, FN1⟩ := hF (i + 1) hi
  obtain ⟨Fa0, Fb0, FN0⟩ := hF i hi.le
  have Y1 : (F (i + 1)).Y = yA fr (i + 1) := by unfold VFrame.Y yA; rw [Fa1, FN1]
  have Y0 : (F i).Y = yA fr i := by unfold VFrame.Y yA; rw [Fa0, FN0]
  have hf : hmax (F (i + 1)).a = hmax fr.cA.core + (i + 1) := by rw [Fa1]; exact hmax_sj fa0 _
  have hg : hmax (F i).a = hmax fr.cA.core + i := by rw [Fa0]; exact hmax_sj fa0 _
  rw [← Y1] at re
  rw [← Y0]
  unfold updA2
  by_cases h : OneA fr i
  · rw [if_pos h]
    have gA := frame_hA (F i)
    have st : RunStep v n (F (i + 1)).Y (F i).Y (hmax fr.cA.core + i + 1 + 1) True p c
        (hmax (yA fr i) + 1 + (p - cutA fr i)) 0 := by
      refine Or.inl ⟨trivial, ?_, ?_, Nat.zero_le _⟩
      · rw [Y1]; exact h
      · rw [Y0]; exact le_rfl
    exact jwalk_reach (larger_jstep (e := hmax fr.cA.core + i + 1) (Fb1.trans Fb0.symm)
      (FN1.trans FN0.symm) (by rw [Fa1, Fa0]; exact Leaf_runarith.sj_succ_sub _ i)
      (by omega) (by omega) st) re
  · rw [if_neg h]
    have rY : HasLeftRank 2 (F (i + 1)).Y := by
      have pr := (F (i + 1)).proj
      rw [Fa1, Fb1, FN1] at pr
      have fa : IsFusible (Splits.sj fr.cA.core (i + 1)) := fus_sj fa0 _
      rw [Y1]
      unfold yA
      exact S3Link.midpoint_rank_two data.ih fa pr (Leaf_rectlag.frame_N_le data fr)
        (Or.inr (Or.inr r2))
    have gz := larger_target_grid (F (i + 1)) (F i) (by rw [Fa1]; exact fus_sj fa0 _)
      (by rw [Fa0]; exact fus_sj fa0 _) (FN0.trans FN1.symm) (by omega)
    have zy : (F i).Y < (F (i + 1)).Y := by
      rw [Y0, Y1, yA_step fr i]
      linarith [bit_pos (cutA fr i)]
    exact (re.seg (gain2_seg (p := p) (F (i + 1)).fusY (by linarith [(F (i + 1)).one_lt]) rY
      (F i).fusY (F i).one_lt.le zy gz (by omega))).weaken le_rfl (Nat.zero_le _)

theorem arun_reach2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {q c g : ℕ}
    (gl : g = 1 ∨ (g = 2 ∧ HasLeftRank 2 fr.cB.core)) (top : Reach v n (yA fr fr.cA.j) q c) :
    ∀ i ≤ fr.cA.j, Reach v n (yA fr i) (posPrec fr.cA.j q (updA2 fr g) i) 0 := by
  obtain ⟨F, -, hF⟩ := larger_frames data hk fr
  have key : ∀ m i, fr.cA.j - i = m → i ≤ fr.cA.j →
      Reach v n (yA fr i) (posPrec fr.cA.j q (updA2 fr g) i) 0 := by
    intro m
    induction m with
    | zero =>
      intro i e hi
      obtain rfl : i = fr.cA.j := by omega
      rw [posPrec_above le_rfl]
      exact top.weaken le_rfl (Nat.zero_le _)
    | succ m ih =>
      intro i e hi
      have hij : i < fr.cA.j := by omega
      rw [posPrec_step hij]
      exact astep_reach2 data hk fr hF gl hij (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

theorem arun_gain2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {q L g : ℕ} (hq : L ≤ q)
    (gl : g = 1 ∨ (g = 2 ∧ HasLeftRank 2 fr.cB.core)) :
    ∀ i ≤ fr.cA.j, L + g * (fr.cA.j - i) ≤ posPrec fr.cA.j q (updA2 fr g) i :=
  posPrec_inv (fun i p => L + g * (fr.cA.j - i) ≤ p) (by simpa using hq) (fun i hi p hp => by
    have mul : g * (fr.cA.j - i) = g * (fr.cA.j - (i + 1)) + g := by
      rw [show fr.cA.j - i = (fr.cA.j - (i + 1)) + 1 by omega, Nat.mul_succ]
    have g12 : g = 1 ∨ g = 2 := by rcases gl with h' | ⟨h', -⟩ <;> omega
    have hp' : L + g * (fr.cA.j - (i + 1)) ≤ p := hp
    show L + g * (fr.cA.j - i) ≤ updA2 fr g i p
    unfold updA2
    by_cases h : OneA fr i
    · rw [if_pos h]
      have g1 := gainA_pos data hk fr hi
      have cl := stepA_cut data hk fr hi.le
      have g2 : g = 2 → 2 ≤ gainA fr i := fun hg => by
        rcases gl with h' | ⟨-, r2⟩
        · omega
        · exact gainA_two data hk fr hi r2
      unfold gainA at g1 g2
      rcases g12 with hg | hg
      · subst hg; omega
      · have := g2 hg; subst hg; omega
    · rw [if_neg h]; omega)

theorem sstep_reach2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j g : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (fA : IsFusible A) (AP : A + 1 ≤ P)
    (gl : g = 0 ∨ (g = 1 ∧ Limit A) ∨ (g = 2 ∧ HasLeftRank 2 A))
    {i p c : ℕ} (hi : i < j) (re : Reach v n (G (i + 1)).Y p c) :
    Reach v n (G i).Y (updS fr G g i p) 0 := by
  rcases gl with h0 | h1 | ⟨rfl, r2⟩
  · exact sstep_reach data fr hGa hGb fA AP (Or.inl h0) hi re
  · exact sstep_reach data fr hGa hGb fA AP (Or.inr h1) hi re
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have hb1 := hGb (i + 1) hi
  have hb0 := hGb i hi.le
  have ha : (G (i + 1)).a = (G i).a := (hGa (i + 1) hi).trans (hGa i hi.le).symm
  have hf : hmax (G (i + 1)).b.val = hmax fr.cB.core + (i + 1) := by
    rw [hb1]; exact hmax_sj fb0 _
  have hg : hmax (G i).b.val = hmax fr.cB.core + i := by rw [hb0]; exact hmax_sj fb0 _
  unfold updS
  by_cases h : OneS fr G i
  · rw [if_pos h]
    have gB := frame_hB (G i)
    have m := le_max_right (hmax (T^[(G i).s] (G i).a)) (hmax (G i).b.val)
    have st : RunStep v n (G (i + 1)).Y (G i).Y (hmax fr.cB.core + i + 1 + (G i).s + 1)
        ((G (i + 1)).s = (G i).s) p c (hmax (G i).Y + 1 + (p - cutS fr G i)) 0 :=
      Or.inl ⟨h.1, h.2, le_rfl, Nat.zero_le _⟩
    exact jwalk_reach (smaller_jstep (e := hmax fr.cB.core + i + 1) ha
      (by rw [hb1, hb0]; exact Leaf_runarith.sj_succ_sub _ i) (by omega) (by omega) st) re
  · rw [if_neg h]
    have fA1 : IsFusible (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact fA
    have AP1 : (G (i + 1)).a + 1 ≤ P := by rw [hGa (i + 1) hi]; exact AP
    have hhb : hmax (G i).b.val ≤ hmax (G (i + 1)).b.val := by omega
    have mono := run_mono fr hGa hGb hi
    unfold jumpS
    by_cases lt : (G (i + 1)).s < (G i).s
    · rw [if_pos lt]
      exact (re.seg (lagRise_seg data.ih fA1 AP1 ha.symm lt hhb p)).weaken le_rfl
        (Nat.zero_le _)
    · rw [if_neg lt]
      have hs : (G (i + 1)).s = (G i).s := by omega
      have gz := smaller_target_grid (G (i + 1)) (G i) fA1 ha.symm hs.symm hhb
      have eY : (G (i + 1)).Y = (G i).Y + bit (cutS fr G i) :=
        yS_step fr (G := G) ha (fun m hm => by
          rcases hm with hm | hm
          · rw [hm]; exact hb0
          · rw [hm]; exact hb1) hs
      have zy : (G i).Y < (G (i + 1)).Y := by rw [eY]; linarith [bit_pos (cutS fr G i)]
      have NP : (G (i + 1)).N ≤ P := by
        have := Leaf_rowcases.vN_le (G (i + 1))
        linarith
      have r2' : HasLeftRank 2 (G (i + 1)).Y := by
        have ra : HasLeftRank 2 (G (i + 1)).a := by rw [hGa (i + 1) hi]; exact r2
        exact S3Link.midpoint_rank_two data.ih fA1 (G (i + 1)).proj NP (Or.inr (Or.inl ra))
      exact (re.seg (gain2_seg (p := p) (G (i + 1)).fusY
        (by linarith [(G (i + 1)).one_lt]) r2' (G i).fusY (G i).one_lt.le zy gz
        (by omega))).weaken le_rfl (Nat.zero_le _)

theorem srun_reach2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j g q c : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = A) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (fA : IsFusible A) (AP : A + 1 ≤ P)
    (gl : g = 0 ∨ (g = 1 ∧ Limit A) ∨ (g = 2 ∧ HasLeftRank 2 A))
    (top : Reach v n (G j).Y q c) :
    ∀ i ≤ j, Reach v n (G i).Y (posPrec j q (updS fr G g) i) 0 := by
  have key : ∀ m i, j - i = m → i ≤ j →
      Reach v n (G i).Y (posPrec j q (updS fr G g) i) 0 := by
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
      exact sstep_reach2 data fr hGa hGb fA AP gl hij (ih (i + 1) (by omega) (by omega))
  exact fun i hi => key _ i rfl hi

theorem srun_gain2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {j q L g : ℕ}
    (hGa : ∀ i ≤ j, (G i).a = fr.cA.core) (hGb : ∀ i ≤ j, (G i).b.val = Splits.sj fr.cB.core i)
    (hq : L ≤ q) (gl : g = 1 ∨ (g = 2 ∧ HasLeftRank 2 fr.cA.core)) :
    ∀ i ≤ j, L + g * (j - i) ≤ posPrec j q (updS fr G g) i :=
  posPrec_inv (fun i p => L + g * (j - i) ≤ p) (by simpa using hq) (fun i hi p hp => by
    have mul : g * (j - i) = g * (j - (i + 1)) + g := by
      rw [show j - i = (j - (i + 1)) + 1 by omega, Nat.mul_succ]
    have g12 : g = 1 ∨ g = 2 := by rcases gl with h' | ⟨h', -⟩ <;> omega
    have hp' : L + g * (j - (i + 1)) ≤ p := hp
    have cl := cutS_le fr hGb hi.le
    show L + g * (j - i) ≤ updS fr G g i p
    unfold updS
    by_cases h : OneS fr G i
    · rw [if_pos h]
      have g1 := mate_gain data fr hGa hGb hi h
      have g2 : g = 2 → 2 ≤ gainS fr G i := fun hg => by
        rcases gl with h' | ⟨-, r2⟩
        · omega
        · exact mate_gain_two data fr hGa hGb hi h r2
      unfold gainS at g1 g2
      rcases g12 with hg | hg
      · subst hg; omega
      · have := g2 hg; subst hg; omega
    · rw [if_neg h]
      unfold jumpS
      rcases g12 with hg | hg <;> subst hg <;> split_ifs <;> omega)

/-- The gains of the two second runs: two at a rank-two mate, else `LeafResetReach`'s one. -/
def gMate (fr : Frame P v X V H k) : ℕ :=
  open Classical in if HasLeftRank 2 fr.cA.core then 2 else 1

def gLarger (fr : Frame P v X V H k) : ℕ :=
  open Classical in if HasLeftRank 2 fr.cB.core then 2 else 1

theorem gMate_spec (fr : Frame P v X V H k) :
    gMate fr = 1 ∨ (gMate fr = 2 ∧ HasLeftRank 2 fr.cA.core) := by
  unfold gMate
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem gLarger_spec (fr : Frame P v X V H k) :
    gLarger fr = 1 ∨ (gLarger fr = 2 ∧ HasLeftRank 2 fr.cB.core) := by
  unfold gLarger
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem one_le_mul {g x : ℕ} (hg : 1 ≤ g) : x ≤ g * x := by
  calc x = 1 * x := (one_mul x).symm
    _ ≤ g * x := Nat.mul_le_mul_right x hg

/-- **Col33T with the second runs tracked at their true gain** (`LeafResetReach`'s `col33T_of_C`, with order 1's
mate-run and order 2's larger-run resets at `p + gMate`, `p + gLarger`). -/
def col33T2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0) : Col33T fr n D 0 :=
  { col33T_of_C data hk fr c with
    rA := posPrec fr.cA.j (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0)
      (updA2 fr (gLarger fr))
    aStep := fun i hi _ => by
      have run := srun_reach data fr c.hGa c.hGb fr.cA.lag.1
        (by linarith [fr.cA.stage_le, data.cut]) (Or.inl rfl) (top_of_C data fr c)
      have r0 : Reach v n (yA fr fr.cA.j)
          (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0) 0 := by
        rw [ps_agree, ← stage_Y data hk fr c.hGa c.hGb]
        exact run 0 (Nat.zero_le _)
      refine ⟨⟨0, arun_reach2 data hk fr (gLarger_spec fr) r0 i hi.le⟩, ?_⟩
      have gn := arun_gain2 data hk fr (le_refl (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0)) (gLarger_spec fr) i hi.le
      have hg : 1 ≤ gLarger fr := by rcases gLarger_spec fr with h | ⟨h, -⟩ <;> omega
      have key := one_le_mul (x := fr.cA.j - i) hg
      show posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0 + (fr.cA.j - i) ≤
        posPrec fr.cA.j (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0) (updA2 fr (gLarger fr)) i
      omega
    rS1 := posPrec c.i1 c.P1 (updS fr c.Hm (gMate fr))
    s1Step := fun i hi _ => by
      obtain ⟨c0, l1⟩ := c.leg1
      have gl : gMate fr = 0 ∨ (gMate fr = 1 ∧ Limit fr.cA.core) ∨
          (gMate fr = 2 ∧ HasLeftRank 2 fr.cA.core) := by
        rcases gMate_spec fr with h | h
        · exact Or.inr (Or.inl ⟨h, fr.cA.limit⟩)
        · exact Or.inr (Or.inr h)
      have run := srun_reach2 data fr c.hHa c.hHb fr.cA.limit.1
        (by linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut]) gl l1
      refine ⟨⟨0, run i hi.le⟩, ?_⟩
      have gn := srun_gain2 data fr c.hHa c.hHb (le_refl c.P1) (gMate_spec fr) i hi.le
      have hg : 1 ≤ gMate fr := by rcases gMate_spec fr with h | ⟨h, -⟩ <;> omega
      have key := one_le_mul (x := c.i1 - i) hg
      show c.P1 + (c.i1 - i) ≤ posPrec c.i1 c.P1 (updS fr c.Hm (gMate fr)) i
      omega }

theorem fS_mono (fr : Frame P v X V H k) (G : ℕ → VFrame) {rS rS' : ℕ → ℕ} (h : ∀ i, rS i ≤ rS' i)
    (i p p' : ℕ) (hp : p ≤ p') : fS fr G rS i p ≤ fS fr G rS' i p' := by
  have := h i
  unfold fS
  split_ifs <;> omega

theorem fA_mono (fr : Frame P v X V H k) {rA rA' : ℕ → ℕ} (h : ∀ i, rA i ≤ rA' i)
    (i p p' : ℕ) (hp : p ≤ p') : fA fr rA i p ≤ fA fr rA' i p' := by
  have := h i
  unfold fA
  split_ifs <;> omega

/-- T2's mate-run resets are at least `LeafResetReach`'s. -/
theorem rS1_le {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0) (i : ℕ) :
    (col33T_of_C data hk fr c).rS1 i ≤ (col33T2 data hk fr c).rS1 i := by
  show posPrec c.i1 c.P1 (updS fr c.Hm 1) i ≤ posPrec c.i1 c.P1 (updS fr c.Hm (gMate fr)) i
  have hg : 1 ≤ gMate fr := by rcases gMate_spec fr with h | ⟨h, -⟩ <;> omega
  exact posPrec_mono le_rfl (fun i _ p p' hp => by
    unfold updS jumpS
    split_ifs <;> omega) i

theorem rA_le {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0) (i : ℕ) :
    (col33T_of_C data hk fr c).rA i ≤ (col33T2 data hk fr c).rA i := by
  show posPrec fr.cA.j _ (updA fr) i ≤ posPrec fr.cA.j _ (updA2 fr (gLarger fr)) i
  have hg : 1 ≤ gLarger fr := by rcases gLarger_spec fr with h | ⟨h, -⟩ <;> omega
  exact posPrec_mono le_rfl (fun i _ p p' hp => by
    unfold updA updA2
    split_ifs <;> omega) i

/-- **The joined visit only improves**: `jointK T ≤ jointK T2`. -/
theorem jointK_mono {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0) :
    jointK (col33T_of_C data hk fr c) ≤ jointK (col33T2 data hk fr c) := by
  have h1 : k1 (col33T_of_C data hk fr c) ≤ k1 (col33T2 data hk fr c) := by
    unfold k1 matePrec
    exact posPrec_mono le_rfl (fun i _ p p' hp => fS_mono fr _ (rS1_le data hk fr c) i p p' hp) 0
  have h2 : k2 (col33T_of_C data hk fr c) ≤ k2 (col33T2 data hk fr c) := by
    unfold k2 Col33T.steps PlanSteps.prec PlanSteps.pa
    exact posPrec_mono le_rfl (fun i _ p p' hp => fA_mono fr (rA_le data hk fr c) i p p' hp) 0
  exact max_le_max h1 h2

end Two

section GeoT2
variable {P v X V : ℚ} {H k : ℕ}

/-- **The geometry left for field 5 on `LeafResetReach`'s data**: `LeafUnit1Geo`'s `GeoRest` cores.
`topIn`, `mateExtra` and `largerExtra` are not asked: `topA` and the B-side unit come from the second
runs' rank-two gain (`col33T2`) and the crossed walk's. -/
structure GeoIn {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0) : Prop where
  twoCore : 1 ≤ fr.cA.j → fr.cA.j ≤ fr.cB.j → S3Core.clock k fr.cA.p fr.cA.i = M v n →
    ¬ HasLeftRank 2 fr.cA.core → ¬ HasLeftRank 2 fr.cB.core →
    S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK (col33T_of_C data hk fr c) ∨
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + fr.cA.j + 1 ≤ jointK (col33T_of_C data hk fr c)
  lamElig : fr.cA.j = 0 → fr.cB.j = 0 → 0 < fr.A - 1 - fr.cA.stage →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK (col33T_of_C data hk fr c) ∨
      S3Core.Eligible fr.cB.core
  rhoSide : fr.cA.j = 0 → fr.cB.j = 0 → fr.A - 1 - fr.cA.stage ≤ 0 →
    fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ jointK (col33T_of_C data hk fr c) ∧
      (S3Core.clock k fr.cA.p fr.cA.i + 1 ≤ jointK (col33T_of_C data hk fr c) ∨
        S3Core.Eligible fr.cA.core)
  time : fr.cA.j = 0 → fr.cB.j = 0 → hmax v + n < D → M v n + 1 ≤ c.q1 + c.c1

/-- **`Unit1GeoC` on the second-run-gain data `col33T2`** from `GeoIn`: `topA` from `mate_extra` when `i1 ≥ 1`
(the mate run gains two per reset at a rank-two a, `srun_gain2`), the argument `crossA` when `i1 = 0` (the
crossed walk's gain); `largerExtra` from `arun_gain2`; `topIn0`/`mateLag` at `j_A = 0` (`LeafUnit1Geo`); the
`GeoIn` bounds on `LeafResetReach`'s data lift by `jointK_mono`. -/
theorem geoC_of_in {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (c : Col33C fr n D 0)
    (z : fr.cA.j = 0 → c.i1 = fr.cB.j ∧ c.q1 ≤ c.P1)
    (crossA : c.i1 = 0 → HasLeftRank 2 fr.cA.core → 1 ≤ fr.cB.j →
      S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤ jointK (col33T2 data hk fr c))
    (g : GeoIn data hk fr c) :
    Unit1GeoC fr (col33T2 data hk fr c) where
  topA := fun r2 jb => by
    rcases Nat.eq_zero_or_pos c.i1 with h | h
    · exact crossA h r2 jb
    · obtain ⟨-, p1, -, -, -, o1⟩ := col33T_facts data hk fr (col33T2 data hk fr c)
      have hK1 : k1 (col33T2 data hk fr c) ≤ jointK (col33T2 data hk fr c) :=
        le_max_left _ _
      have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
      have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
      have hi1 := c.hi1
      have gm : gMate fr = 2 := by unfold gMate; rw [if_pos r2]
      have hS : ∀ i < c.i1, ¬ OneS fr c.Hm i →
          c.P1 + (c.i1 - i) + 1 ≤ (col33T2 data hk fr c).rS1 i := fun i hi _ => by
        have gn := srun_gain2 data fr c.hHa c.hHb (le_refl c.P1) (gMate_spec fr) i hi.le
        show c.P1 + (c.i1 - i) + 1 ≤ posPrec c.i1 c.P1 (updS fr c.Hm (gMate fr)) i
        rw [gm] at gn ⊢
        omega
      have := mate_extra data fr (col33T2 data hk fr c).hHa (col33T2 data hk fr c).hHb r2 hS h
      change c.P1 + c.i1 + 1 ≤ k1 (col33T2 data hk fr c) at this
      change (col33T2 data hk fr c).P1 + (col33T2 data hk fr c).i1 + 1 ≤
        k1 (col33T2 data hk fr c) at this
      omega
  topIn0 := fun hj jb => by
    have := (z hj).1
    show 1 ≤ c.i1
    omega
  largerExtra := fun r2 i hi _ => by
    have gl : gLarger fr = 2 := by unfold gLarger; rw [if_pos r2]
    have gn := arun_gain2 data hk fr
      (le_refl (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0)) (gLarger_spec fr) i hi.le
    show posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0 + (fr.cA.j - i) + 1 ≤
      posPrec fr.cA.j (posPrec fr.cB.j c.q1 (fS fr c.G (sPrec fr c.G c.q1)) 0)
        (updA2 fr (gLarger fr)) i
    rw [gl] at gn ⊢
    omega
  mateLag := fun hj => by
    obtain ⟨a, b⟩ := Leaf_unit1geo.mateLag_of_C data hk fr c hj (z hj).1 (z hj).2
    exact ⟨a, fun i hi h => (b i hi h).trans (rS1_le data hk fr c i)⟩
  twoShort := fun ja jb ra rb =>
    (Leaf_unit1geo.twoShort_of_core data hk fr (col33T_of_C data hk fr c) g.twoCore ja jb ra rb).imp
      (fun h => h.trans (jointK_mono data hk fr c)) (fun h => h.trans (jointK_mono data hk fr c))
  noRuns := fun ja jb => by
    have m := jointK_mono data hk fr c
    exact unit1T_mono (Leaf_unit1geo.noRuns_of_sides data hk fr (col33T_of_C data hk fr c) ja jb
      (g.lamElig ja jb) (g.rhoSide ja jb) (g.time ja jb)) m (by omega)

end GeoT2

/-! ## 2. The combined consumer: both corrections at once

`LeafUnit1T`'s route (`RowCasesG`) corrects field 5; `LeafAboveV`'s (`RowCasesTV2`) corrects the branch with the
top above v. Each reaches `JAlignRows` the same way: one visit of the frame meeting the rows, entered as the
walk's last `JWalk.reset`. `RowCasesH` allows both. -/

/-- **`RowCasesH`**: every frame off v has `LeafCol33E`'s two-order data with the
corrected field 5 (asked only at `e = 1`), or `LeafAboveV`'s two-order data `Col33V`, or a plan meeting the rows. -/
def RowCasesH : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    (∃ c : Col33T fr n D 0, e = 1 → Unit1GeoC fr c) ∨ Nonempty (Leaf_abovev.Col33V fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)

theorem jAlignRows_of_H (h : RowCasesH) : JAlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  rcases h data hk fr e he hY with ⟨c, g⟩ | ⟨⟨cv⟩⟩ | ⟨st, rows⟩
  · have h01 := Leaf_unit1geo.carry01 data hk he
    let u : Col33U fr n D e := ⟨c, by
      rcases h01 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, unit1_of_geoC data hk fr c (g h)⟩⟩
    obtain ⟨K, d, re, rows⟩ := col33U_rows data hk fr u
    exact ⟨c.x, c.g, c.E, c.p0, c.d0, K, d, c.fx, c.x1, c.xv, c.gx, c.gM,
      c.chain, JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
  · obtain ⟨K, d, re, rows⟩ := Leaf_abovev.col33V_rows data hk fr cv
    exact ⟨cv.o.st.x, cv.o.st.g, cv.o.st.E, cv.o.st.p0, cv.o.st.d0, K, d, cv.o.st.fx, cv.o.st.x1,
      cv.o.st.xv, cv.o.st.gx, cv.o.st.gM, cv.o.st.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) K d), rows⟩
  · have re := steps_reach data hk fr st
    exact ⟨st.x, st.g, st.E, st.p0, st.d0, st.prec, st.c1 + st.iB + st.iA, st.fx, st.x1,
      st.xv, st.gx, st.gM, st.chain,
      JWalk.reset (g := toV fr) re (JWalk.nil (toV fr) _ _), rows⟩

/-! ## 3. At or below v: Col33T from the lowering, the frames and both orders

For the top `R0 = (α, β)` at or below v:
* field 1 and field 3 (`topLag`): lowering's `field1_topLag`, under its `AboveV` (used only when the entry
  top `Y_*` is above v);
* order 2's frames `(α, S^i b)`: `LeafWalkJump`'s `smaller_frames_free`, no input;
* order 1: `order1_larger` (its `order1_of_larger`, keeping `P1 ≥ q1`) when `β ≤ a`; on a crossing, `order1_cross`, no input;
* the resets: `LeafResetReach`'s `col33T_of_C`, no input;
* field 5 at `e = 1`: `GeoIn`. -/


/-! ## 3a. Order 1 on a crossing with no input

`LeafLegCross`'s `cross_walk` takes each step that is not a one-bit erasure from `LegX` (a reset at its floor).
Those steps need no reset: on the larger run the target `Y(S^i a, β) = Y(S^{i+1} a, β) − b_{h(a)+i+2}` lies
on a grid at most `h(Y)+1` below the source, so `LeafResetReach`'s grid visit (`grid_seg`) reaches
it at the same precision; on the smaller run the source has the limit mate a, so it is not a successor and
the limit move then grid visit (`gain_seg`: "a departure from a non-successor gains") gains
one place. So the "ordinary legal fusion" needs no reset data. -/

section Cross
open Leaf_legcross (pairY pairY_fus pairY_hmax pairY_stepL pairY_stepR xsj_lt xonebit_reach xdown
  proj_low frame_cross_low)

/-- **The crossed walk with no reset input** (`LeafLegCross`'s `cross_walk` without `lStep`/`bStep`), gaining `g`
per smaller step: `g = 1` always, `g = 2` when the limit mate a has rank two. -/
theorem cross_walk_gain {P v : ℚ} {n : ℕ} (ih : IH P) {a b : ℚ} {jA jB q1 c1 g : ℕ}
    (la : Limit a) (fb : IsFusible b) (a1 : 1 ≤ a) (ba : b ≤ a)
    (cross : a < Splits.sj b jB) (aP : a + 1 ≤ P) (gl : g = 1 ∨ (g = 2 ∧ HasLeftRank 2 a))
    (r0 : Reach v n (pairY (Splits.sj a jA) (Splits.sj b jB)) q1 c1) :
    ∃ P1, q1 + g * jB ≤ P1 ∧ ∃ c, Reach v n (pairY a b) P1 c := by
  have fa : IsFusible a := la.1
  have hβ : Splits.sj b jB < b + 1 := xsj_lt b jB
  have legA : ∀ i, |Splits.sj a i - Splits.sj b jB| < 1 := by
    intro i
    have h1 := xsj_lt a i
    have h2 := S3Core.sj_ge a i
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have legB : ∀ j, |a - Splits.sj b j| < 1 := by
    intro j
    have h1 := xsj_lt b j
    have h2 := S3Core.sj_ge b j
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have fA : ∀ i, IsFusible (pairY (Splits.sj a i) (Splits.sj b jB)) := fun i =>
    pairY_fus (fus_sj fa i) (fus_sj fb jB) (legA i)
  have fB : ∀ j, IsFusible (pairY a (Splits.sj b j)) := fun j =>
    pairY_fus fa (fus_sj fb j) (legB j)
  have oneA : ∀ i, 1 ≤ pairY (Splits.sj a i) (Splits.sj b jB) := by
    intro i
    have := S3Core.sj_ge a i
    have := S3Core.sj_ge b jB
    unfold pairY
    linarith
  have oneB : ∀ j, 1 ≤ pairY a (Splits.sj b j) := by
    intro j
    have := S3Core.sj_ge b j
    unfold pairY
    linarith
  have hA : ∀ i, hmax a + i + 1 ≤ hmax (pairY (Splits.sj a i) (Splits.sj b jB)) := by
    intro i
    have h := pairY_hmax (fus_sj fa i) (fus_sj fb jB) (legA i)
    have m := le_max_left (hmax (Splits.sj a i)) (hmax (Splits.sj b jB))
    have e := hmax_sj fa i
    omega
  have hB : ∀ j, hmax b + j + 1 ≤ hmax (pairY a (Splits.sj b j)) := by
    intro j
    have h := pairY_hmax fa (fus_sj fb j) (legB j)
    have m := le_max_right (hmax a) (hmax (Splits.sj b j))
    have e := hmax_sj fb j
    omega
  -- leg A: the larger run at fixed β keeps the floor q1
  have walkA := xdown (j := jA)
    (Q := fun i => ∃ p, q1 ≤ p ∧ ∃ c, Reach v n (pairY (Splits.sj a i) (Splits.sj b jB)) p c)
    ⟨q1, le_rfl, c1, r0⟩ (by
      intro i hi ⟨p, hp, c, re⟩
      have h1 := hA (i + 1)
      have h0 := hA i
      have e := pairY_stepL a (Splits.sj b jB) i
      by_cases er : EraseAt (pairY (Splits.sj a (i + 1)) (Splits.sj b jB)) (hmax a + i + 2)
      · refine ⟨_, ?_, c, xonebit_reach (fA (i + 1)) (fA i) (oneA i) e
          (by omega) er re⟩
        omega
      · -- a grid visit: the target is the source less one aligned bit
        have gz : EnxLimit.Grid (pairY (Splits.sj a i) (Splits.sj b jB))
            (hmax (pairY (Splits.sj a (i + 1)) (Splits.sj b jB)) + 1) := by
          rw [← e]
          exact gSub (Splits.gridF (fA (i + 1)) (by omega)) (gUp (plan_bit_grid _) (by omega))
        have zy : pairY (Splits.sj a i) (Splits.sj b jB) ≤
            pairY (Splits.sj a (i + 1)) (Splits.sj b jB) := by
          rw [← e]; have := bit_pos (hmax a + i + 2); linarith
        exact ⟨p, hp, c + 0, re.seg (grid_seg (fA (i + 1)) (fA i) (oneA i) zy gz le_rfl)⟩)
  obtain ⟨pA, hpA, cA, reA⟩ := walkA 0 (Nat.zero_le _)
  rw [Leaf_runarith.sj_zero] at reA
  -- leg B: the smaller run at the limit mate a gains one place per step
  have walkB := xdown (j := jB)
    (Q := fun j => ∃ p, q1 + g * (jB - j) ≤ p ∧ ∃ c, Reach v n (pairY a (Splits.sj b j)) p c)
    ⟨pA, by simp only [Nat.sub_self, mul_zero, add_zero]; exact hpA, cA, reA⟩ (by
      intro j hj ⟨p, hp, c, re⟩
      have h1 := hB (j + 1)
      have h0 := hB j
      -- the source has the limit mate a: not a successor
      have z1 := xsj_lt b (j + 1)
      have z2 := sj_le_sj b (show j + 1 ≤ jB from hj)
      have legz : |Splits.sj b (j + 1) - a| < 1 := by
        rw [abs_sub_comm]; exact legB (j + 1)
      have YP : (Splits.sj b (j + 1) + a + 1) / 2 ≤ P := by linarith
      have lm := S3Core.limit_midpoint ih YP (InteriorPrefix.nil _) legz
        (fus_sj fb (j + 1)) la
      have ns : ¬ IsSucc (pairY a (Splits.sj b (j + 1))) := by
        rw [show pairY a (Splits.sj b (j + 1)) = (Splits.sj b (j + 1) + a + 1) / 2 by
          unfold pairY; ring]
        exact lm.2.2
      have e := pairY_stepR a b j
      -- at a rank-two mate the source has rank two (midpoint_rank)
      have r2s : g = 2 → HasLeftRank 2 (pairY a (Splits.sj b (j + 1))) := fun hg => by
        have ra : HasLeftRank 2 a := by
          rcases gl with h | ⟨-, h⟩
          · omega
          · exact h
        have r := S3Core.midpoint_rank (m := 0) (n := 2) ih YP (InteriorPrefix.nil _) legz
          (fus_sj fb (j + 1)) ra
        rw [show pairY a (Splits.sj b (j + 1)) = (Splits.sj b (j + 1) + a + 1) / 2 by
          unfold pairY; ring]
        simpa using r
      have mul : g * (jB - j) = g * (jB - (j + 1)) + g := by
        rw [show jB - j = (jB - (j + 1)) + 1 by omega, Nat.mul_succ]
      have g12 : g = 1 ∨ g = 2 := by rcases gl with h | ⟨h, -⟩ <;> omega
      by_cases er : EraseAt (pairY a (Splits.sj b (j + 1))) (hmax b + j + 2)
      · have g1 := gain_pos_of_not_succ (c := hmax b + j + 2) (fB j) (by linarith) (by omega) ns
        -- at rank two the target is not the source's run start: one more place (gain_one_not_rank_two)
        have g2 : g = 2 → hmax b + j + 2 + 1 ≤ hmax (pairY a (Splits.sj b j)) := fun hg => by
          by_contra hc
          have heq : hmax (pairY a (Splits.sj b j)) = hmax b + j + 1 + 1 := by omega
          have fw : IsFusible (pairY a (Splits.sj b (j + 1)) - bit (hmax b + j + 1 + 1)) := by
            rw [show hmax b + j + 1 + 1 = hmax b + j + 2 by omega, e]; exact fB j
          have hw : hmax (pairY a (Splits.sj b (j + 1)) - bit (hmax b + j + 1 + 1)) =
              hmax b + j + 1 + 1 := by
            rw [show hmax b + j + 1 + 1 = hmax b + j + 2 by omega, e]; omega
          exact S3Core.gain_one_not_rank_two fw hw (r2s hg)
        refine ⟨_, ?_, c, xonebit_reach (fB (j + 1)) (fB j) (oneB j) e
          (by omega) er re⟩
        rcases g12 with hg | hg
        · subst hg; omega
        · have := g2 hg; subst hg; omega
      · -- a limit departure, then a grid visit: one place gained
        have gz : EnxLimit.Grid (pairY a (Splits.sj b j))
            (hmax (pairY a (Splits.sj b (j + 1))) + 1) := by
          rw [← e]
          exact gSub (Splits.gridF (fB (j + 1)) (by omega)) (gUp (plan_bit_grid _) (by omega))
        have zy : pairY a (Splits.sj b j) < pairY a (Splits.sj b (j + 1)) := by
          rw [← e]; have := bit_pos (hmax b + j + 2); linarith
        have y0 : 0 < pairY a (Splits.sj b (j + 1)) := by linarith [oneB (j + 1)]
        rcases g12 with hg | hg
        · subst hg
          exact ⟨p + 1, by omega, c + 0,
            re.seg (gain_seg (fB (j + 1)) y0 ns (fB j) (oneB j) zy gz le_rfl)⟩
        · have r2 := r2s hg
          subst hg
          exact ⟨p + 2, by omega, c + 0,
            re.seg (gain2_seg (fB (j + 1)) y0 r2 (fB j) (oneB j) zy gz le_rfl)⟩)
  obtain ⟨pB, hpB, cB, reB⟩ := walkB 0 (Nat.zero_le _)
  rw [Leaf_runarith.sj_zero] at reB
  exact ⟨pB, by simpa using hpB, cB, reB⟩

variable {P v X V : ℚ} {H k : ℕ}

/-- **Order 1 on a crossing, no input.** Apply `cross_walk_gain` with gain two or one. -/
theorem cross_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n) (cross : fr.cA.core < f1.R0.b.val) :
    ∃ P1, f1.q1 + fr.cB.j ≤ P1 ∧ (HasLeftRank 2 fr.cA.core → f1.q1 + 2 * fr.cB.j ≤ P1) ∧
      ∃ c, Reach v n fr.Y P1 c := by
  have R0a := f1.R0a
  have R0b := f1.R0b
  rw [R0b] at cross
  obtain ⟨-, ba, hY⟩ := frame_cross_low data fr cross
  have la : Limit fr.cA.core := fr.cA.limit
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  have st := fr.cA.stage_le
  have run := fr.cA.run
  have cs := Leaf_headrow.core_le_stage fr.cA
  have cut := data.cut
  have r0 := Leaf_entry.field1_reach data.fv f1
  have lowR : f1.R0.a < f1.R0.b.val + 1 := by
    rw [R0a, R0b]
    have := xsj_lt fr.cA.core fr.cA.j
    linarith
  have NPR : f1.R0.N ≤ P := by
    have h1 := vN_le f1.R0
    rw [R0a, run] at h1
    linarith
  obtain ⟨-, -, hR⟩ := proj_low data.ih f1.R0.proj NPR lowR
  have eR : f1.R0.Y = pairY (Splits.sj fr.cA.core fr.cA.j) (Splits.sj fr.cB.core fr.cB.j) := by
    rw [← R0a, ← R0b]; exact hR
  rw [eR] at r0
  by_cases r2 : HasLeftRank 2 fr.cA.core
  · obtain ⟨P1, hP1, c, re⟩ := cross_walk_gain (g := 2) data.ih la fb (WalkAdapter.core_one fr.cA) ba
      cross (by linarith) (Or.inr ⟨rfl, r2⟩) r0
    rw [← hY] at re
    exact ⟨P1, by omega, fun _ => hP1, c, re⟩
  · obtain ⟨P1, hP1, c, re⟩ := cross_walk_gain (g := 1) data.ih la fb (WalkAdapter.core_one fr.cA) ba
      cross (by linarith) (Or.inl rfl) r0
    rw [← hY] at re
    exact ⟨P1, by omega, fun h => absurd h r2, c, re⟩

/-- **Order 1 on a crossing as `Order1` data, no input** (its `order1_of_legx` without `LegX`). -/
def order1_cross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n) (cross : fr.cA.core < f1.R0.b.val) :
    Leaves14.Order1 fr n where
  i1 := 0
  hi1 := Nat.zero_le _
  Hm := fun _ => toV fr
  hHa := fun _ _ => rfl
  hHb := fun i hi => by
    obtain rfl : i = 0 := by omega
    exact (Leaf_runarith.sj_zero _).symm
  P1 := Classical.choose (cross_reach data fr f1 cross)
  leg1 := (Classical.choose_spec (cross_reach data fr f1 cross)).2.2
  o1 := by
    have h1 := (Classical.choose_spec (cross_reach data fr f1 cross)).1
    have h2 := f1.hq1
    omega

theorem order1_cross_P1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n) (cross : fr.cA.core < f1.R0.b.val) :
    (order1_cross data fr f1 cross).i1 = 0 ∧
      (HasLeftRank 2 fr.cA.core → f1.q1 + 2 * fr.cB.j ≤ (order1_cross data fr f1 cross).P1) :=
  ⟨rfl, (Classical.choose_spec (cross_reach data fr f1 cross)).2.1⟩

end Cross

section Below
variable {P v X V : ℚ} {H k : ℕ}

/-- **Order 1 when `β ≤ a`, with its floor** (its `order1_of_larger`, stated so that `P1 ≥ q1`
is kept): the mate frames, the larger leg at mate β (`LeafResetReach`), `leg1_of_larger`. -/
theorem larger_leg {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n)
    (cross : f1.R0.b.val ≤ fr.cA.core) :
    ∃ Hm : ℕ → VFrame, (∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core ∧
      (Hm i).b.val = Splits.sj fr.cB.core i) ∧
      ∃ P1, f1.q1 ≤ P1 ∧ ∃ c, Reach v n (Hm fr.cB.j).Y P1 c := by
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← f1.R0b]; exact cross
  obtain ⟨Hm, -, hm⟩ := mate_frames data hk fr le_rfl crossB
  obtain ⟨lg⟩ := Leaf_resetreach.leg1_exists data fr f1.R0a cross (Leaf_entry.field1_reach data.fv f1)
  exact ⟨Hm, hm, leg1_of_larger data fr f1.fx f1.x1 f1.xv f1.gx f1.gM f1.chain f1.lower f1.R0a f1.R0b
    lg (hm _ le_rfl).1 (hm _ le_rfl).2⟩

def order1_larger {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n)
    (cross : f1.R0.b.val ≤ fr.cA.core) : Leaves14.Order1 fr n where
  i1 := fr.cB.j
  hi1 := le_rfl
  Hm := Classical.choose (larger_leg data hk fr f1 cross)
  hHa := fun i hi => ((Classical.choose_spec (larger_leg data hk fr f1 cross)).1 i hi).1
  hHb := fun i hi => ((Classical.choose_spec (larger_leg data hk fr f1 cross)).1 i hi).2
  P1 := Classical.choose (Classical.choose_spec (larger_leg data hk fr f1 cross)).2
  leg1 := (Classical.choose_spec (Classical.choose_spec (larger_leg data hk fr f1 cross)).2).2
  o1 := by
    have h1 := (Classical.choose_spec (Classical.choose_spec (larger_leg data hk fr f1 cross)).2).1
    have h2 := f1.hq1
    omega

theorem order1_larger_P1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (f1 : Leaf_entry.Field1 fr n)
    (cross : f1.R0.b.val ≤ fr.cA.core) :
    (order1_larger data hk fr f1 cross).i1 = fr.cB.j ∧
      f1.q1 ≤ (order1_larger data hk fr f1 cross).P1 :=
  ⟨rfl, (Classical.choose_spec (Classical.choose_spec (larger_leg data hk fr f1 cross)).2).1⟩

/-- **The inputs at or below v** for one frame and its top `R0`. -/
structure BelowIn {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ) (R0 : VFrame) : Prop where
  ab : Leaf_lowering.AboveV fr n R0
  geo : e = 1 → ∀ c : Col33C fr n D 0, c.R0 = R0 → GeoIn data hk fr c

theorem below_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (hv : R0.Y ≤ v) (bi : BelowIn data hk fr e R0) :
    ∃ c : Col33T fr n D 0, e = 1 → Unit1GeoC fr c := by
  classical
  obtain ⟨f1, f1R, -, tl⟩ := Leaf_lowering.field1_topLag data hk fr R0 R0a R0b hv bi.ab
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  by_cases hc : f1.R0.b.val ≤ fr.cA.core
  · -- β ≤ a: order 1 by the larger run first (no input)
    let q : Leaves14.Col33Q fr n :=
      ⟨f1, G, hGa, hGb, tl hGa hGb, PSum.inl (order1_larger data hk fr f1 hc)⟩
    refine ⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q), fun he => ?_⟩
    exact geoC_of_in data hk fr (Leaves14.col33C_of_Q data hk fr q)
      (fun _ => order1_larger_P1 data hk fr f1 hc)
      (fun h0 _ jb => by
        have : fr.cB.j = 0 := h0
        omega)
      (bi.geo he _ f1R)
  · -- a crossing β > a: order 1 from `LeafLegCross` (i1 = 0); then j_A ≥ 1, since j_A = 0 gives β ≤ α = a
    have cr : fr.cA.core < f1.R0.b.val := not_le.mp hc
    let q : Leaves14.Col33Q fr n := ⟨f1, G, hGa, hGb, tl hGa hGb,
      PSum.inl (order1_cross data fr f1 cr)⟩
    refine ⟨col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q), fun he => ?_⟩
    refine geoC_of_in data hk fr (Leaves14.col33C_of_Q data hk fr q) (fun hj => ?_)
      (fun _ r2 jb => ?_) (bi.geo he _ f1R)
    swap
    · -- the A-side unit on a crossing: leg B at a rank-two mate gains two per step (cross_walk_gain)
      have hP := (order1_cross_P1 data fr f1 cr).2 r2
      have hK1 : k1 (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) ≤
          jointK (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) := le_max_left _ _
      have e1 : k1 (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)) =
          (order1_cross data fr f1 cr).P1 := by
        show posPrec 0 (order1_cross data fr f1 cr).P1
          (fS fr (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)).Hm
            (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q)).rS1) 0 = _
        exact posPrec_above (le_refl 0)
      have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
      have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
      have hq := f1.hq1
      show S3Core.clock k fr.cA.p fr.cA.i + fr.cB.j + 1 ≤
        jointK (col33T2 data hk fr (Leaves14.col33C_of_Q data hk fr q))
      omega
    exfalso
    apply hc
    rw [f1.R0b, ← Leaf_unit1geo.stage_core_of_j0 fr hj, fr.cB.run]
    exact fr.order

end Below


/-! ## 3b. Above v: `LeafAboveV`'s two orders from their first retained positions

`LeafAboveV2`'s plug-in, carried out: the top `(α, β)` on grid M below `Z v` (`topWindow_of_list`, from the list
of tops), each order entered at its first retained position at or below v (`last_le`, `entry2_small` /
`entry2_large`, `entry1_first` / `entry1_second` with `order1_grid`), the entry lag (`entry_lag_of_vN` when
`v < N`), the two orders (`ordersV_of_entries`, resets proved), and `col33V_first` when both orders enter on
their first runs at `e ≤ 0`. What is left is named in `AboveIn`. -/

section Above
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_abovev Leaf_abovev2

/-- **No rank-two point in `(v, Z_run v]`** ("in `(y, y+r_y]` the only occupied points are
successors and the rank-one endpoint"): `LeafHeadLagGeo`'s `no_infinite_run` for rank two. -/
theorem no_rank_two_run {v y : ℚ} (fv : IsFusible v) (vy : v < y) (yr : y ≤ v + 2 * gapOf v)
    (r : HasLeftRank 2 y) : False := by
  rcases yr.lt_or_eq with lt | eq
  · have lt' : y < v + 1 / 2 ^ hmax v := by rw [← two_gapOf]; exact lt
    obtain ⟨j, ej, -⟩ := run_char fv r.fusible vy.le lt'
    cases j with
    | zero =>
      have : y = v := by rw [ej]; norm_num
      linarith
    | succ j =>
      have e : y = Splits.sj v (j + 1) := ej
      exact HasLeftRank.no_succ r.pred (by rw [e]; exact Theorem6.run_point_succ' fv j)
  · exact run_top_not_left_rank_two fv (by rw [← eq]; exact r)

/-- **Every frame is at or below v** ("the final Y has rank at least two and
`Y ≤ Y_* ≤ y + r_y` … Thus `Y ≤ y`"). `Y = (a+N)/2 ≤ (α+N)/2 ≤ Z v` (`N ≤ B`, `star_le_Zv`), and Y has
rank two (`midpoint_rank_two` at two limit cores), so `no_rank_two_run`. -/
theorem frame_le_v {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) :
    fr.Y ≤ v := by
  have e01 : e = 0 ∨ e = 1 := by
    rcases Leaf_headlevel.column data hk he with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inr h
    · exact h
  have NB := Leaf_headlevel.N_le_B data hk fr
  have hs := Leaf_headrow.star_le_Zv data hk fr he e01 NB
  have aα := Leaf_headrow.core_le_stage fr.cA
  have YZ : fr.Y ≤ v + 2 * gapOf v := by
    rw [← Leaf_headlevel.Z_two]
    unfold Frame.Y
    linarith
  have r2 : HasLeftRank 2 fr.Y :=
    S3Link.midpoint_rank_two data.ih fr.cA.limit.1 fr.proj (Leaf_rectlag.frame_N_le data fr)
      (Or.inl ⟨fr.cA.limit, fr.cB.limit⟩)
  by_contra h
  exact no_rank_two_run data.fv (not_le.mp h) YZ r2

/-- **The top is below the witness midpoint**: `Y(α, β) ≤ (α + B)/2`, since B is a witness of stage β above α
and N(β, α) is the first one (`Y_*` with `Z ≤ B`). -/
theorem top_le_star {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) :
    R0.Y ≤ (fr.cA.stage + fr.B) / 2 := by
  have aα : R0.a = fr.cA.stage := by rw [R0a, fr.cA.run]
  have bβ : R0.b.val ≤ fr.cB.stage := by rw [R0b, fr.cB.run]
  have aB : R0.a < fr.B := by rw [aα]; exact (Leaf_headrow.core_order data hk fr).2
  have NB : R0.N ≤ fr.B := R0.proj.2.1.2.2 fr.B aB (Leaf_headrow.witness fr.cB R0.b bβ)
  unfold VFrame.Y
  rw [aα]
  linarith

/-- **TopList off the hard columns**: at M−1 with carry one `Y_* ≤ Sv`, with carry zero and
`n ≥ 1` `Y_* ≤ S²v`; both are at most `S^{n+1} v`. -/
theorem top_list {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hard : ¬ (D + 2 = M v n ∨ (e = 0 ∧ n = 0))) :
    R0.Y ≤ Splits.sj v (n + 1) := by
  have t := top_le_star data hk fr R0 R0a R0b
  have g0 := gapOf_pos v
  have gv : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
  rw [Splits.sj_c]
  rcases Leaf_headlevel.column data hk he with ⟨-, h, -⟩ | ⟨-, nb, h⟩
  · exact absurd (Or.inl h) hard
  rcases h with rfl | rfl
  · have n1 : 1 ≤ n := by
      by_contra h0
      exact hard (Or.inr ⟨rfl, by omega⟩)
    have h2 := (Leaf_headwalk.star_le_SS data hk fr he (by simp) nb n1 le_rfl).1
    have ss : S (S v) = v + gapOf v + gapOf v / 2 := by
      rw [show S (S v) = S v + gapOf (S v) from rfl, Leaf_headwalk.gap_succ data.fv]
    have p : (1 : ℚ) / 2 ^ (hmax v + n) ≤ 1 / 2 ^ (hmax v + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have q : (1 : ℚ) / 2 ^ (hmax v + (n + 1)) = 1 / 2 ^ (hmax v + n) / 2 := by
      rw [show hmax v + (n + 1) = hmax v + n + 1 by omega, pow_succ]; field_simp
    rw [ss] at h2
    rw [q]
    linarith
  · have h1 := Leaf_headwalk.star_le_S data hk fr he (by simp) nb le_rfl
    have p : (1 : ℚ) / 2 ^ (hmax v + (n + 1)) ≤ 1 / 2 ^ (hmax v + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    show _ ≤ v + 2 * gapOf v - 1 / 2 ^ (hmax v + (n + 1))
    have : S v = v + gapOf v := rfl
    linarith

/-- The last index at or below v on a run (the first retained position walking down from the top). -/
theorem last_le {Y : ℕ → ℚ} {v : ℚ} (m : ℕ) (h : ∃ i ≤ m, Y i ≤ v) :
    ∃ i ≤ m, Y i ≤ v ∧ ∀ t, i < t → t ≤ m → v < Y t := by
  induction m with
  | zero =>
    obtain ⟨i, hi, hv⟩ := h
    obtain rfl : i = 0 := by omega
    exact ⟨0, le_rfl, hv, fun t h1 h2 => by omega⟩
  | succ m ih =>
    by_cases hm : Y (m + 1) ≤ v
    · exact ⟨m + 1, le_rfl, hm, fun t h1 h2 => by omega⟩
    · obtain ⟨i, hi, hv⟩ := h
      have hi' : i ≤ m := by
        by_contra hc
        have : i = m + 1 := by omega
        subst this
        exact hm hv
      obtain ⟨j, hj, hjv, ab⟩ := ih ⟨i, hi', hv⟩
      refine ⟨j, by omega, hjv, fun t h1 h2 => ?_⟩
      by_cases ht : t ≤ m
      · exact ab t h1 ht
      · have : t = m + 1 := by omega
        subst this
        exact not_le.mp hm

/-- Above-v's gain `K + c1 ≥ M + h₀` on the two orders. -/
def GainV {fr : Frame P v X V H k} {n : ℕ} (o : OrdersV fr n) : Prop :=
  M v n + (fr.cA.j + fr.cB.j - (o.st.iA + o.st.iB)) ≤ o.st.c1 + max (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)

/-- **The `LeafAboveV` rows left once an order enters on its second run, or at `e = 1`** (`LeafAboveV2`'s named
inputs): at `e ≤ 0` the loss (`LossV`: one unit on one side, its mate eligible)
and the gain; at `e = 1` the margins and time. -/
def RestV (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) (o : OrdersV fr n) : Prop :=
  (e ≤ 0 → LossV fr (fr.cB.j - o.i1) (fr.cA.j - o.st.iA) ∧ GainV o) ∧
  (e = 1 → MarginV fr e (o.P1 + o.i1) (o.st.ps 0 + o.st.iA) ∧
    TimeV fr n D e (max (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)) o.st.c1
      (fr.cA.j + fr.cB.j - (o.st.iA + o.st.iB)))

/-- **The inputs above v** for one frame and its top `R0 = (α, β)` with `v < Y(α, β)`. -/
structure AboveIn {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ) (R0 : VFrame) : Prop where
  -- TopList: the tops above v are among S v, S²v (≤ S^{n+1} v) and Z_run v
  -- (narrowed: at M−1 with carry one, or carry zero and n ≥ 1, it is compiled in `top_list`)
  list : D + 2 = M v n ∨ (e = 0 ∧ n = 0) → R0.Y ≤ Splits.sj v (n + 1) ∨ R0.Y = v + 2 * gapOf v
  -- FixedLagAbove: a smaller step out of a position above v keeps the lag
  fixed : ∀ G : ℕ → VFrame, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
    (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
    ∀ i < fr.cB.j, v < (G (i + 1)).Y → (G (i + 1)).s = (G i).s
  fixed1 : ∀ Hm : ℕ → VFrame, (∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core) →
    (∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i) →
    ∀ i < fr.cB.j, v < (Hm (i + 1)).Y → (Hm (i + 1)).s = (Hm i).s
  -- EntryLag: proved when v < N (entry_lag_of_vN)
  elag : fr.N ≤ v → ∀ G : ℕ → VFrame, (∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage) →
    (∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i) →
    ∀ i ≤ fr.cB.j, (G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n
  -- a crossing `a < β` with the top above v (no leaf covers it)
  cross : fr.cA.core < R0.b.val → Nonempty (Col33V fr n D e) ∨
    ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ)
  -- RunEndEligible + gain, MarginV/TimeV at e = 1, at the first retained positions
  rest : ∀ (e2 : Entry2 fr n) (el : (e2.G e2.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n)
    (e1 : Entry1 fr n),
    (∀ t, e2.iB < t → t ≤ fr.cB.j → v < (e2.G t).Y) →
    (e2.iA < fr.cA.j → v < (e2.G 0).Y ∧ ∀ t, e2.iA < t → t ≤ fr.cA.j → v < yA fr t) →
    (∀ t, e1.i1 < t → t ≤ fr.cB.j → v < (e1.Hm t).Y) →
    (e1.i1 < fr.cB.j → ∀ t ≤ fr.cA.j, v < (Splits.sj fr.cA.core t + R0.N) / 2) →
    (e2.iA = fr.cA.j → e1.i1 = fr.cB.j → e = 1) →
    RestV fr n D e (ordersV_of_entries data hk fr e2 el e1)

theorem above_rows {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hv : v < R0.Y) (ai : AboveIn data hk fr e R0) :
    Nonempty (Col33V fr n D e) ∨
      ∃ st : PlanSteps fr n, Rows fr n D e st.prec ((st.c1 + st.iB + st.iA : ℕ) : ℤ) := by
  classical
  by_cases cr : fr.cA.core < R0.b.val
  · exact ai.cross cr
  have hc : R0.b.val ≤ fr.cA.core := not_lt.mp cr
  have h01 := Leaf_unit1geo.carry01 data hk he
  have fv := data.fv
  have v0 : 0 < v := by linarith [data.band]
  have list : R0.Y ≤ Splits.sj v (n + 1) ∨ R0.Y = v + 2 * gapOf v := by
    by_cases hard : D + 2 = M v n ∨ (e = 0 ∧ n = 0)
    · exact ai.list hard
    · exact Or.inl (top_list data hk fr he R0 R0a R0b hard)
  obtain ⟨topG, topZ⟩ := topWindow_of_list fv v0 R0.fusY hv list
  -- order 2's frames (α, S^i b); the top is (α, β)
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  have topG' : EnxLimit.Grid (G fr.cB.j).Y (M v n) := by rw [GR]; exact topG
  have topZ' : (G fr.cB.j).Y ≤ v + 2 * gapOf v := by rw [GR]; exact topZ
  -- order 1's frames: (S^i a, β) and (a, S^i b)
  obtain ⟨L, hL⟩ := beta_frames data fr R0 R0a hc
  have hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i := fun i hi => (hL i hi).1
  have hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b := fun i hi => (hL i hi).2.1
  have hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N := fun i hi => (hL i hi).2.2
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← R0b]; exact hc
  obtain ⟨Hm, Hm0, hm⟩ := mate_frames data hk fr le_rfl crossB
  have hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core := fun i hi => (hm i hi).1
  have hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i := fun i hi => (hm i hi).2
  have L0e : L 0 = Hm fr.cB.j :=
    vframe_eq (by rw [hLa 0 (Nat.zero_le _), hHa _ le_rfl, Leaf_runarith.sj_zero])
      (by rw [hLb 0 (Nat.zero_le _), hHb _ le_rfl, R0b])
  have L0 : (L 0).Y = (Hm fr.cB.j).Y := by rw [L0e]
  have LY : ∀ t ≤ fr.cA.j, (L t).Y = (Splits.sj fr.cA.core t + R0.N) / 2 := fun t ht => by
    show ((L t).a + (L t).N) / 2 = _
    rw [hLa t ht, hLN t ht]
  have LtopY : (L fr.cA.j).Y = R0.Y := by
    rw [LY _ le_rfl]
    show _ = (R0.a + R0.N) / 2
    rw [R0a]
  have og := order1_grid data fr hLa hLN hHa hHb L0 (ai.fixed1 Hm hHa hHb)
    (by rw [LtopY]; exact topG) (by rw [LtopY]; exact topZ)
  have HmY0 : (Hm 0).Y = fr.Y := by rw [Hm0]; rfl
  -- order 1's entry
  have E1 : ∃ e1 : Entry1 fr n, (∀ t, e1.i1 < t → t ≤ fr.cB.j → v < (e1.Hm t).Y) ∧
      (e1.i1 < fr.cB.j → ∀ t ≤ fr.cA.j, v < (Splits.sj fr.cA.core t + R0.N) / 2) := by
    by_cases h0 : (L 0).Y ≤ v
    · obtain ⟨i0, hi0, hv0, ab⟩ := first_le (Y := fun i => (L i).Y) fr.cA.j h0
      exact ⟨entry1_first data.fv fr hLa hLb hLN hi0 hv0 (og.1 i0 hi0 ab) hHa hHb L0,
        fun t h1 h2 => absurd h2 (by show ¬ t ≤ fr.cB.j; exact not_le.mpr h1),
        fun h => absurd h (lt_irrefl fr.cB.j)⟩
    · have h0' : v < (L 0).Y := not_le.mp h0
      have allL : ∀ t ≤ fr.cA.j, v < (L t).Y := fun t ht => by
        have := sj_le_sj fr.cA.core (Nat.zero_le t)
        rw [LY t ht]
        rw [LY 0 (Nat.zero_le _)] at h0'
        linarith
      obtain ⟨i1, hi1, hv1, ab⟩ := last_le (v := v) (Y := fun i => (Hm i).Y) fr.cB.j
        ⟨0, Nat.zero_le _, by show (Hm 0).Y ≤ v; rw [HmY0]; exact frame_le_v data hk fr he⟩
      exact ⟨entry1_second data.fv fr hi1 (fun i hi => hHa i (hi.trans hi1))
          (fun i hi => hHb i (hi.trans hi1)) hv1 (og.2 i1 hi1 allL ab),
        fun t h1 h2 => ab t h1 h2, fun _ t ht => by rw [← LY t ht]; exact allL t ht⟩
  -- order 2's entry
  have E2 : ∃ e2 : Entry2 fr n, (∀ t, e2.iB < t → t ≤ fr.cB.j → v < (e2.G t).Y) ∧
      (e2.iA < fr.cA.j → v < (e2.G 0).Y ∧ ∀ t, e2.iA < t → t ≤ fr.cA.j → v < yA fr t) := by
    by_cases h0 : ∃ i ≤ fr.cB.j, (G i).Y ≤ v
    · obtain ⟨iB, hiB, hvB, ab⟩ := last_le (v := v) (Y := fun i => (G i).Y) fr.cB.j h0
      exact ⟨entry2_small data fr hGa hGb (ai.fixed G hGa hGb) topG' topZ' iB hiB hvB ab,
        fun t h1 h2 => ab t h1 h2, fun h => absurd h (lt_irrefl fr.cA.j)⟩
    · have aboveB : ∀ t ≤ fr.cB.j, v < (G t).Y := fun t ht => by
        by_contra hc'
        exact h0 ⟨t, ht, not_lt.mp hc'⟩
      have yA0 : yA fr 0 = fr.Y := by
        show (Splits.sj fr.cA.core 0 + fr.N) / 2 = (fr.cA.core + fr.N) / 2
        rw [Leaf_runarith.sj_zero]
      obtain ⟨iA, hiA, hvA, abA⟩ := last_le (v := v) (Y := yA fr) fr.cA.j
        ⟨0, Nat.zero_le _, by rw [yA0]; exact frame_le_v data hk fr he⟩
      exact ⟨entry2_large data hk fr hGa hGb (ai.fixed G hGa hGb) topG' topZ' aboveB hiA abA hvA,
        fun t _ ht => aboveB t ht, fun _ => ⟨aboveB 0 (Nat.zero_le _), abA⟩⟩
  obtain ⟨e2, f2a, f2b⟩ := E2
  obtain ⟨e1, f1a, f1b⟩ := E1
  have el : (e2.G e2.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n := by
    by_cases vN : v < fr.N
    · exact entry_lag_of_vN data hk fr e2.hGa e2.hGb vN e2.iB e2.hiB
    · exact ai.elag (not_lt.mp vN) e2.G e2.hGa e2.hGb e2.iB e2.hiB
  left
  by_cases first : e ≤ 0 ∧ e2.iA = fr.cA.j ∧ e1.i1 = fr.cB.j
  · exact ⟨col33V_first data hk fr (ordersV_of_entries data hk fr e2 el e1) first.1 first.2.1
      first.2.2⟩
  · have hr := ai.rest e2 el e1 f2a f2b f1a f1b (fun hA h1 => by
      rcases h01 with h | h
      · exact absurd ⟨h, hA, h1⟩ first
      · exact h)
    rcases h01 with h | h
    · obtain ⟨loss, gain⟩ := hr.1 h
      exact ⟨col33V_of_loss data hk fr _ h loss gain⟩
    · obtain ⟨mg, tm⟩ := hr.2 h
      exact ⟨⟨_, mg, tm⟩⟩

end Above

/-! ## 4. The binder: the head walk's inputs, frame by frame -/

/-- **`HeadIn`**: for each frame off v and its top `R0 = (α, β)`,
the inputs at or below v (`BelowIn`) and above v (`AboveIn`). -/
def HeadIn : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k = k0 v n D) (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
    ∀ R0 : VFrame, R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j →
      (R0.Y ≤ v → BelowIn data hk fr e R0) ∧ (v < R0.Y → AboveIn data hk fr e R0)

theorem rowCasesH_of_in (h : HeadIn) : RowCasesH := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨R0, R0a, R0b⟩ := Leaf_entry.top_frame data hk fr
  obtain ⟨lo, hi⟩ := h data hk fr e he hY R0 R0a R0b
  rcases le_or_gt R0.Y v with hv | hv
  · exact Or.inl (below_rows data hk fr e R0 R0a R0b hv (lo hv))
  · exact Or.inr (above_rows data hk fr he R0 R0a R0b hv (hi hv))

/-! ## 5. Column walk, ending at `Leaf_exithead.WalkH`: its composition with the head
walk from `HeadIn`. -/
theorem walk_leaves15 (hin : HeadIn) : Leaf_exithead.WalkH := by
  have split : Leaf_limitsplit.LimitCellSplit := Leaf_changedwitness.limitCellSplit
  have land : Leaf_jointmove.JointLanding := Leaf_jointtrace.jointLanding
    (Leaf_limittrace.smallerFirst_split Leaf_changedwitness.fixedTrace
      (Leaf_resetsplit.resetSplit Leaf_largerwitness.resetGain))
    Leaf_jointsmall.pairAmp Leaf_jointsmall.witness Leaf_jointsmall.noRun
    Leaf_jointsmall.shortRun Leaf_rectremoval.threeShifts
  have one : Leaf_jointmove.OneMoveAt := Leaves5.oneMoveAt (Leaves7.oneLimitAt_of_split split)
  have col : Leaf_exithead.ColumnWalkH := Leaf_exithead.columnWalkH_leaves
    (Leaf_initialwalk.initialWalk
      (headWalk_of_jalign Leaf_headlaggeo.headRow (jAlignRows_of_H (rowCasesH_of_in hin))))
    Leaf_limitmove.succStage (Leaf_limitmove.limitMove (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.oneMove_of_at one) (Leaf_jointmove.jointMove land)
    (Leaf_limitmove.headLimit (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.headDouble one (Leaf_jointmove.jointMoveAt land))
  intro P v X V r n D l H data
  exact Leaf_exithead.walk_provedH col data

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves15

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.geoC_of_geo
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.unit1_of_geoC
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.geoC_of_in
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.jAlignRows_of_H
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.gain2_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.cross_walk_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.order1_cross_P1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.cross_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.order1_cross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.larger_leg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.order1_larger
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.order1_larger_P1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.below_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.last_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.frame_le_v
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.top_list
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.col33T2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.jointK_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.above_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.rowCasesH_of_in
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves15.walk_leaves15
