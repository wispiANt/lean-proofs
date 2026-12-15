module

public import Fusible.Band

@[expose] public section

/-! # Aligned WDL 

`WDL.wdl` keeps the `Def` lead through the Theorem-6 transcripts but only non-strictly: along the
paired walk of `wdl_block` the lead never drops. So a lead that becomes strict at any reached pair is
strict at the leaves. `aligned_wdl` is this for the first step of the paired walk:

* the full words already have a strict lead; or
* distinct blocks (Y's block lower): the dominated word X exits alone (`cross_block_step`) to `v`,
  and `Def v < Def Y` (a strict `def_solo` drop); or
* the same block: both exit (`same_block_outputs`) to `U`, `V`, and `Def V < Def U`
  (with a shared carried prefix this is the aligned tail lead).

`StarStepBand` is the band premise in this one-step form: weaker than `StarDomBand` (which is false)
and enough for `StarLeafBand` (`starLeaf_of_step`). -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords
noncomputable section
namespace WDL

/-- The `Def` lead is strict at the start, or right after the first step of `wdl_block`'s walk. -/
def StepStrict (N : ℕ) (Y X : Word) : Prop :=
  Def X < Def Y ∨
  (∃ (c : Cut N Y) (d : Cut N X) (t : ℕ) (r v : Word), Z c.W < Z d.W ∧ d.tail = t :: r ∧
      BlockOutput d r (t - hmax d.W) N v ∧ Def v < Def Y) ∨
  (∃ (c : Cut N Y) (d : Cut N X) (a t M : ℕ) (r s U V : Word), Z c.W = Z d.W ∧ c.tail = a :: r ∧
      d.tail = t :: s ∧ BlockOutput c r (a - hmax c.W) M U ∧ BlockOutput d s (t - hmax d.W) M V ∧
      Def V < Def U)

/-- **Aligned WDL**: a strict lead reached in the first step of the paired walk is strict at the
    leaves (distinct blocks and the same block). -/
theorem aligned_wdl {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y) (dm : Dom Y X)
    (hRY : Reach N Y Y') (hRX : Reach N X X') (st : StepStrict N Y X) :
    Def X' < Def Y' := by
  have hF := dom_iff_flat.mp dm
  have hYn := reach_nonfus hRY hN
  have hXn := reach_nonfus hRX hN
  have BW : ∀ (c : Cut N Y) (d : Cut N X), BlockWeak c d := fun c d =>
    ((repaired_theorem6.2.2 P N hN hP hIH).2.1 Y X hY hX hYn hXn c d hF).1
  rcases st with g | ⟨c, d, t, r, v, hz, hb, ho, g⟩ |
      ⟨c, d, a, t, M, r, s, U, V, hz, ha, hb, hoU, hoV, g⟩
  · have := (wdl hIH hN hP hX hY dm hRY hRX).2
    linarith
  · -- distinct blocks: X exits alone; WDL from (Y, v)
    obtain ⟨_, hl, M, v', ho', hRv⟩ := reach_step hRX hX hN d hb
    obtain ⟨e1, e2⟩ := ho.unique ho'
    subst e2
    rw [← e1] at hRv
    obtain ⟨M'', u, _, _, hu, _, hou, _⟩ := exact_exit hN hX.1 d hb hl
    obtain ⟨-, e3⟩ := ho.unique hou
    rw [← e3] at hu
    obtain ⟨e⟩ := geometric_cut hN hu.1 hu.2 (reach_nonfus hRv hN)
    have hce := cross_block_step hY.1 hu c d (BW c d) hz hb hl ho e
    obtain ⟨-, lead⟩ := wdl_block hIH _ N Y v rfl hN hP hY hu c e hce.1 Y' X' hRY hRv
    linarith
  · -- same block: both exit; WDL from (U, V)
    obtain ⟨_, hlY, M2, U2, hoU2, hRU⟩ := reach_step hRY hY hN c ha
    obtain ⟨_, hlX, M3, V2, hoV2, hRV⟩ := reach_step hRX hX hN d hb
    obtain ⟨f1, f2⟩ := hoU.unique hoU2
    obtain ⟨g1, g2⟩ := hoV.unique hoV2
    subst f2 g2
    rw [← f1] at hRU
    rw [← g1] at hRV
    obtain ⟨M4, U3, hM4, hM4N, hU, _, hoU3, _⟩ := exact_exit hN hY.1 c ha hlY
    obtain ⟨M5, V3, _, _, hV, _, hoV3, _⟩ := exact_exit hN hX.1 d hb hlX
    obtain ⟨h4, h4'⟩ := hoU.unique hoU3
    obtain ⟨-, h5'⟩ := hoV.unique hoV3
    rw [← h4'] at hU
    rw [← h5'] at hV
    rw [← h4] at hM4 hM4N
    obtain ⟨-, hFUV, -, -⟩ := same_block_outputs hY.1 hX.1 hz (BW c d) ha hb hlX hoU hoV
    rcases (show M = 1 ∨ 2 ≤ M by omega) with h1 | h2
    · subst h1
      have eY := reach_one hRU
      have eX := reach_one hRV
      subst eY eX
      exact g
    · obtain ⟨cU⟩ := geometric_cut h2 hU.1 hU.2 (reach_nonfus hRU h2)
      obtain ⟨cV⟩ := geometric_cut h2 hV.1 hV.2 (reach_nonfus hRV h2)
      have hP' : (M : ℚ) < P := by
        have : (M : ℚ) ≤ N := by exact_mod_cast hM4N
        linarith
      have hB := ((repaired_theorem6.2.2 P M h2 hP' hIH).2.1 U V hU hV
        (reach_nonfus hRU h2) (reach_nonfus hRV h2) cU cV hFUV).1
      obtain ⟨-, lead⟩ := wdl_block hIH _ M U V rfl h2 hP' hU hV cU cV hB Y' X' hRU hRV
      linarith

/-- Aligned WDL as a nonfusibility certificate (the `wdl_nonfusible` shape, one-step lead). -/
theorem aligned_nonfusible {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y) (d : Dom Y X)
    (hRY : Reach N Y Y') (hRX : Reach N X X') (hYP : Point N Y < P)
    (st : StepStrict N Y X) (nl : 1 < Def X') : ¬ IsFusible (Point N Y) := by
  intro hf
  have hg := aligned_wdl hIH hN hP hX hY d hRY hRX st
  obtain ⟨hl, k, hk⟩ := hRY.trace hY
  have hf1 := (hk.forward hIH hYP hf).1
  have hb := (level_one_all Y' hl).1.mp hf1
  have : (Y'.length : ℤ) ≤ startBit Y' + 2 := by exact_mod_cast hb
  have hD : Def Y' ≤ 2 := by show (Y'.length : ℤ) - startBit Y' ≤ 2; omega
  linarith

end WDL

#print axioms WDL.aligned_wdl
#print axioms WDL.aligned_nonfusible

end
end FusibleNumber.Theorem6

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value Dom Def startBit level_one_all)
noncomputable section
namespace Band

/-- The band strict-star premise in one-step form: Dom on the full words, and a strict lead at the
    start or after the first step of the paired walk. -/
def StarStepBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (X Y : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid X → Valid Y → Point 3 X = partner v (S v) (S P) n → Point 3 Y = 2 * S P - 1 - a →
  Dom Y X ∧ FusibleNumber.Theorem6.WDL.StepStrict 3 Y X

/-- `StarStepBand` is weaker than `StarDomBand`. -/
theorem starStep_of_dom (dom : StarDomBand) : StarStepBand := by
  intro P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  obtain ⟨d, g⟩ := dom P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  exact ⟨d, Or.inl g⟩

/-- **StarLeafBand from the one-step premise**, by `aligned_wdl` at N = 3. -/
theorem starLeaf_of_step (step : StarStepBand) : StarLeafBand := by
  intro P v a n X Y X' Y' hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY hRX hRY
  obtain ⟨d, g⟩ := step P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  have svp : v + 1 ≤ S P := by
    have lo : edge v (S v) n ≤ S P := iv.2.2.2.2.1
    rw [edges] at lo
    have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at divle
    dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit iv.1) hP.1 svp
  have P3 : ((3 : ℕ) : ℚ) < P := by push_cast; linarith
  exact FusibleNumber.Theorem6.WDL.aligned_wdl ih (N := 3) (by norm_num) P3 hX hY d hRY hRX g

/-- **7.1 below 13/4 from the one-step premise and the two census-clean premises.** -/
theorem conj_below_13_4_of_step (step : StarStepBand) (low : LowRowsBand) (base : BaseBand)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_13_4 (starLeaf_of_step step) low base iv hq hlt

end Band

#print axioms Band.starStep_of_dom
#print axioms Band.starLeaf_of_step
#print axioms Band.conj_below_13_4_of_step
end
end FusibleNumber.TheoremC.HeightBridge
