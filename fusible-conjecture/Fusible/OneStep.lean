module

public import Fusible.Merged

@[expose] public section

/-! # Domination along the walk 

`StarStepBand` (AlignedWDL.lean) asks for `Dom Y X` on the full words. That is FALSE on the band
(checked here: at v = 65/32, n = 0, P = 97/32, a = 33537/16384 the words are
X = [1..5] ++ [13..m], Y = [1..6] ++ [15..m], so Y is shorter. One exit does not repair it in general either
(a = 9066811228159/2^42 at the same row needs two). WDL needs `Dom` only at SOME pair the paired walk reaches.

* `def_solo_strict`: a same-level block exit lowers `Def` strictly (the carry never lengthens the prefix and the
  exit drops `t - p >= 1` bits), so along X's solo exits the lead grows by at least one per exit.
* `Walked N Y X M Y1 X1`: (Y1, X1) at level M is reached from (Y, X) by Theorem-6 block exits, X alone or both.
  `walked_reach`: the transcripts of Y and X pass through Y1 and X1.
* `WalkDom N Y X`: some reached pair is dominated with a strict lead. `leaf_of_walkDom`: the leaf lead follows
  (`wdl` from that pair, or the leaves themselves at level one). No `Dom` on the full words.
* `Band.StarWalkBand` = WalkDom 3 Y X under StarStepBand's hypotheses; StarWalkBand => StarLeafBand, and 7.1
  below 13/4 from StarWalkBand + LowRowsResidual + BaseBand (`conj_below_13_4_walk`). -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords
noncomputable section
namespace WDL

/-- A same-level block exit lowers `Def` strictly (`def_solo` with the exit length `t - p ≥ 1`). -/
theorem def_solo_strict {N : ℕ} {w u : Word} (hw : Valid w) (d : Cut N w) {t : ℕ} {r : Word}
    (ht : d.tail = t :: r) (hl : t - hmax d.W < r.length)
    (ho : BlockOutput d r (t - hmax d.W) N u) (hN : 2 ≤ N) : Def u < Def w := by
  have htp : hmax d.W < t := d.tailFine t (by simp [ht])
  rcases ho with ⟨_, hM, _⟩ | ⟨hW, _, e, he, hv, _, rfl⟩
  · omega
  have hOo : Ordered (d.pre ++ d.tail) := d.split ▸ hw.1.1
  obtain ⟨e', he', hv', _, hle⟩ := carried_prefix d (List.pairwise_append.mp hOo).1 hW
  have hZ : Z d.W = d.W + bit (hmax d.W) := by unfold Z; rw [Cell.two_gapOf]
  have hee : e = e' := value_injective he.1 he'.1 (by rw [hv, hv', d.prefixValue, hZ]; ring)
  subst hee
  have hlen := congrArg List.length (d.split.trans (congrArg (d.pre ++ ·) ht))
  simp only [List.length_append, List.length_cons] at hlen
  have hsl : (survivor (t - hmax d.W) r).length = r.length - (t - hmax d.W) := by simp [survivor]
  obtain ⟨a, pr, hpa⟩ : ∃ a pr, d.pre = a :: pr := by
    cases h : d.pre with
    | nil => exact (pre_ne d h).elim
    | cons a pr => exact ⟨a, pr, rfl⟩
  have hsw : startBit w = a := (congrArg startBit d.split).trans (by rw [hpa]; rfl)
  have hvpos : 0 < value e := by rw [hv]; linarith [value_nonneg d.pre, bit_pos (hmax d.W)]
  obtain ⟨b, es, heb⟩ : ∃ b es, e = b :: es := by
    cases h : e with
    | nil => rw [h] at hvpos; simp at hvpos
    | cons b es => exact ⟨b, es, rfl⟩
  have hsu : startBit (e ++ survivor (t - hmax d.W) r) = b := by rw [heb]; rfl
  have hab : a ≤ b + 1 := by
    by_contra! hc
    have hpo : Ordered (a :: pr) := hpa ▸ (List.pairwise_append.mp hOo).1
    have h1 := (head_bounds hpo).2
    have heo : Ordered (b :: es) := heb ▸ he.1
    have hbe : bit b ≤ value e := by rw [heb]; exact (head_bounds heo).1
    have hap : a ≤ hmax d.W := d.prefixGrid a (by rw [hpa]; simp)
    have h2 : bit (hmax d.W) ≤ bit a := bit_le hap
    have h3 : bit a ≤ bit (b + 2) := bit_le (by omega)
    have h4 : bit (b + 2) = bit b / 4 := by rw [bit_succ, bit_succ]; ring
    rw [hv, hpa] at hbe
    linarith [bit_pos b]
  show ((e ++ survivor (t - hmax d.W) r).length : ℤ) - startBit (e ++ survivor (t - hmax d.W) r)
    < (w.length : ℤ) - startBit w
  rw [hsu, hsw, List.length_append, hsl]
  omega

/-- Pairs reached by the paired walk: X exits alone (same level), or both exit to one level. -/
inductive Walked : ℕ → Word → Word → ℕ → Word → Word → Prop where
  | refl {N : ℕ} {Y X : Word} : Walked N Y X N Y X
  | solo {N M : ℕ} {Y X V Y1 X1 : Word} {t : ℕ} {s : Word} (d : Cut N X) : 2 ≤ N →
      d.tail = t :: s → BlockOutput d s (t - hmax d.W) N V → Walked N Y V M Y1 X1 → Walked N Y X M Y1 X1
  | common {N K M : ℕ} {Y X U V Y1 X1 : Word} {a t : ℕ} {r s : Word} (c : Cut N Y) (d : Cut N X) :
      2 ≤ N → c.tail = a :: r → d.tail = t :: s → BlockOutput c r (a - hmax c.W) K U →
      BlockOutput d s (t - hmax d.W) K V → Walked K U V M Y1 X1 → Walked N Y X M Y1 X1

/-- One block exit along a transcript. -/
theorem reach_exit {N M : ℕ} {w u l : Word} (h : Reach N w l) (hw : Valid w) (hN : 2 ≤ N) (c : Cut N w)
    {t : ℕ} {r : Word} (ht : c.tail = t :: r) (ho : BlockOutput c r (t - hmax c.W) M u) :
    Reach M u l ∧ Valid u ∧ M ≤ N := by
  obtain ⟨_, hl, M', u', ho', hR⟩ := reach_step h hw hN c ht
  obtain ⟨e1, e2⟩ := ho.unique ho'
  obtain ⟨M'', u'', _, hMN, hu, _, ho'', _⟩ := exact_exit hN hw.1 c ht hl
  obtain ⟨e3, e4⟩ := ho.unique ho''
  subst e1 e2 e3 e4
  exact ⟨hR, hu, hMN⟩

/-- The transcripts pass through every walked pair. -/
theorem walked_reach {N M : ℕ} {Y X Y1 X1 : Word} (h : Walked N Y X M Y1 X1) :
    ∀ {Y' X' : Word}, Valid Y → Valid X → Reach N Y Y' → Reach N X X' →
      Reach M Y1 Y' ∧ Reach M X1 X' ∧ Valid Y1 ∧ Valid X1 ∧ M ≤ N := by
  induction h with
  | refl => exact fun hY hX hRY hRX => ⟨hRY, hRX, hY, hX, le_rfl⟩
  | solo d hN ht ho _ ih =>
    intro Y' X' hY hX hRY hRX
    obtain ⟨hRV, hV, _⟩ := reach_exit hRX hX hN d ht ho
    exact ih hY hV hRY hRV
  | common c d hN ha ht hoU hoV _ ih =>
    intro Y' X' hY hX hRY hRX
    obtain ⟨hRU, hU, hK⟩ := reach_exit hRY hY hN c ha hoU
    obtain ⟨hRV, hV, _⟩ := reach_exit hRX hX hN d ht hoV
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih hU hV hRU hRV
    exact ⟨a1, a2, a3, a4, a5.trans hK⟩

/-- Some pair reached by the paired walk is dominated with a strict lead. -/
def WalkDom (N : ℕ) (Y X : Word) : Prop :=
  ∃ M Y1 X1, Walked N Y X M Y1 X1 ∧ Dom Y1 X1 ∧ Def X1 < Def Y1

/-- **The leaf lead from WalkDom**: `wdl` from the dominated pair (or the leaves, at level one). -/
theorem leaf_of_walkDom {P : ℚ} (hIH : IH P) {N : ℕ} (hP : (N : ℚ) < P)
    {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y)
    (hRY : Reach N Y Y') (hRX : Reach N X X') (w : WalkDom N Y X) : Def X' < Def Y' := by
  obtain ⟨M, Y1, X1, hw, dm, g⟩ := w
  obtain ⟨hRY1, hRX1, hY1, hX1, hMN⟩ := walked_reach hw hY hX hRY hRX
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rcases (show M = 0 ∨ M = 1 by omega) with h0 | h1
    · subst h0
      cases hRY1 with
      | exit _ h2 => omega
    · subst h1
      have eY := reach_one hRY1
      have eX := reach_one hRX1
      subst eY eX
      exact g
  · have hP' : (M : ℚ) < P := by
      have : (M : ℚ) ≤ N := by exact_mod_cast hMN
      linarith
    have := (wdl hIH hM hP' hX1 hY1 dm hRY1 hRX1).2
    linarith

end WDL

#print axioms WDL.def_solo_strict
#print axioms WDL.reach_exit
#print axioms WDL.walked_reach
#print axioms WDL.leaf_of_walkDom

end
end FusibleNumber.Theorem6

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value Dom Def startBit level_one_all)
noncomputable section
namespace Band

/-- The corrected band strict-star premise: StarStepBand's hypotheses => WalkDom 3 Y X
    (domination with a strict lead at some pair the paired walk reaches, not on the full words). -/
def StarWalkBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (X Y : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid X → Valid Y → Point 3 X = partner v (S v) (S P) n → Point 3 Y = 2 * S P - 1 - a →
  FusibleNumber.Theorem6.WDL.WalkDom 3 Y X

/-- `StarWalkBand` is weaker than the (false) `StarDomBand`. -/
theorem walkBand_of_dom (dom : StarDomBand) : StarWalkBand := by
  intro P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  obtain ⟨d, g⟩ := dom P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  exact ⟨3, Y, X, FusibleNumber.Theorem6.WDL.Walked.refl, d, g⟩

/-- **StarLeafBand from StarWalkBand** (`leaf_of_walkDom` at N = 3). -/
theorem starLeaf_of_walk (h : StarWalkBand) : StarLeafBand := by
  intro P v a n X Y X' Y' hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY hRX hRY
  have g := h P v a n X Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hX hY eX eY
  have svp : v + 1 ≤ S P := by
    have lo : edge v (S v) n ≤ S P := iv.2.2.2.2.1
    rw [edges] at lo
    have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at divle
    dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit iv.1) hP.1 svp
  have P3 : ((3 : ℕ) : ℚ) < P := by push_cast; linarith
  exact FusibleNumber.Theorem6.WDL.leaf_of_walkDom ih (N := 3) P3 hX hY hRY hRX g

end Band

/-- **7.1 below 13/4 from StarWalkBand + LowRowsResidual + BaseBand** (merged project). -/
theorem conj_below_13_4_walk (h : Band.StarWalkBand) (res : MD.LowRowsResidual)
    (base : Band.BaseBand) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  MD.conj_below_13_4_md (Band.starLeaf_of_walk h) res base iv hq hlt

end

#print axioms Band.walkBand_of_dom
#print axioms Band.starLeaf_of_walk
#print axioms conj_below_13_4_walk
end FusibleNumber.TheoremC.HeightBridge
