module

public import Fusible.OneStep

@[expose] public section

/-! # LDC: level-drop comparison 

`Drop N w σ`: the Theorem-6 transcript of the level-`N` word `w` (the steps of `Reach`) leaves
level `N` for the first time with the level-`(N-1)` word `σ`. Every transcript passes through its
drop (`reach_drop`).

LDC: on a strict-star row, run `U = word(4 - u)` and
`Y = word(4 - b)` through their own level-3 phases to the drop (`σu`, `σb`); then `Dom σb σu` and
`Def σb - Def σu ≥ 1`. `LDCBand` is that statement; `strictStarBand_of_ldc` derives
`StrictStarBand` from it (u successor ⇒ non-limit leaf; `wdl_two`; b fusible ⇒ `Def ≤ 2`).

`LDCWalkBand` is the certificate form of (alignment and crossing
certificates): some pair reached by the paired walk *before the drop* is dominated with a strict
lead. `phase_wdl` (WDL truncated at the drop) gives `ldc_of_walk : LDCWalkBand → LDCBand`.

`cut_len_three`: the first odometer brick : on `(3, 13/4)` the level-3 cut
of `w = 1 :: 2 :: t :: r` is the first `L + 4` bits, `L = r[t-2]` (one-based `w_d`, `d = w_3 + 2`),
when the lower reader exits once and its level-one leaf fails. -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords
noncomputable section
namespace WDL

/-- The level-`N` transcript of `w` drops to level `N - 1` with the word `σ`. -/
inductive Drop : ℕ → Word → Word → Prop where
  | last {N : ℕ} {w σ r : Word} {t : ℕ} (c : Cut N w) : 2 ≤ N → ¬ IsFusible (Point N w - 1) →
      c.tail = t :: r → t - hmax c.W < r.length →
      BlockOutput c r (t - hmax c.W) (N - 1) σ → Drop N w σ
  | stay {N : ℕ} {w u r σ : Word} {t : ℕ} (c : Cut N w) : 2 ≤ N → ¬ IsFusible (Point N w - 1) →
      c.tail = t :: r → t - hmax c.W < r.length →
      BlockOutput c r (t - hmax c.W) N u → Drop N u σ → Drop N w σ

theorem output_level {N w} {c : Cut N w} {r s M u} (h : BlockOutput c r s M u) :
    M = N - 1 ∨ M = N := by
  rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem output_valid {N w} (hN : 2 ≤ N) (hw : Valid w) (c : Cut N w) {t : ℕ} {r : Word} {M u}
    (ht : c.tail = t :: r) (hl : t - hmax c.W < r.length) (ho : BlockOutput c r (t - hmax c.W) M u) :
    Valid u ∧ u.length < w.length := by
  obtain ⟨M', u', _, _, hu, hlen, ho', _⟩ := exact_exit hN hw.1 c ht hl
  obtain ⟨_, e⟩ := ho.unique ho'
  rw [e]
  exact ⟨hu, hlen⟩

/-- Every transcript from level `N ≥ 2` passes through its level drop. -/
theorem reach_drop {N w l} (h : Reach N w l) (hw : Valid w) (hN : 2 ≤ N) :
    ∃ σ, Drop N w σ ∧ Reach (N - 1) σ l ∧ Valid σ := by
  induction h with
  | leaf => omega
  | @exit N M w u r l t c hN' hn ht hl ho hR ih =>
    have hu := (output_valid hN' hw c ht hl ho).1
    rcases output_level ho with e | e
    · rw [e] at ho hR
      exact ⟨u, .last c hN' hn ht hl ho, hR, hu⟩
    · rw [e] at ho hR ih
      obtain ⟨σ, hd, hRσ, hσ⟩ := ih hu hN'
      exact ⟨σ, .stay c hN' hn ht hl ho hd, hRσ, hσ⟩

theorem drop_nonfus {N w σ} (h : Drop N w σ) : ¬ IsFusible (Point N w - 1) := by
  cases h with
  | last _ _ hn => exact hn
  | stay _ _ hn => exact hn

theorem drop_step {N w σ} (h : Drop N w σ) (hw : Valid w) (c : Cut N w) {a r}
    (ht : c.tail = a :: r) :
    a - hmax c.W < r.length ∧ (BlockOutput c r (a - hmax c.W) (N - 1) σ ∨
      ∃ u, BlockOutput c r (a - hmax c.W) N u ∧ Drop N u σ) := by
  cases h with
  | last c' _ _ ht' hl ho =>
    obtain ⟨hW, hp, htail⟩ := cut_unique hw.1 c c'
    have hc : c = c' := by cases c; cases c'; cases hW; cases hp; cases htail; rfl
    subst c'
    have e := List.cons.inj (ht.symm.trans ht')
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hl, Or.inl ho⟩
  | stay c' _ _ ht' hl ho hd =>
    obtain ⟨hW, hp, htail⟩ := cut_unique hw.1 c c'
    have hc : c = c' := by cases c; cases c'; cases hW; cases hp; cases htail; rfl
    subst c'
    have e := List.cons.inj (ht.symm.trans ht')
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hl, Or.inr ⟨_, ho, hd⟩⟩

/-- A walk never climbs a level. -/
theorem walked_le {N M Y X Y1 X1} (h : Walked N Y X M Y1 X1) : M ≤ N := by
  induction h with
  | refl => exact le_rfl
  | solo _ _ _ _ _ ih => exact ih
  | common _ _ _ _ _ hoU _ _ ih => rcases output_level hoU with e | e <;> omega

/-- The drops pass through every pair the paired walk reaches at the starting level. -/
theorem walked_drop {N M Y X Y1 X1} (h : Walked N Y X M Y1 X1) :
    M = N → ∀ {σY σX : Word}, Valid Y → Valid X → Drop N Y σY → Drop N X σX →
      Drop N Y1 σY ∧ Drop N X1 σX ∧ Valid Y1 ∧ Valid X1 := by
  induction h with
  | refl =>
    intro _ σY σX hY hX dY dX
    exact ⟨dY, dX, hY, hX⟩
  | @solo N M Y X V Y1 X1 t s d hN ht ho _ ih =>
    intro hM σY σX hY hX dY dX
    obtain ⟨hl, hdx⟩ := drop_step dX hX d ht
    have hV := (output_valid hN hX d ht hl ho).1
    rcases hdx with hlast | ⟨u, hou, hdu⟩
    · obtain ⟨e, _⟩ := ho.unique hlast; omega
    · obtain ⟨_, e⟩ := ho.unique hou
      rw [← e] at hdu
      exact ih hM hY hV dY hdu
  | @common N K M Y X U V Y1 X1 a t r s c d hN ha ht hoU hoV hw ih =>
    intro hM σY σX hY hX dY dX
    have hMK := walked_le hw
    have hKN : K = N := by rcases output_level hoU with e | e <;> omega
    obtain ⟨hlY, hdy⟩ := drop_step dY hY c ha
    obtain ⟨hlX, hdx⟩ := drop_step dX hX d ht
    have hU := (output_valid hN hY c ha hlY hoU).1
    have hV := (output_valid hN hX d ht hlX hoV).1
    rcases hdy with hy | ⟨U', hyo, hyd⟩
    · obtain ⟨e, _⟩ := hoU.unique hy; omega
    rcases hdx with hx | ⟨V', hxo, hxd⟩
    · obtain ⟨e, _⟩ := hoV.unique hx; omega
    obtain ⟨_, e1⟩ := hoU.unique hyo
    obtain ⟨_, e2⟩ := hoV.unique hxo
    rw [← e1] at hyd
    rw [← e2] at hxd
    subst hKN
    exact ih (by omega) hU hV hyd hxd

/-- WDL truncated at the level drop (the paired-step proof of `wdl_block`, stopped when the
    common exit leaves level `N`). -/
theorem phase_block {P : ℚ} (hIH : IH P) : ∀ (n N : ℕ) (Y X : Word), Y.length + X.length = n →
    2 ≤ N → (N : ℚ) < P → Valid Y → Valid X →
    ∀ (c : Cut N Y) (d : Cut N X), BlockWeak c d →
    ∀ σY σX, Drop N Y σY → Drop N X σX → Flat σY σX ∧ Def Y - Def X ≤ Def σY - Def σX := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N Y X hn hN hP hY hX c d h σY σX hDY hDX
  obtain ⟨b, s, hb⟩ := tail_cons' d
  obtain ⟨hl, hdx⟩ := drop_step hDX hX d hb
  obtain ⟨M', v, _, hMN, hv, hV, ho, _⟩ := exact_exit hN hX.1 d hb hl
  rcases h.1.lt_or_eq with hz | hz
  · -- distinct blocks: only the dominated word exits, at the same level
    have hMe := cross_level' c d hz ho
    rw [hMe] at ho
    rcases hdx with hlast | ⟨u, hou, hdu⟩
    · obtain ⟨e, _⟩ := ho.unique hlast; omega
    obtain ⟨_, e⟩ := ho.unique hou
    rw [← e] at hdu
    have hvn := drop_nonfus hdu
    obtain ⟨e'⟩ := geometric_cut hN hv.1 hv.2 hvn
    have hce := cross_block_step hY.1 hv c d h hz hb hl ho e'
    have hdv := def_solo hX d hb hl ho hN
    obtain ⟨hF, hg⟩ := ih (Y.length + v.length) (by omega) N Y v rfl hN hP hY hv c e' hce.1
      σY σX hDY hdu
    exact ⟨hF, by linarith⟩
  · -- same block: both exit with a common carried prefix, to one level
    obtain ⟨a, r, ha⟩ := tail_cons' c
    obtain ⟨hl', hdy⟩ := drop_step hDY hY c ha
    obtain ⟨M3, U, hM3, _, hU, hUl, hoU, _⟩ := exact_exit hN hY.1 c ha hl'
    obtain ⟨hMM, hF, _, hdebit⟩ := same_block_outputs hY.1 hX.1 hz h ha hb hl hoU ho
    obtain ⟨hp, _⟩ := cut_common hY.1 hX.1 hz
    have hsY : startBit Y = startBit c.pre :=
      (congrArg startBit c.split).trans (startBit_append (pre_ne c))
    have hsX : startBit X = startBit d.pre :=
      (congrArg startBit d.split).trans (startBit_append (pre_ne d))
    have hlead : startBit Y = startBit X := by rw [hsY, hsX, hp]
    have hUV := flat_head hF hv.2
    have hgain : Def Y - Def X ≤ Def U - Def v := by
      show (Y.length : ℤ) - startBit Y - ((X.length : ℤ) - startBit X) ≤
        (U.length : ℤ) - startBit U - ((v.length : ℤ) - startBit v)
      omega
    rcases hdy with hyl | ⟨U', hyo, hyd⟩ <;> rcases hdx with hxl | ⟨v', hxo, hxd⟩
    · -- both drop: the outputs are the drop words
      obtain ⟨_, e1⟩ := hoU.unique hyl
      obtain ⟨_, e2⟩ := ho.unique hxl
      rw [← e1, ← e2]
      exact ⟨hF, hgain⟩
    · obtain ⟨e1, _⟩ := hoU.unique hyl
      obtain ⟨e2, _⟩ := ho.unique hxo
      omega
    · obtain ⟨e1, _⟩ := hoU.unique hyo
      obtain ⟨e2, _⟩ := ho.unique hxl
      omega
    · -- both stay at level N
      obtain ⟨_, e1⟩ := hoU.unique hyo
      obtain ⟨_, e2⟩ := ho.unique hxo
      rw [← e1] at hyd
      rw [← e2] at hxd
      have hUn := drop_nonfus hyd
      have hvn := drop_nonfus hxd
      obtain ⟨cU⟩ := geometric_cut hN hU.1 hU.2 hUn
      obtain ⟨cv⟩ := geometric_cut hN hv.1 hv.2 hvn
      have hB := ((repaired_theorem6.2.2 P N hN hP hIH).2.1 U v hU hv hUn hvn cU cv hF).1
      obtain ⟨hF', hg'⟩ := ih (U.length + v.length) (by omega) N U v rfl hN hP hU hv cU cv hB
        σY σX hyd hxd
      exact ⟨hF', by linarith⟩

/-- **Phase WDL**: under `IH P`, `N < P`, domination and the `Def` lead survive to the level drop. -/
theorem phase_wdl {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y σX σY : Word} (hX : Valid X) (hY : Valid Y) (d : Dom Y X)
    (hDY : Drop N Y σY) (hDX : Drop N X σX) :
    Dom σY σX ∧ Def Y - Def X ≤ Def σY - Def σX := by
  have hF := dom_iff_flat.mp d
  have hYn := drop_nonfus hDY
  have hXn := drop_nonfus hDX
  obtain ⟨c⟩ := geometric_cut hN hY.1 hY.2 hYn
  obtain ⟨e⟩ := geometric_cut hN hX.1 hX.2 hXn
  have hB := ((repaired_theorem6.2.2 P N hN hP hIH).2.1 Y X hY hX hYn hXn c e hF).1
  obtain ⟨h1, h2⟩ := phase_block hIH _ N Y X rfl hN hP hY hX c e hB σY σX hDY hDX
  exact ⟨dom_iff_flat.mpr h1, h2⟩

/-- A dominated pair with a strict lead, reached by the walk before the drop, gives LDC's conclusion. -/
theorem drop_of_walkDom {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y σX σY : Word} (hX : Valid X) (hY : Valid Y) (hDY : Drop N Y σY) (hDX : Drop N X σX)
    (w : ∃ Y1 X1, Walked N Y X N Y1 X1 ∧ Dom Y1 X1 ∧ Def X1 < Def Y1) :
    Dom σY σX ∧ Def σX < Def σY := by
  obtain ⟨Y1, X1, hw, dm, g⟩ := w
  obtain ⟨dY1, dX1, hY1, hX1⟩ := walked_drop hw rfl hY hX hDY hDX
  obtain ⟨h1, h2⟩ := phase_wdl hIH hN hP hX1 hY1 dm dY1 dX1
  exact ⟨h1, by linarith⟩

end WDL

/-! ## Odometer brick: the level-3 cut on (3, 13/4) -/

/-- **Level-3 cut length** (`k = L + 4`): for `w = 1 :: 2 :: t :: r`, if the
    lower (level-2) reader takes one block exit (to level one, since `[1,2]` cannot carry at level
    two) and its level-one leaf fails, the level-3 cut prefix has length `L + 4`, `L = r[t-2]`, and
    ends at bit `leaf[leaf₀] + (t - 2)`. Via `CutReplay` (`repaired_theorem6`). -/
theorem cut_len_three {P : ℚ} (hp : (3 : ℚ) < P) (ih : IH P) {t L : ℕ} {r : Word}
    (hw : Valid (1 :: 2 :: t :: r)) (hn : ¬ IsFusible (Point 3 (1 :: 2 :: t :: r) - 1))
    (hn2 : ¬ IsFusible (Point 2 (1 :: 2 :: t :: r) - 1))
    (hl : t - 2 < r.length) (hL : r[t - 2]? = some L)
    (hleaf : startBit (survivor (t - 2) r) + 2 < (survivor (t - 2) r).length)
    (c : Cut 3 (1 :: 2 :: t :: r)) :
    c.pre.length = L + 4 ∧
      endBit c.pre = (survivor (t - 2) r)[startBit (survivor (t - 2) r)]?.getD 0 + (t - 2) := by
  have ho : Ordered (1 :: 2 :: t :: r) := hw.1.1
  have ht2 : 2 < t := by
    have h := List.pairwise_cons.mp (List.pairwise_cons.mp ho).2
    exact h.1 t (by simp)
  have hrt : ∀ i ∈ r, t < i := by
    have h := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).2
    exact h.1
  -- the level-2 cut is [1, 2]
  obtain ⟨c2⟩ := geometric_cut (N := 2) le_rfl hw.1 hw.2 hn2
  have hlen2 := cut_len_two (P := P) (k := 1) (r := 2 :: t :: r) (by linarith) ih hw hn2 c2
  have hs : c2.pre ++ c2.tail = [1, 2] ++ (t :: r) := c2.split.symm
  obtain ⟨hpre, htail⟩ := List.append_inj hs (by simp [hlen2])
  have hh : hmax c2.W = 2 := by rw [← c2.last, hpre]; rfl
  have hl2 : t - hmax c2.W < r.length := by rw [hh]; exact hl
  obtain ⟨M, u, _, _, hu, _, hout, _⟩ := exact_exit (N := 2) le_rfl hw.1 c2 htail hl2
  -- [1, 2] cannot carry at level two: the carried prefix would have value 1
  have hM : M = 1 ∧ u = survivor (t - 2) r := by
    rcases hout with ⟨_, hM, hu'⟩ | ⟨_, _, e, he, hv, _, _⟩
    · exact ⟨hM, by rw [hu', hh]⟩
    · exfalso
      have h1 : value e < bit 0 := value_lt he.1 (fun i hi => he.2 i hi)
      rw [hv, hpre, hh] at h1
      norm_num [value, bit] at h1
  obtain ⟨rfl, rfl⟩ := hM
  rw [hh] at hout
  -- the level-one leaf of the lower reader
  obtain ⟨a0, rest, hu0⟩ : ∃ a0 rest, survivor (t - 2) r = a0 :: rest := by
    cases h : survivor (t - 2) r with
    | nil => rw [h] at hleaf; simp at hleaf
    | cons a0 rest => exact ⟨a0, rest, rfl⟩
  have hleaf' : a0 + 2 < (a0 :: rest).length := by rw [hu0] at hleaf; exact hleaf
  have hF1 : Failure 1 (a0 :: rest) (a0 + 1) 0 (a0 :: rest) := Failure.leaf hleaf'
  rw [hu0] at hout
  have hF2 : Failure 2 (1 :: 2 :: t :: r) ((1 :: 2 :: t :: r : Word).length - (a0 :: rest).length + (a0 + 1)) (0 + (t - hmax c2.W))
      (a0 :: rest) :=
    Failure.exit c2 le_rfl hn2 htail hl2 (by rw [hh]; exact hout) hF1
  obtain ⟨hk, hend⟩ := repaired_theorem6.2.1 P 3 (by decide) (by exact_mod_cast hp) ih _ hw hn c
    _ _ _ hF2
  -- arithmetic: |w| - |u| + a0 + 1 = r[t-2] + 4
  have hsl : (a0 :: rest).length = r.length - (t - 2) := by
    rw [← hu0]; simp [survivor]
  have ha0 : a0 = L - (t - 2) := by
    have h0 : (survivor (t - 2) r)[0]? = some a0 := by rw [hu0]; rfl
    have h1 : (survivor (t - 2) r)[0]? = some (L - (t - 2)) := by simp [survivor, hL]
    rw [h0] at h1
    exact Option.some.inj h1
  have hLt : t < L := hrt L (List.mem_of_getElem? hL)
  refine ⟨?_, ?_⟩
  · rw [hk, hsl, ha0]
    simp only [List.length_cons]
    omega
  · rw [hend, hu0, hh]
    simp [startBit]

end
end FusibleNumber.Theorem6

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value Dom Def startBit level_one_all)
noncomputable section
namespace Band

/-- **LDC on the band**: on a strict-star row, the drop word of `b` dominates the drop
    word of `u = S P` with a strict `Def` lead. A statement about two level-2 words; it asks for no
    membership or height at or above 3 (no `IsFusible b`). -/
def LDCBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (U Y σu σb : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid U → Valid Y → Point 3 U = S P → Point 3 Y = 2 * S P - 1 - a →
  FusibleNumber.Theorem6.WDL.Drop 3 U σu → FusibleNumber.Theorem6.WDL.Drop 3 Y σb →
  Dom σb σu ∧ Def σu < Def σb

/-- **LDC certificate form**: a pair reached by the paired walk while both
    words are still at level 3 is dominated with a strict lead. -/
def LDCWalkBand : Prop := ∀ (P v a : ℚ) (n : ℕ) (U Y : Word), Limit P →
  InIv v (S v) (S P) n → 2 < v → v < 9/4 → v ≠ 33/16 → v ≠ 17/8 →
  IsFusible a → Z v ≤ a → a < 3 → 3 ≤ 2 * S P - 1 - a → IH P →
  Valid U → Valid Y → Point 3 U = S P → Point 3 Y = 2 * S P - 1 - a →
  ∃ Y1 U1, FusibleNumber.Theorem6.WDL.Walked 3 Y U 3 Y1 U1 ∧ Dom Y1 U1 ∧ Def U1 < Def Y1

/-- The level-three word of `u = S P` on a band row. -/
theorem u_word {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) (v94 : v < 9/4) (P3 : (3 : ℚ) < P) :
    ∃ U : Word, Valid U ∧ Point 3 U = S P := by
  obtain ⟨SPlt, -, -⟩ := band_bounds row v94
  have SPf : IsFusible (S P) := (succ_eq row.pred.1).1
  have PS : P < S P := by dsimp only [S]; linarith [gapOf_pos P]
  have g : EnxLimit.Grid (4 - S P) (0 + hmax (S P)) := by
    rw [zero_add]; exact gSub (FusibleNumber.Theorem6.BandT.grid_nat 4 _) (Splits.gridF SPf le_rfl)
  obtain ⟨U, oU, uval, umem⟩ := FusibleNumber.Theorem6.digits_of_grid (hmax (S P)) 0 _ g (by linarith)
    (by rw [show FusibleNumber.Theorem6.bit 0 = (1:ℚ) by norm_num]; linarith)
  have une : U ≠ [] := by intro h; rw [h] at uval; simp at uval; linarith
  refine ⟨U, ⟨⟨oU, fun i hi => (umem i hi).1⟩, une⟩, ?_⟩
  unfold FusibleNumber.Theorem6.Point; rw [uval]; push_cast; ring

/-- **StrictStarBand from LDC** (Lemma T's step 4, one level up). -/
theorem strictStarBand_of_ldc (ldc : LDCBand) : StrictStarBand := by
  intro P v a b n row v2 v94 h33 h17 a3 b3 ih
  have gP : IH P := fun t ht lt => (ih t ht lt).1
  obtain ⟨P3, bP, bs, -, -, ⟨Y, hY, eY⟩⟩ := band_words row v2 v94 b3
  obtain ⟨U, hU, eU⟩ := u_word row v94 P3
  have beq : b = 2 * S P - 1 - a := by linarith [row.split.value]
  -- u = S P is a successor: its level-three leaf is not limit-accepted
  have nlu : ¬ Limit (S P) := fun h => h.2.2 ⟨P, row.pred.1, rfl⟩
  obtain ⟨X', hRU, dX⟩ := leaf_of_nonlimit hU eU nlu
  have nlb : ¬ Limit b := fun h => h.2.2 bs
  rcases FusibleNumber.Theorem6.WDL.transcript (N := 3) (by norm_num) hY with ⟨q, k, w, lq⟩ | ⟨Y', hRY⟩
  · exact nlb (eY ▸ w.inverse_limit lq)
  -- both transcripts pass through their level drops
  obtain ⟨σu, dU, hRσu, hσu⟩ := FusibleNumber.Theorem6.WDL.reach_drop hRU hU (by norm_num)
  obtain ⟨σb, dY, hRσb, hσb⟩ := FusibleNumber.Theorem6.WDL.reach_drop hRY hY (by norm_num)
  obtain ⟨dm, lead⟩ := ldc P v a n U Y σu σb row.pred row.window v2 v94 h33 h17 row.split.left
    row.high a3 (beq ▸ b3) gP hU hY eU (eY.trans beq) dU dY
  -- WDL(2), no premise, carries the lead to the leaves
  obtain ⟨-, hg⟩ := FusibleNumber.Theorem6.WDL.wdl_two hσu hσb dm hRσb hRσu
  -- b fusible: its leaf passes the level-one test, so Def Y' ≤ 2 < Def X' + 1
  obtain ⟨hl, k, w⟩ := hRY.trace hY
  have hf1 := (w.forward gP (eY ▸ bP) (eY ▸ row.split.right)).1
  have hb := (level_one_all Y' hl).1.mp hf1
  have : Def Y' ≤ 2 := by unfold Def; omega
  omega

/-- The certificate form implies LDC (phase WDL at N = 3). -/
theorem ldc_of_walk (h : LDCWalkBand) : LDCBand := by
  intro P v a n U Y σu σb hP iv v2 v94 h33 h17 ha za a3 b3 ih hU hY eU eY dU dY
  have w := h P v a n U Y hP iv v2 v94 h33 h17 ha za a3 b3 ih hU hY eU eY
  have svp : v + 1 ≤ S P := by
    have lo : edge v (S v) n ≤ S P := iv.2.2.2.2.1
    rw [edges] at lo
    have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at divle
    dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit iv.1) hP.1 svp
  have P3 : ((3 : ℕ) : ℚ) < P := by push_cast; linarith
  exact FusibleNumber.Theorem6.WDL.drop_of_walkDom ih (N := 3) (by norm_num) P3 hU hY dY dU w

theorem strictStarBand_of_ldcWalk (h : LDCWalkBand) : StrictStarBand :=
  strictStarBand_of_ldc (ldc_of_walk h)

end Band

/-- **7.1 below 13/4 from LDC + LowRowsResidual + BaseBand** (merged project). -/
theorem conj_below_13_4_ldc (h : Band.LDCBand) (res : MD.LowRowsResidual)
    (base : Band.BaseBand) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Band.conj_below_13_4_of_three (Band.strictStarBand_of_ldc h) (MD.lowRowsBand_of_residual res)
    base iv hq hlt

end

#print axioms FusibleNumber.Theorem6.WDL.reach_drop
#print axioms FusibleNumber.Theorem6.WDL.walked_drop
#print axioms FusibleNumber.Theorem6.WDL.phase_wdl
#print axioms FusibleNumber.Theorem6.WDL.drop_of_walkDom
#print axioms FusibleNumber.Theorem6.cut_len_three
#print axioms Band.u_word
#print axioms Band.strictStarBand_of_ldc
#print axioms Band.ldc_of_walk
#print axioms Band.strictStarBand_of_ldcWalk
#print axioms conj_below_13_4_ldc
end FusibleNumber.TheoremC.HeightBridge
