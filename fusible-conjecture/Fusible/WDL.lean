module

public import Fusible.LevelTwo

@[expose] public section

/-! # Walk Def-Lead (WDL)

`Reach N w l`: the Theorem-6 transcript of `classified` (Theorem6.lean) from the level-`N`
word `w` reaches the level-one leaf `l` (accepted or failed; `Failure` is the failed case).
It uses exactly `classified`'s steps: geometric cut, long block exit, `BlockOutput`.

WDL: if `Dom Y X` (LevelTwo.lean) and both transcripts end in leaves `Y'`, `X'`, then
`Dom Y' X'` and `Def Y - Def X ≤ Def Y' - Def X'`. `wdl_two` is the level-two case with no
premise; `wdl` is every level `N ≥ 2` under `IH P`, `N < P`.

Proof: the induction of `compare_level` (Transcript.lean), with `Def` tracked. Same block:
both words share the cut prefix (equal leads), `same_block_outputs` gives `Flat` outputs and
the length debit. Distinct blocks: only the dominated word exits (`cross_block_step`), and a
same-level exit never raises `Def` (`def_solo`). -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords
noncomputable section

namespace WDL

inductive Reach : ℕ → Word → Word → Prop where
  | leaf {w : Word} : Reach 1 w w
  | exit {N M : ℕ} {w u r l : Word} {t : ℕ} (c : Cut N w) :
      2 ≤ N → ¬ IsFusible (Point N w - 1) → c.tail = t :: r → t - hmax c.W < r.length →
      BlockOutput c r (t - hmax c.W) M u → Reach M u l → Reach N w l

theorem reach_of_failure {N w B S l} (h : Failure N w B S l) : Reach N w l := by
  induction h with
  | leaf _ => exact .leaf
  | exit c hN hn ht hl ho _ ih => exact .exit c hN hn ht hl ho ih

theorem tail_cons' {N w} (c : Cut N w) : ∃ a r, c.tail = a :: r := by
  cases h : c.tail with
  | nil => exact (c.tailNonempty h).elim
  | cons a r => exact ⟨a, r, rfl⟩

theorem pre_ne {N w} (c : Cut N w) : c.pre ≠ [] := by
  intro hn
  have hh := c.last
  simp [hn] at hh
  have := SE1.hmax_pos c.runStart.1 c.runStart.2.1
  omega

theorem startBit_append {p t : Word} (h : p ≠ []) : startBit (p ++ t) = startBit p := by
  cases p with
  | nil => exact (h rfl).elim
  | cons a p => rfl

theorem flat_head {x y : Word} (h : Flat x y) (hy : y ≠ []) : startBit x ≤ startBit y := by
  have h0 := h.2 0 (List.length_pos_iff.mpr hy)
  cases x with
  | nil =>
    have := h.1
    cases y with
    | nil => exact (hy rfl).elim
    | cons _ _ => simp at this
  | cons a x =>
    cases y with
    | nil => exact (hy rfl).elim
    | cons b y => simpa using h0

theorem dom_iff_flat {Y X : Word} : Dom Y X ↔ Flat Y X := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    have hy : i < Y.length := by omega
    rw [List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hi]
    simpa using h i hi hy
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun k hx hy => ?_⟩
    have := h k hx
    rw [List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hx] at this
    simpa using this

/-- `classified` with the leaf recorded: the transcript stops at a limit, or reaches a leaf. -/
theorem transcript {N : ℕ} (hN : 1 ≤ N) {w : Word} (hw : Valid w) :
    (∃ q k, Walk k (Point N w) q ∧ Limit q) ∨ ∃ l, Reach N w l := by
  let A (w : Word) := ∀ N : ℕ, 1 ≤ N → Valid w →
    (∃ q k, Walk k (Point N w) q ∧ Limit q) ∨ ∃ l, Reach N w l
  suffices h : A w from h N hN hw
  refine (measure (fun w : Word => w.length)).wf.induction w ?_
  intro w ih N hN hw
  by_cases nh : N = 1
  · subst N; exact Or.inr ⟨w, .leaf⟩
  have hN2 : 2 ≤ N := by omega
  by_cases ht : IsFusible (Point N w - 1)
  · have ht' := add_one_limit ht
    have he : Point N w - 1 + 1 = Point N w := by ring
    exact Or.inl ⟨_, 0, .refl _, he ▸ ht'⟩
  · obtain ⟨c⟩ := geometric_cut hN2 hw.1 hw.2 ht
    obtain ⟨a, r, hr⟩ := tail_cons' c
    have ho : Ordered c.tail := (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1
    have hrne : r ≠ [] := by
      have h := cut_tail_two c ht
      rw [hr, List.length_cons] at h
      exact List.length_pos_iff.mp (by omega)
    rcases le_or_gt r.length (a - hmax c.W) with h | h
    · obtain ⟨q, hq, _, hL⟩ := block_stops c hr ho hrne h
      exact Or.inl ⟨_, _, hq, hL⟩
    · obtain ⟨M, u, hM, _, hu, hlen, hOut, hh⟩ := exact_exit hN2 hw.1 c hr h
      rcases ih u hlen M hM hu with ⟨q, k, hq, hL⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨q, _, hh.append hq, hL⟩
      · exact Or.inr ⟨l, .exit c hN2 ht hr h hOut hl⟩

theorem Reach.trace {N w l} (h : Reach N w l) (hw : Valid w) :
    Valid l ∧ ∃ k, Walk k (Point N w) (Point 1 l) := by
  induction h with
  | leaf => exact ⟨hw, 0, .refl _⟩
  | @exit N M w u r l t c hN hn htail hlong hOut hf ih =>
    obtain ⟨M', u', _, _, hu', _, hout', hwalk⟩ := exact_exit hN hw.1 c htail hlong
    obtain ⟨e1, e2⟩ := hOut.unique hout'
    rw [← e1, ← e2] at hwalk
    rw [← e2] at hu'
    obtain ⟨hl, k, hk⟩ := ih hu'
    exact ⟨hl, _, hwalk.append hk⟩

theorem reach_one {w l : Word} (h : Reach 1 w l) : l = w := by
  cases h with
  | leaf => rfl
  | exit _ hN => omega

theorem reach_nonfus {N w l} (h : Reach N w l) (hN : 2 ≤ N) : ¬ IsFusible (Point N w - 1) := by
  cases h with
  | leaf => omega
  | exit _ _ hn => exact hn

theorem reach_step {N w l} (h : Reach N w l) (hw : Valid w) (hN : 2 ≤ N) (c : Cut N w) {a r}
    (ht : c.tail = a :: r) :
    ¬ IsFusible (Point N w - 1) ∧ a - hmax c.W < r.length ∧
    ∃ M u, BlockOutput c r (a - hmax c.W) M u ∧ Reach M u l := by
  cases h with
  | leaf => omega
  | @exit _ M _ u r' _ t c' _ hn ht' hl ho hf =>
    obtain ⟨hW, hp, htail⟩ := cut_unique hw.1 c c'
    have hc : c = c' := by cases c; cases c'; cases hW; cases hp; cases htail; rfl
    subst c'
    have e := List.cons.inj (ht.symm.trans ht')
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hl, M, u, ho, hf⟩

theorem cross_level' {N x y a r M u} (c : Cut N x) (d : Cut N y)
    (hz : Z c.W < Z d.W) (ho : BlockOutput d r a M u) : M = N := by
  rcases ho with ⟨hW, _, _⟩ | ⟨_, e, _⟩
  · have h : Z c.W ≤ d.W := by
      by_contra! h
      exact run_has_no_limit d.runStart.1 (SE1.runlim_ns c.runStart.1) h hz
    unfold Z at h
    linarith [c.lower, Cell.gapOf_pos c.W]
  · exact e

/-- Single step: a same-level block exit never raises `Def`
    (the carried prefix is no longer, and its lead drops by at most one). -/
theorem def_solo {N : ℕ} {w u : Word} (hw : Valid w) (d : Cut N w) {t : ℕ} {r : Word}
    (ht : d.tail = t :: r) (hl : t - hmax d.W < r.length)
    (ho : BlockOutput d r (t - hmax d.W) N u) (hN : 2 ≤ N) : Def u ≤ Def w := by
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
    ≤ (w.length : ℤ) - startBit w
  rw [hsu, hsw, List.length_append, hsl]
  omega

/-- The block form of WDL, by induction on the total length (cf. `compare_level`). -/
theorem wdl_block {P : ℚ} (hIH : IH P) : ∀ (n N : ℕ) (Y X : Word), Y.length + X.length = n →
    2 ≤ N → (N : ℚ) < P → Valid Y → Valid X →
    ∀ (c : Cut N Y) (d : Cut N X), BlockWeak c d →
    ∀ Y' X', Reach N Y Y' → Reach N X X' → Flat Y' X' ∧ Def Y - Def X ≤ Def Y' - Def X' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N Y X hn hN hP hY hX c d h Y' X' hRY hRX
  obtain ⟨b, s, hb⟩ := tail_cons' d
  obtain ⟨_, hl, M, v, ho, hRv⟩ := reach_step hRX hX hN d hb
  obtain ⟨M', v', _, hMN, hv, hV, ho', _⟩ := exact_exit hN hX.1 d hb hl
  obtain ⟨e1, e2⟩ := ho.unique ho'
  rw [← e2] at hv hV
  rw [← e1] at hMN
  rcases h.1.lt_or_eq with hz | hz
  · -- distinct blocks: only the dominated word exits
    have hMe := cross_level' c d hz ho
    rw [hMe] at ho hRv
    have hvn := reach_nonfus hRv hN
    obtain ⟨e⟩ := geometric_cut hN hv.1 hv.2 hvn
    have hce := cross_block_step hY.1 hv c d h hz hb hl ho e
    have hdv := def_solo hX d hb hl ho hN
    obtain ⟨hF, hg⟩ := ih (Y.length + v.length) (by omega) N Y v rfl hN hP hY hv c e hce.1
      Y' X' hRY hRv
    exact ⟨hF, by linarith⟩
  · -- same block: both exit with a common carried prefix
    obtain ⟨a, r, ha⟩ := tail_cons' c
    obtain ⟨_, hl', M2, U, hoU, hRU⟩ := reach_step hRY hY hN c ha
    obtain ⟨M3, U', hM3, _, hU, hUl, hoU', _⟩ := exact_exit hN hY.1 c ha hl'
    obtain ⟨f1, f2⟩ := hoU.unique hoU'
    rw [← f2] at hU hUl
    rw [← f1] at hM3
    obtain ⟨hMM, hF, _, hdebit⟩ := same_block_outputs hY.1 hX.1 hz h ha hb hl hoU ho
    rw [← hMM] at hRv hMN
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
    rcases (show M2 = 1 ∨ 2 ≤ M2 by omega) with h1 | h2
    · subst h1
      have eY := reach_one hRU
      have eX := reach_one hRv
      subst eY eX
      exact ⟨hF, hgain⟩
    · have hUn := reach_nonfus hRU h2
      have hvn := reach_nonfus hRv h2
      obtain ⟨cU⟩ := geometric_cut h2 hU.1 hU.2 hUn
      obtain ⟨cv⟩ := geometric_cut h2 hv.1 hv.2 hvn
      have hP' : (M2 : ℚ) < P := by
        have : (M2 : ℚ) ≤ N := by exact_mod_cast hMN
        linarith
      have hB := ((repaired_theorem6.2.2 P M2 h2 hP' hIH).2.1 U v hU hv hUn hvn cU cv hF).1
      obtain ⟨hF', hg'⟩ := ih (U.length + v.length) (by omega) M2 U v rfl h2 hP' hU hv cU cv hB
        Y' X' hRU hRv
      exact ⟨hF', by linarith⟩

/-- **WDL(N)**: under `IH P` with `N < P`, a dominating word keeps its `Def` lead
    through the Theorem-6 transcript, and the leaves stay dominated. -/
theorem wdl {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y) (d : Dom Y X)
    (hRY : Reach N Y Y') (hRX : Reach N X X') :
    Dom Y' X' ∧ Def Y - Def X ≤ Def Y' - Def X' := by
  have hF := dom_iff_flat.mp d
  have hYn := reach_nonfus hRY hN
  have hXn := reach_nonfus hRX hN
  obtain ⟨c⟩ := geometric_cut hN hY.1 hY.2 hYn
  obtain ⟨e⟩ := geometric_cut hN hX.1 hX.2 hXn
  have hB := ((repaired_theorem6.2.2 P N hN hP hIH).2.1 Y X hY hX hYn hXn c e hF).1
  obtain ⟨h1, h2⟩ := wdl_block hIH _ N Y X rfl hN hP hY hX c e hB Y' X' hRY hRX
  exact ⟨dom_iff_flat.mpr h1, h2⟩

theorem ih_21_8 : IH (21/8) := fun _ hf lt _ _ _ iv => UpperBands.conj_below_21_8 iv hf lt

/-- **WDL(2)**, no premise. -/
theorem wdl_two {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y) (d : Dom Y X)
    (hRY : Reach 2 Y Y') (hRX : Reach 2 X X') :
    Dom Y' X' ∧ Def Y - Def X ≤ Def Y' - Def X' :=
  wdl ih_21_8 le_rfl (by norm_num) hX hY d hRY hRX

/-- Star's certificate shape at level `N`: a strict `Def` lead over a word whose leaf is not
    limit-accepted makes the dominating point nonfusible (forward walk under `IH P`). -/
theorem wdl_nonfusible {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P)
    {X Y X' Y' : Word} (hX : Valid X) (hY : Valid Y) (d : Dom Y X)
    (hRY : Reach N Y Y') (hRX : Reach N X X') (hYP : Point N Y < P)
    (gain : Def X < Def Y) (nl : 1 < Def X') : ¬ IsFusible (Point N Y) := by
  intro hf
  obtain ⟨-, hg⟩ := wdl hIH hN hP hX hY d hRY hRX
  obtain ⟨hl, k, hk⟩ := hRY.trace hY
  have hf1 := (hk.forward hIH hYP hf).1
  have hb := (level_one_all Y' hl).1.mp hf1
  have : (Y'.length : ℤ) ≤ startBit Y' + 2 := by exact_mod_cast hb
  have hD : Def Y' ≤ 2 := by show (Y'.length : ℤ) - startBit Y' ≤ 2; omega
  linarith

end WDL

#print axioms WDL.reach_of_failure
#print axioms WDL.transcript
#print axioms WDL.Reach.trace
#print axioms WDL.def_solo
#print axioms WDL.wdl_block
#print axioms WDL.wdl
#print axioms WDL.wdl_two
#print axioms WDL.wdl_nonfusible

end
end FusibleNumber.Theorem6
