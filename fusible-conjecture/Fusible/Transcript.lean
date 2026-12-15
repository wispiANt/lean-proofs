module

public import Fusible.Theorem6

@[expose] public section

namespace FusibleNumber.Theorem6

open GapA2 EnxLimit Splits RunWords
noncomputable section

private theorem translate_point {N : ℕ} (hN : 1 ≤ N) (w : Word) :
    Point N w - 1 = Point (N - 1) w := by
  simp only [Point, Nat.cast_sub hN, Nat.cast_one]; ring

private theorem tail_cons {N w} (c : Cut N w) : ∃ a r, c.tail = a :: r := by
  cases h : c.tail with
  | nil => exact (c.tailNonempty h).elim
  | cons a r => exact ⟨a, r, rfl⟩

private theorem ordered_cut_tail {N w} (hw : Valid w) (c : Cut N w) : Ordered c.tail :=
  (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1

private theorem rest_nonempty {N w a r} (c : Cut N w) (hn : ¬ IsFusible (Point N w - 1))
    (h : c.tail = a :: r) : r ≠ [] := by
  intro e
  simpa [h, e] using cut_tail_two c hn

private theorem failure_step {N w B S l} (h : Failure N w B S l) (hw : Valid w)
    (hN : 2 ≤ N) (c : Cut N w) {a r} (ht : c.tail = a :: r) :
    ¬ IsFusible (Point N w - 1) ∧ a - hmax c.W < r.length ∧
    ∃ M u D T, BlockOutput c r (a - hmax c.W) M u ∧ Failure M u D T l ∧
      B = w.length - u.length + D := by
  cases h with
  | leaf _ => omega
  | @exit N M w u r' l b D T c' _ hn ht' hl ho hf =>
    obtain ⟨hW, hp, htail⟩ := cut_unique hw.1 c c'
    have hc : c = c' := by cases c; cases c'; cases hW; cases hp; cases htail; rfl
    subst c'
    have e := List.cons.inj (ht.symm.trans ht')
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hl, M, u, D, T, ho, hf, rfl⟩

private theorem valid_exit {N w a r M u} (hN : 2 ≤ N) (hw : Valid w) (c : Cut N w)
    (ht : c.tail = a :: r) (hl : a - hmax c.W < r.length)
    (ho : BlockOutput c r (a - hmax c.W) M u) :
    1 ≤ M ∧ M ≤ N ∧ Valid u ∧ u.length < w.length ∧
      Walk (a - hmax c.W) (Point N w) (Point M u) := by
  obtain ⟨M', u', h₁, h₂, h₃, h₄, ho', h₅⟩ := exact_exit hN hw.1 c ht hl
  obtain ⟨rfl, rfl⟩ := ho.unique ho'
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private def FlatDominanceAt (P : ℚ) (N : ℕ) : Prop :=
  ∀ x y : Word, Valid x → Valid y → Point N x < P → IsFusible (Point N x) →
    (Flat x y → IsFusible (Point N y)) ∧ (FlatStrict x y → Limit (Point N y))

private def FlatRankAt (N : ℕ) : Prop :=
  ∀ x y : Word, Valid x → Valid y → Flat x y →
    ∀ B C S T l m, Failure N x B S l → Failure N y C T m → B ≤ C

private theorem flat_one (P : ℚ) : FlatDominanceAt P 1 ∧ FlatRankAt 1 := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy _ hf
    cases x with
    | nil => exact (hx.2 rfl).elim
    | cons a r =>
      cases y with
      | nil => exact (hy.2 rfl).elim
      | cons b s =>
        exact ⟨fun h => (level_one_dominance hx.1 hy.1 h).1 hf,
          fun h => (level_one_dominance hx.1 hy.1 h.1).2.1 h hf⟩
  · intro x y hx hy h B C S T l m hf hg
    cases hf with
    | leaf _ =>
      cases hg with
      | leaf _ => have e := h.2 0 (by simp); simpa using e
      | exit _ hn => omega
    | exit _ hn => omega

private theorem source_long {N x y a b r s} {c : Cut N x} {d : Cut N y}
    (hz : Z c.W = Z d.W) (h : BlockWeak c d) (hx : Valid x) (hy : Valid y)
    (ha : c.tail = a :: r) (hb : d.tail = b :: s) (hl : b - hmax d.W < s.length) :
    a - hmax c.W < r.length := by
  obtain ⟨_, hW⟩ := cut_common hx.1 hy.1 hz
  have h := h.2
  rw [ha, hb] at h
  have he := h.2 0 (by simp)
  have hn := h.1
  simp only [List.length_cons] at hn
  rw [hW]
  change a ≤ b at he
  omega

private theorem cross_level {N x y a r M u} (c : Cut N x) (d : Cut N y)
    (hz : Z c.W < Z d.W) (ho : BlockOutput d r a M u) : M = N := by
  rcases ho with ⟨hW, _, _⟩ | ⟨_, e, _⟩
  · have h : Z c.W ≤ d.W := by
      by_contra! h
      exact run_has_no_limit d.runStart.1 (SE1.runlim_ns c.runStart.1) h hz
    unfold Z at h
    linarith [c.lower, Cell.gapOf_pos c.W]
  · exact e

private def CompareAt (P : ℚ) (N : ℕ) (y : Word) : Prop :=
  ∀ x : Word, Valid x → Valid y →
    ((Point N x < P → IsFusible (Point N x) →
      (Flat x y → IsFusible (Point N y)) ∧ (FlatStrict x y → Limit (Point N y))) ∧
    (Point N x < P → IsFusible (Point N x) →
      ¬ IsFusible (Point N x - 1) → ¬ IsFusible (Point N y - 1) →
      ∀ (c : Cut N x) (d : Cut N y),
        (BlockWeak c d → IsFusible (Point N y)) ∧ (BlockStrict c d → Limit (Point N y))) ∧
    (Flat x y → ∀ B C S T l m, Failure N x B S l → Failure N y C T m → B ≤ C) ∧
    (∀ (c : Cut N x) (d : Cut N y), BlockWeak c d →
      ∀ B C S T l m, Failure N x B S l → Failure N y C T m → B ≤ C))

private theorem compare_level {P : ℚ} (hIH : IH P) {N : ℕ} (hN : 2 ≤ N)
    (hP : (N : ℚ) < P) (hReplay : CutReplay)
    (hLowD : FlatDominanceAt P (N - 1)) (hLowR : FlatRankAt (N - 1))
    (y : Word) : CompareAt P N y := by
  have lowerRank {x y} (hx : Valid x) (hy : Valid y) (hxn : ¬ IsFusible (Point N x - 1))
      (hyn : ¬ IsFusible (Point N y - 1)) (c : Cut N x) (d : Cut N y) (h : Flat x y) :
      c.pre.length ≤ d.pre.length := by
    obtain ⟨B, S, l, hf⟩ := Failure.exists_of_nonfusible (by omega : 1 ≤ N - 1) hx
      (translate_point (N := N) (by omega) x ▸ hxn)
    obtain ⟨C, T, m, hg⟩ := Failure.exists_of_nonfusible (by omega : 1 ≤ N - 1) hy
      (translate_point (N := N) (by omega) y ▸ hyn)
    rw [(hReplay P N hN hP hIH x hx hxn c B S l hf).1,
      (hReplay P N hN hP hIH y hy hyn d C T m hg).1]
    exact hLowR x y hx hy h _ _ _ _ _ _ hf hg
  refine (measure (fun w : Word => w.length)).wf.induction y ?_
  intro y ih
  have recur {M u v w} {d : Cut N w} {s k} (ho : BlockOutput d s k M v)
      (hMN : M ≤ N) (hV : v.length < y.length)
      (hu : Valid u) (hv : Valid v) :
      (Point M u < P → IsFusible (Point M u) →
        (Flat u v → IsFusible (Point M v)) ∧ (FlatStrict u v → Limit (Point M v))) ∧
      (Flat u v → ∀ B C S T l m, Failure M u B S l → Failure M v C T m → B ≤ C) := by
    rcases hMN.lt_or_eq with hlt | rfl
    · have e : M = N - 1 := by rcases ho with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> omega
      subst M
      exact ⟨hLowD u v hu hv, hLowR u v hu hv⟩
    · have h := ih v hV u hu hv
      exact ⟨h.1, h.2.2.1⟩
  intro x hx hy
  have blockD (hxP : Point N x < P) (hf : IsFusible (Point N x))
      (hxn : ¬ IsFusible (Point N x - 1)) (hyn : ¬ IsFusible (Point N y - 1))
      (c : Cut N x) (d : Cut N y) (h : BlockWeak c d) :
      IsFusible (Point N y) ∧ (BlockStrict c d → Limit (Point N y)) := by
    obtain ⟨b, s, hb⟩ := tail_cons d
    rcases le_or_gt s.length (b - hmax d.W) with hstop | hl
    · obtain ⟨q, hw, _, hL⟩ := block_stops d hb (ordered_cut_tail hy d) (rest_nonempty d hyn hb) hstop
      exact ⟨hw.inverse hL.1, fun _ => hw.inverse_limit hL⟩
    obtain ⟨M, v, hM, hMN, hv, hV, ho, hw⟩ := exact_exit hN hy.1 d hb hl
    rcases h.1.lt_or_eq with hz | hz
    · have hM' := cross_level c d hz ho
      subst M
      by_cases hvn : IsFusible (Point N v - 1)
      · have e : Point N v - 1 + 1 = Point N v := by ring
        have hL : Limit (Point N v) := e ▸ add_one_limit hvn
        exact ⟨hw.inverse hL.1, fun _ => hw.inverse_limit hL⟩
      obtain ⟨e⟩ := geometric_cut hN hv.1 hv.2 hvn
      have hce := cross_block_step hx.1 hv c d h hz hb hl ho e
      have hd := (ih v hV x hx hv).2.1 hxP hf hxn hvn c e
      have hL := hd.2 hce
      exact ⟨hw.inverse hL.1, fun _ => hw.inverse_limit hL⟩
    · obtain ⟨a, r, ha⟩ := tail_cons c
      have hl' := source_long hz h hx hy ha hb hl
      obtain ⟨M', u, hM', hMN', hu, hU, ho', hw'⟩ := exact_exit hN hx.1 c ha hl'
      obtain ⟨e, hF, hs, _⟩ := same_block_outputs hx.1 hy.1 hz h ha hb hl ho' ho
      subst M'
      obtain ⟨huf, _, huP⟩ := hw'.forward hIH hxP hf
      have hd := (recur ho hMN hV hu hv).1 huP huf
      exact ⟨hw.inverse (hd.1 hF), fun hst => hw.inverse_limit (hd.2 (hs hst))⟩
  have blockR (c : Cut N x) (d : Cut N y) (h : BlockWeak c d)
      (B C S T : ℕ) (l m : Word) (hf : Failure N x B S l) (hg : Failure N y C T m) : B ≤ C := by
    obtain ⟨b, s, hb⟩ := tail_cons d
    obtain ⟨hyn, hl, M, v, C', T', ho, hg', hC⟩ := failure_step hg hy hN d hb
    obtain ⟨hM, hMN, hv, hV, _⟩ := valid_exit hN hy d hb hl ho
    rcases h.1.lt_or_eq with hz | hz
    · have hM' := cross_level c d hz ho
      subst M
      have hvn : ¬ IsFusible (Point N v - 1) := by
        cases hg' with
        | leaf _ => omega
        | exit _ _ hn => exact hn
      obtain ⟨e⟩ := geometric_cut hN hv.1 hv.2 hvn
      have hce := cross_block_step hx.1 hv c d h hz hb hl ho e
      have hr := (ih v hV x hx hv).2.2.2 c e hce.1 _ _ _ _ _ _ hf hg'
      omega
    · obtain ⟨a, r, ha⟩ := tail_cons c
      obtain ⟨hxn, hl', M', u, B', S', ho', hf', hB⟩ := failure_step hf hx hN c ha
      obtain ⟨_, _, hu, _, _⟩ := valid_exit hN hx c ha hl' ho'
      obtain ⟨e, hF, _, hdebit⟩ := same_block_outputs hx.1 hy.1 hz h ha hb hl ho' ho
      subst M'
      have hr := (recur ho hMN hV hu hv).2 hF _ _ _ _ _ _ hf' hg'
      omega
  refine ⟨?_, ?_, ?_, blockR⟩
  · intro hxP hf
    suffices h : ∀ f : Flat x y, IsFusible (Point N y) ∧ (FlatStrict x y → Limit (Point N y)) from
      ⟨fun f => (h f).1, fun f => (h f.1).2 f⟩
    intro f
    by_cases hyn : IsFusible (Point N y - 1)
    · have e : Point N y - 1 + 1 = Point N y := by ring
      have hl : Limit (Point N y) := e ▸ add_one_limit hyn
      exact ⟨hl.1, fun _ => hl⟩
    have hxn : ¬ IsFusible (Point N x - 1) := by
      intro h
      have he := translate_point (by omega : 1 ≤ N) x
      exact hyn (translate_point (N := N) (by omega) y ▸
        (hLowD x y hx hy (by rw [← he]; linarith) (he ▸ h)).1 f)
    obtain ⟨c⟩ := geometric_cut hN hx.1 hx.2 hxn
    obtain ⟨d⟩ := geometric_cut hN hy.1 hy.2 hyn
    obtain ⟨h, hs⟩ := flat_to_block hx.1 hy.1 c d f (lowerRank hx hy hxn hyn c d f)
    have hb := blockD hxP hf hxn hyn c d h
    exact ⟨hb.1, fun s => hb.2 (hs (Or.inl s))⟩
  · intro hp hf hxn hyn c d
    exact ⟨fun h => (blockD hp hf hxn hyn c d h).1,
      fun h => (blockD hp hf hxn hyn c d h.1).2 h⟩
  · intro h B C S T l m hf hg
    obtain ⟨c⟩ := geometric_cut hN hx.1 hx.2 (by
      cases hf with
      | leaf _ => omega
      | exit _ _ hn => exact hn)
    obtain ⟨d⟩ := geometric_cut hN hy.1 hy.2 (by
      cases hg with
      | leaf _ => omega
      | exit _ _ hn => exact hn)
    obtain ⟨a, r, ha⟩ := tail_cons c
    obtain ⟨b, s, hb⟩ := tail_cons d
    have hxn := (failure_step hf hx hN c ha).1
    have hyn := (failure_step hg hy hN d hb).1
    exact blockR c d (flat_to_block hx.1 hy.1 c d h (lowerRank hx hy hxn hyn c d h)).1 _ _ _ _ _ _ hf hg

theorem transcript_induction_of_cut_replay (hReplay : CutReplay) : TranscriptInduction := by
  refine ⟨hReplay, ?_⟩
  intro P N hN hP hIH
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hLow : FlatDominanceAt P (N - 1) ∧ FlatRankAt (N - 1) := by
      by_cases h : N - 1 = 1
      · rw [h]; exact flat_one P
      · have hh : (↑(N - 1) : ℚ) < P := by rw [Nat.cast_sub (by omega)]; simp; linarith
        obtain ⟨hd, hr⟩ := ih (N - 1) (by omega) (by omega) hh
        exact ⟨hd.1, hr.1⟩
    have h y := compare_level hIH hN hP hReplay hLow.1 hLow.2 y
    exact ⟨⟨fun x y hx hy => (h y x hx hy).1, fun x y hx hy => (h y x hx hy).2.1⟩,
      ⟨fun x y hx hy => (h y x hx hy).2.2.1, fun x y hx hy => (h y x hx hy).2.2.2⟩⟩

theorem repaired_of_cut_replay (hReplay : CutReplay) : RepairedTheorem6 :=
  repaired_of_transcript_induction (transcript_induction_of_cut_replay hReplay)

#print axioms repaired_of_cut_replay

private theorem integer_grid (n k : ℕ) : Grid (n : ℚ) k :=
  ⟨n * (2 ^ k : ℕ), by push_cast; field_simp⟩

private theorem digit_take {w : Word} (hw : Digits w) (b : ℕ) : Digits (w.take b) :=
  ⟨(List.pairwise_append.mp ((List.take_append_drop b w).symm ▸ hw.1)).1,
    fun i hi => hw.2 i (List.mem_of_mem_take hi)⟩

private def capWord (w : Word) (B k : ℕ) := w.take B ++ [k]

private theorem cap_valid {w : Word} {B k : ℕ} (hw : Digits w)
    (hk : endBit (w.take B) < k) : Valid (capWord w B k) := by
  have ha := digit_take hw B
  refine ⟨⟨List.pairwise_append.mpr ⟨ha.1, by simp, ?_⟩, ?_⟩, by simp [capWord]⟩
  · intro i hi j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact (endBit_bound ha.1 i hi).trans_lt hk
  · intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact ha.2 _ h
    · have e : i = k := by simpa using h
      omega

private theorem cut_before_carry {N w u} (c : Cut N w) (d : Cut N u) (hu : Valid u)
    {e v : Word} (he : value e = value c.pre + bit (hmax c.W))
    (hU : u = e ++ v) (hv : v ≠ []) : e.length ≤ d.pre.length := by
  have hq : Point N u - 1 < c.W := by
    rw [Point, hU, value_append, he, c.prefixValue]
    have hz := Cell.two_gapOf c.W
    unfold Z
    linarith [value_pos hv]
  have hW : d.W < c.W := (cut_bounds hu.1 d).1.trans hq
  have hZ := limit_above_run d.runStart c.runStart hW
  have hval : value e ≤ value d.pre := by
    rw [he, c.prefixValue, d.prefixValue]
    have hz := Cell.two_gapOf c.W
    unfold Z
    linarith
  exact prefix_length_of_value_le hU d.split hval

private theorem end_map_sub {m : Word} (hm : m ≠ []) (s : ℕ) :
    endBit (m.map (· - s)) = endBit m - s := by
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hm, List.getLast?_map]

private theorem end_append_nonempty {a b : Word} (hb : b ≠ []) : endBit (a ++ b) = endBit b := by
  simp [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast hb]

private theorem take_end {w : Word} {B : ℕ} (hB : 0 < B) (hBw : B ≤ w.length) :
    endBit (w.take B) = w[B - 1]?.getD 0 := by
  have he : (w.take B).length = B := by simp [Nat.min_eq_left hBw]
  have hne : w.take B ≠ [] := by intro h; rw [h, List.length_nil] at he; omega
  change (w.take B).getLastD 0 = _
  have hi : (w.take B).length - 1 < w.length := by omega
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem, List.getElem_take]
  have eq := congrArg (fun q : Option ℕ => q.getD 0) (List.getElem?_eq_getElem hi)
  rw [Option.getD_some] at eq
  calc
    _ = w[(w.take B).length - 1]?.getD 0 := eq.symm
    _ = w[B - 1]?.getD 0 := by rw [he]

/-- Keep the failure's decisive prefix, then append one later digit. The edited
    walk reaches exactly the edited level-one leaf, with the accumulated shift. -/
private theorem Failure.cap {N w B S l} (h : Failure N w B S l) (hw : Valid w) :
    (∀ c : Cut N w, 2 ≤ N → c.pre.length < B) ∧
    endBit (w.take B) = l[startBit l]?.getD 0 + S ∧
    ∀ k > endBit (w.take B),
      Walk S (Point N (capWord w B k))
        (Point 1 (capWord l (startBit l + 1) (k - S))) := by
  induction h with
  | @leaf a r hB =>
    refine ⟨fun _ hn => (by omega : False).elim, ?_, ?_⟩
    · rw [take_end (by omega) (by omega)]; simp
    · intro k hk
      simpa using (Walk.refl (Point 1 (capWord (a :: r) (a + 1) k)))
  | @exit N M w u r l t D T c hN hn ht hlong ho hf ih =>
    let s := t - hmax c.W
    obtain ⟨_, _, hu, hU, _⟩ := valid_exit hN hw c ht hlong ho
    obtain ⟨hcut, hpos, hwalk⟩ := ih hu
    obtain ⟨hD, hDu, _, _, _⟩ := hf.trace hu
    have hs : s < r.length := hlong
    have ha : hmax c.W < t := c.tailFine t (by simp [ht])
    obtain ⟨e, he, heu, hcarry⟩ : ∃ e : Word, e.length < D ∧ u = e ++ survivor s r ∧
        ∀ (r' : Word) (w' : Word) (c' : Cut N w'), c'.W = c.W → c'.pre = c.pre →
          BlockOutput c' r' s M (e ++ survivor s r') := by
      rcases ho with ⟨hW, hM, hEq⟩ | ⟨hW, hM, e, hE, hval, hg, hEq⟩
      · refine ⟨[], by simpa, by simpa, ?_⟩
        intro r' w' c' h' hp
        exact Or.inl ⟨h'.trans hW, hM, rfl⟩
      · have hn' : ¬ IsFusible (Point N u - 1) := by
          rw [← hM]
          cases hf with
          | leaf _ => omega
          | exit _ _ hn => exact hn
        obtain ⟨d⟩ := geometric_cut hN hu.1 hu.2 hn'
        have hlt : e.length ≤ d.pre.length := cut_before_carry c d hu hval hEq (by
          apply List.length_pos_iff.mp; simp only [survivor, List.length_map, List.length_drop]; omega)
        have hD' : d.pre.length < D := by subst M; exact hcut d hN
        refine ⟨e, hlt.trans_lt hD', hEq, ?_⟩
        intro r' w' c' h' hp
        exact Or.inr ⟨h' ▸ hW, hM, e, hE, by rwa [h', hp], by rwa [h'], rfl⟩
    let m := (r.drop s).take (D - e.length)
    let n := (r.drop s).drop (D - e.length)
    let f := c.pre ++ t :: r.take s
    have hmLen : m.length = D - e.length := by
      have hh := congrArg List.length heu
      simp only [survivor, List.length_append, List.length_map, List.length_drop] at hh
      simp [m, Nat.min_eq_left (show D - e.length ≤ r.length - s by omega)]
    have hm : m ≠ [] := by intro h; rw [h, List.length_nil] at hmLen; omega
    have hr : r.take s ++ (m ++ n) = r := by
      dsimp [m, n]; rw [List.take_append_drop, List.take_append_drop]
    have hwEq : w = f ++ m ++ n := by
      rw [c.split, ht]; simp only [f, List.append_assoc, List.cons_append, hr]
    have huEq : u = e ++ m.map (· - s) ++ n.map (· - s) := by
      rw [heu]; simp [m, n, survivor, List.append_assoc]
    have hfLen : f.length = c.pre.length + 1 + s := by
      simp [f, Nat.min_eq_left hs.le]; omega
    have hB : w.length - u.length + D = f.length + m.length := by
      have hWlen := congrArg List.length hwEq
      have hUlen := congrArg List.length huEq
      simp only [List.length_append, List.length_map] at hWlen hUlen
      omega
    have hWt : w.take (w.length - u.length + D) = f ++ m := by rw [hB, ← List.length_append, hwEq, List.take_left]
    have hUt : u.take D = e ++ m.map (· - s) := by
      have hh : (e ++ m.map (· - s)).length = D := by simp; omega
      rw [huEq, ← hh, List.take_left]
    have hp : endBit m = endBit (u.take D) + s := by
      have hsmall : s ≤ endBit m := by
        have hi := endBit_mem hm
        change endBit m ∈ (r.drop s).take (D - e.length) at hi
        have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hi)
        have hh := (List.pairwise_cons.mp (ht ▸ ordered_cut_tail hw c)).1 _ hmem
        omega
      rw [hUt, end_append_nonempty (by simpa using hm), end_map_sub hm]
      omega
    have hwp : endBit (w.take (w.length - u.length + D)) = endBit (u.take D) + s := by
      rw [hWt, end_append_nonempty hm, hp]
    refine ⟨?_, by rw [hwp, hpos]; change _ + T + s = _ + (T + s); omega, ?_⟩
    · intro d _
      have hh := congrArg List.length (cut_unique hw.1 c d).2.1
      omega
    · intro k hk
      let r' := r.take s ++ m ++ [k]
      have hw' : capWord w (w.length - u.length + D) k = c.pre ++ t :: r' := by
        simp [capWord, hWt, f, r', List.append_assoc]
      have hv := cap_valid hw.1 hk
      have htail : ∀ i ∈ t :: r', hmax c.W < i := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        have hord : Ordered (c.pre ++ t :: r') := hw' ▸ hv.1.1
        exact ha.trans ((List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 _ hi)
      let c' : Cut N (capWord w (w.length - u.length + D) k) :=
        ⟨c.W, c.pre, t :: r', c.runStart, c.lower, c.upper, hw', c.prefixValue,
         c.prefixGrid, c.last, htail, by simp⟩
      have hl' : s < r'.length := by simp [r', Nat.min_eq_left hs.le]
      have hout := hcarry r' _ c' rfl rfl
      obtain ⟨_, _, _, _, step⟩ := valid_exit hN hv c' rfl hl' hout
      have hedit : e ++ survivor s r' = capWord u D (k - s) := by
        have hh : (r.take s).length = s := by simp [Nat.min_eq_left hs.le]
        have hDrop : r'.drop s = m ++ [k] := by
          dsimp [r']; rw [List.append_assoc]
          calc
            _ = (r.take s ++ (m ++ [k])).drop (r.take s).length :=
              congrArg (fun j => (r.take s ++ (m ++ [k])).drop j) hh.symm
            _ = m ++ [k] := List.drop_left
        simp [survivor, hDrop, capWord, hUt, List.append_assoc]
      have hk' : endBit (u.take D) < k - s := by rw [hwp] at hk; omega
      have step' : Walk s (Point N (capWord w (w.length - u.length + D) k))
          (Point M (capWord u D (k - s))) := hedit ▸ step
      have whole := step'.append (hwalk (k - s) hk')
      have e₁ : s + T = T + (t - hmax c.W) := by dsimp [s]; omega
      have e₂ : k - s - T = k - (T + (t - hmax c.W)) := by dsimp [s]; omega
      simpa only [e₁, e₂] using whole

private theorem leaf_cap_height {l : Word} (hl : Valid l) (hB : startBit l + 2 < l.length)
    {k : ℕ} (hk : endBit (l.take (startBit l + 1)) < k) :
    IsFusible (Point 1 (capWord l (startBit l + 1) k)) ∧
      hmax (Point 1 (capWord l (startBit l + 1) k)) = k := by
  cases l with
  | nil => exact (hl.2 rfl).elim
  | cons a r =>
    change a + 2 < (a :: r).length at hB
    have h := cap_valid hl.1 hk
    change Digits (a :: (r.take a ++ [k])) ∧ _ at h
    have hlen : (a :: (r.take a ++ [k])).length = a + 2 := by
      simp [Nat.min_eq_left (show a ≤ r.length by simp at hB; omega)]
    have hD := level_one_height h.1
    have hf := hD.1.mpr hlen.le
    have hh := hD.2.2 hf
    have hEnd : endBit (a :: (r.take a ++ [k])) = k :=
      (end_append_nonempty (a := a :: r.take a) (b := [k]) (by simp)).trans rfl
    rw [hlen, if_neg (by omega), hEnd] at hh
    change IsFusible (Point 1 (a :: (r.take a ++ [k]))) ∧
      hmax (Point 1 (a :: (r.take a ++ [k]))) = k
    exact ⟨hf, by omega⟩

private theorem bit_not_coarse (p : ℕ) : ¬ Grid (bit (p + 1)) p := by
  intro h
  have ht := gStep (u := (0 : ℚ)) ⟨0, by simp⟩ h (bit_pos (p + 1))
  exact (not_le_of_gt (bit_lt (show p < p + 1 by omega))) (by simpa using ht)

theorem cut_replay : CutReplay := by
  intro P N hN hP hIH w hw hnf c B S l hfail
  obtain ⟨hB, hBw, hl, _, hbudget⟩ := hfail.trace hw
  obtain ⟨_, hpos, hwalk⟩ := hfail.cap hw
  let e := w.take B
  let p := endBit e
  let Y := (N : ℚ) - value e
  let W := Y - bit p
  let z := Point (N - 1) (capWord w B (p + 1))
  have he := digit_take hw.1 B
  have ee : e.length = B := by simp [e, Nat.min_eq_left hBw.le]
  have hne : e ≠ [] := by intro h; rw [h, List.length_nil] at ee; omega
  have hp : 0 < p := he.2 _ (endBit_mem hne)
  have hn := translate_point (N := N) (by omega)
  have hz : z = Y - bit (p + 1) := by
    change Point (N - 1) (capWord w B (p + 1)) = _
    rw [← hn]
    simp [Y, e, Point, capWord]; ring
  have hvalid := cap_valid hw.1 (B := B) (k := p + 1) (by change p < p + 1; omega)
  have hzP : z < P := by
    have hlt := (point_bounds (N := N - 1) hvalid).2
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hlt
    change z < (N : ℚ) - 1 + 1 at hlt
    linarith
  have hk : endBit (l.take (startBit l + 1)) < p + 1 - S := by
    have h := take_end (w := l) (B := startBit l + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    change p = _ at hpos
    omega
  obtain ⟨hlF, hhl⟩ := leaf_cap_height hl hbudget hk
  have walk := hwalk (p + 1) (by change p < p + 1; omega)
  have zF : IsFusible z := walk.inverse hlF
  have hZheight : hmax z = p + 1 := by
    have hh := (walk.forward hIH hzP zF).2.1
    change hmax z = _ at hh
    rw [hhl] at hh
    change p = _ at hpos
    omega
  have hYgrid : Grid Y p := gSub (integer_grid N p) (value_grid (endBit_bound he.1))
  have hzpos : 1 < z := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N - 1 by omega))
    (point_bounds (N := N - 1) hvalid).1
  have hsucc : IsSucc z := by
    by_contra! hs
    obtain ⟨j, hj, hg⟩ := limit_grid z zF (leftLim_of_lim zF (by linarith) hs)
    rw [hZheight] at hj
    have ht := gSub hYgrid (gUp hg (by omega : j ≤ p))
    have hEq : Y - z = bit (p + 1) := by linarith [hz]
    exact bit_not_coarse p (hEq ▸ ht)
  obtain ⟨v, hv, hvz⟩ := hsucc
  have hhv := hmax_succ hv
  change hmax (v + gapOf v) = hmax v + 1 at hhv
  rw [← hvz, hZheight] at hhv
  have hvEq : v = W := by
    have h : gapOf v = bit (p + 1) := by unfold gapOf; rw [show hmax v = p by omega]
    rw [h, hz] at hvz
    dsimp [W]; linarith [bit_succ p]
  have hWheight : hmax W = p := by rw [← hvEq]; omega
  have hWgrid : Grid W (p - 1) := by
    have hE : e.dropLast ++ [p] = e := by
      simpa [p, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using List.dropLast_append_getLast hne
    have hsmall : ∀ i ∈ e.dropLast, i ≤ p - 1 := by
      have ho : Ordered (e.dropLast ++ [p]) := hE.symm ▸ he.1
      intro i hi
      have hh := (List.pairwise_append.mp ho).2.2 i hi p (by simp)
      omega
    have heq : W = (N : ℚ) - value e.dropLast - bit (p - 1) := by
      dsimp only [W, Y]
      conv_lhs => rw [← hE, value_append, value_cons, value_nil]
      have hh := bit_succ (p - 1)
      rw [Nat.sub_add_cancel hp] at hh
      linarith
    rw [heq]
    exact gSub (gSub (integer_grid N _) (value_grid hsmall)) (gPow _ _ le_rfl)
  have hWF : IsFusible W := hvEq ▸ hv
  have hWZ : Z W = Y := by
    unfold Z
    rw [Cell.two_gapOf, hWheight]
    dsimp [W]; ring
  have hWL : Limit W := by
    have hsmall : bit (p + 1) ≤ 1 := by simpa using (bit_le (Nat.zero_le (p + 1)))
    refine ⟨hWF, ?_, RunLow32.not_succ_of_grid (q := p - 1) (by omega) hWgrid⟩
    dsimp [W]; linarith [hz, bit_succ p]
  have hword : e ++ w.drop B = w := List.take_append_drop B w
  have ho : Ordered (e ++ w.drop B) := hword.symm ▸ hw.1.1
  have htail : ∀ i ∈ w.drop B, p < i := fun i hi =>
    (List.pairwise_append.mp ho).2.2 p (endBit_mem hne) i hi
  have hvlt := value_lt (List.pairwise_append.mp ho).2.1 htail
  have hvpos : 0 < value (w.drop B) := value_pos (List.length_pos_iff.mp (by simp; omega))
  have hval := congrArg value hword
  rw [value_append] at hval
  have hsame : c.W = W := by
    have hc := cut_bounds hw.1 c
    refine run_end_eq c.runStart hWL hc.1.le hc.2 ?_ ?_
    · unfold Point; dsimp [W, Y]; linarith
    · rw [hWZ]; unfold Point; dsimp [Y]; linarith
  have hpre : c.pre = e := by
    apply value_injective (List.pairwise_append.mp (c.split ▸ hw.1.1)).1 he.1
    rw [c.prefixValue, hsame, hWZ]
    dsimp [Y]; ring
  rw [hpre]
  exact ⟨ee, hpos⟩

theorem transcript_induction : TranscriptInduction := transcript_induction_of_cut_replay cut_replay

theorem repaired_theorem6 : RepairedTheorem6 := repaired_of_transcript_induction transcript_induction

#print axioms cut_replay
#print axioms transcript_induction
#print axioms repaired_theorem6

end
end FusibleNumber.Theorem6
