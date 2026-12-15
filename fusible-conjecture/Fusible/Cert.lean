module

public import Fusible.Lemma3

@[expose] public section

/-! # Word facts and the final strict certificate -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords

/-! ## Shifts by one position -/

theorem value_map_succ (w : Word) : value (w.map (· + 1)) = value w / 2 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, value_cons, ih, bit_succ]; ring

theorem ordered_map_succ {w : Word} (hw : Ordered w) : Ordered (w.map (· + 1)) := by
  unfold Ordered; rw [List.pairwise_map]; exact hw.imp (fun h => by omega)

theorem g_map_succ {w : Word} {i : ℕ} (h : i < w.length) : g (w.map (· + 1)) i = g w i + 1 := by
  simp [g, List.getElem?_map, List.getElem?_eq_getElem h]

theorem g_drop (w : Word) (n i : ℕ) : g (w.drop n) i = g w (n + i) := by
  simp [g, List.getElem?_drop]

theorem g_take {w : Word} {n i : ℕ} (h : i < n) : g (w.take n) i = g w i := by
  simp only [g, List.getElem?_take]; rw [if_pos h]

theorem headD_drop (w : Word) (n : ℕ) : startBit (w.drop n) = g w n := by
  induction w generalizing n with
  | nil => simp [startBit, g]
  | cons a w ih =>
    cases n with
    | zero => simp [startBit, g]
    | succ n => simp only [List.drop_succ_cons]; rw [ih]; simp [g]

theorem value_take_drop (w : Word) (n : ℕ) : value w = value (w.take n) + value (w.drop n) := by
  rw [← value_append, List.take_append_drop]

theorem cnt_zero_pos {w : Word} (h : ∀ i ∈ w, 0 < i) : cnt w 0 = 0 :=
  cnt_none (fun i hi => h i hi)

theorem ordered_take {w : Word} (hw : Ordered w) (n : ℕ) : Ordered (w.take n) :=
  hw.sublist (List.take_sublist n w)

theorem ordered_drop {w : Word} (hw : Ordered w) (n : ℕ) : Ordered (w.drop n) :=
  hw.sublist (List.drop_sublist n w)

theorem cnt_eq_of_between {w : Word} (hw : Ordered w) {i T : ℕ} (hi : i < w.length)
    (h1 : g w i ≤ T) (h2 : i + 1 < w.length → T < g w (i + 1)) : cnt w T = i + 1 := by
  have a := idx_le_cnt hw hi h1
  rcases Nat.lt_or_ge (i + 1) w.length with h | h
  · have b := cnt_le_idx hw h (h2 h); omega
  · have := cnt_le_length w T; omega

/-! ## Value facts -/

theorem mem_le_value {w : Word} {i : ℕ} (h : i ∈ w) : bit i ≤ value w := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [value_cons]
    rcases List.mem_cons.mp h with rfl | h
    · linarith [value_nonneg w]
    · linarith [ih h, bit_pos a]

theorem two_bit {a : ℕ} (h : 1 ≤ a) : 2 * bit a = bit (a - 1) := by
  have := bit_succ (a - 1); rw [show a - 1 + 1 = a by omega] at this; linarith

theorem value_add_bit_le {w : Word} (hw : Ordered w) {q h : ℕ} (hqh : q ≤ h)
    (hi : ∀ i ∈ w, q < i ∧ i ≤ h) : value w + bit h ≤ bit q := by
  induction w generalizing q with
  | nil => simpa using bit_le hqh
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    have h0 := hi a (by simp)
    have := ih hw' (q := a) h0.2 (fun j hj => ⟨ha j hj, (hi j (by simp [hj])).2⟩)
    rw [value_cons]
    have e := two_bit (a := a) (by omega)
    have := bit_le (show q ≤ a - 1 by omega)
    linarith

/-- Prefix determination: a value in `[value Q, value Q + bit h)` starts with `Q`. -/
theorem prefix_of_value {Q D : Word} (hQ : Ordered Q) (hD : Ordered D) {h : ℕ}
    (hh : ∀ i ∈ Q, i ≤ h) (h1 : value Q ≤ value D) (h2 : value D < value Q + bit h) :
    ∃ D', D = Q ++ D' ∧ ∀ i ∈ D', h < i := by
  induction Q generalizing D with
  | nil =>
    refine ⟨D, rfl, fun i hi => ?_⟩
    by_contra! hc
    have := mem_le_value hi
    have := bit_le hc
    rw [value_nil, zero_add] at h2; linarith
  | cons q Q ih =>
    obtain ⟨hq, hQ'⟩ := List.pairwise_cons.mp hQ
    cases D with
    | nil =>
      simp only [value_cons, value_nil] at h1
      linarith [bit_pos q, value_nonneg Q]
    | cons d D =>
      obtain ⟨hd, hD'⟩ := List.pairwise_cons.mp hD
      have hqh := hh q (by simp)
      have hQb := value_add_bit_le hQ' hqh (fun j hj => ⟨hq j hj, hh j (by simp [hj])⟩)
      have hDb := head_bounds hD
      have hQh := head_bounds hQ
      have hdq : d = q := by
        rcases lt_trichotomy d q with hlt | heq | hgt
        · exfalso
          have := bit_le (show d ≤ q - 1 by omega)
          have e := two_bit (a := q) (by omega)
          rw [value_cons, value_cons] at h2
          linarith [value_nonneg D]
        · exact heq
        · exfalso
          have := bit_le (show q ≤ d - 1 by omega)
          have e := two_bit (a := d) (by omega)
          linarith
      subst hdq
      rw [value_cons, value_cons] at h1 h2
      obtain ⟨D', hD'eq, hD'h⟩ := ih hQ' hD' (fun j hj => hh j (by simp [hj])) (by linarith)
        (by linarith)
      exact ⟨D', by rw [hD'eq]; rfl, hD'h⟩

theorem value_ge_largest {w : Word} (hw : Ordered w) {p : ℕ} (hi : ∀ i ∈ w, 0 < i ∧ i ≤ p) :
    bit (p - w.length) ≤ value w + bit p := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    have h0 := hi a (by simp)
    have := ih hw' (fun j hj => ⟨by have := ha j hj; omega, (hi j (by simp [hj])).2⟩)
    have hl := length_le_interval hw' (q := a) (h := p) (fun j hj => ⟨ha j hj, (hi j (by simp [hj])).2⟩)
    rw [value_cons, List.length_cons]
    have e := two_bit (a := p - w.length) (by omega)
    rw [show p - w.length - 1 = p - (w.length + 1) by omega] at e
    have := bit_le (show a ≤ p - w.length by omega)
    linarith

def low : Word → ℕ → Word
  | [], _ => []
  | i :: w, T => if i ≤ T then i :: low w T else low w T

theorem low_spec {w : Word} (hw : Ordered w) (T : ℕ) :
    Ordered (low w T) ∧ (∀ i ∈ low w T, i ≤ T ∧ i ∈ w) ∧ (low w T).length = cnt w T ∧
      value w = value (low w T) + value (fine w T) := by
  induction w with
  | nil => simp [low, fine, Ordered]
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
    obtain ⟨ho, hm, hl, hv⟩ := ih hw'
    by_cases h : i ≤ T
    · simp only [low, fine, if_pos h, if_neg (show ¬ T < i by omega), cnt_cons, value_cons,
        List.length_cons]
      refine ⟨List.pairwise_cons.mpr ⟨fun j hj => hi j (hm j hj).2, ho⟩, ?_, by omega, by
        rw [hv]; ring⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨h, by simp⟩
      · exact ⟨(hm j hj).1, by simp [(hm j hj).2]⟩
    · simp only [low, fine, if_neg h, if_pos (show T < i by omega), cnt_cons, value_cons]
      refine ⟨ho, fun j hj => ⟨(hm j hj).1, by simp [(hm j hj).2]⟩, by omega, by rw [hv]; ring⟩

/-- A word with at least `c` positions `≤ p` and one more beyond `p` outweighs the run
    of the `c` finest positions up to `p`. -/
theorem value_gt_of_cnt {w : Word} (hw : Ordered w) (hpos : ∀ i ∈ w, 0 < i) {p c : ℕ}
    (hc : c ≤ cnt w p) (hlong : cnt w p < w.length) : bit (p - c) - bit p < value w := by
  obtain ⟨ho, hm, hl, hv⟩ := low_spec hw p
  have h1 := value_ge_largest ho (fun i hi => ⟨hpos i (hm i hi).2, (hm i hi).1⟩)
  have h2 := bit_le (show p - (low w p).length ≤ p - c by omega)
  have hf : fine w p ≠ [] := by
    intro he; have := cnt_add_fine w p; rw [he] at this; simp at this; omega
  have h3 := value_pos hf
  linarith

/-- The first index where two prefixes of equal length differ. -/
theorem first_diff : ∀ (x y : Word), Ordered x → Ordered y → x.length = y.length →
    value y < value x → ∃ j, j < x.length ∧ x.take j = y.take j ∧ g x j < g y j := by
  intro x
  induction x with
  | nil => intro y _ _ hl hv; cases y with
    | nil => simp at hv
    | cons _ _ => simp at hl
  | cons a x ih =>
    intro y hx hy hl hv
    cases y with
    | nil => simp at hl
    | cons b y =>
      have ha := head_bounds hx
      have hb := head_bounds hy
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact ⟨0, by simp, by simp, by simpa [g] using hab⟩
      · rw [value_cons, value_cons] at hv
        obtain ⟨j, hj, ht, hg⟩ := ih y (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
          (by simpa using hl) (by linarith)
        exact ⟨j + 1, by simp; omega, by simp [ht], by simpa [g] using hg⟩
      · exfalso
        have := bit_le (show b ≤ a - 1 by omega)
        have e := two_bit (a := a) (by omega)
        linarith

/-! ## Lemma 2(1), count form -/

theorem pos_of_valid {w : Word} (hw : Digits w) : ∀ i ∈ w, 0 < i := hw.2

theorem add_count {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (pS : ∀ i ∈ S, 0 < i) (pA : ∀ i ∈ A, 0 < i) (pD : ∀ i ∈ D, 0 < i)
    (hv : value S = value A + value D) (T : ℕ) : cnt S T ≤ cnt A T + D.length := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [cnt_zero_pos pS]; omega
  have hb := block_ineq hS hA hD hv hT
  rw [cnt_zero_pos pS, cnt_zero_pos pA, cnt_zero_pos pD] at hb
  obtain ⟨-, c1, c2⟩ := carry_spec hS hA hD hv T
  have := cnt_le_length D T
  rcases Nat.lt_or_ge (carry S A D T) 1 with h | h
  · omega
  · have := (c2 (by omega)).2; omega

/-! ## The strict certificate at level two -/

theorem drop_of_cut {N : ℕ} {X : Word} (c : Cut N X) : X.drop c.pre.length = c.tail :=
  (congrArg (List.drop c.pre.length) c.split).trans List.drop_left

/-- Flat dominance by a fusible source below `P`, made strict by a length drop or by a rise at
    an index at most one past the cut prefix, forces a limit (repaired Theorem 6 I2). -/
theorem cert_limit {P : ℚ} (hP : (2 : ℚ) < P) (ih : IH P) {X Y : Word} (hX : Valid X)
    (hY : Valid Y) (hXf : IsFusible (Point 2 X)) (hXP : Point 2 X < P) (hflat : Flat X Y)
    {h : ℕ} (hXh : X.head? = some h) (hYh : Y.head? = some h)
    (strict : Y.length < X.length ∨ ∃ i, i ≤ h + 1 ∧ i < Y.length ∧ g X i < g Y i) :
    Limit (Point 2 Y) := by
  obtain ⟨-, flatBlock, dom, -⟩ := repaired_theorem6.2.2 P 2 (by decide) (by exact_mod_cast hP) ih
  rcases strict with hl | ⟨i, hi, hiY, hlt⟩
  · exact (dom.1 X Y hX hY hXP hXf).2 ⟨hflat, Or.inl hl⟩
  by_cases hYt : IsFusible (Point 2 Y - 1)
  · exact limit_of_fusible_pred hYt
  by_cases hXt : IsFusible (Point 2 X - 1)
  · exfalso; apply hYt
    rw [sub_one_point] at hXt ⊢
    cases X with
    | nil => exact (hX.2 rfl).elim
    | cons a xs =>
      cases Y with
      | nil => exact (hY.2 rfl).elim
      | cons b ys => exact (level_one_dominance hX.1 hY.1 hflat).1 hXt
  obtain ⟨c⟩ := geometric_cut (N := 2) (by decide) hX.1 hX.2 hXt
  obtain ⟨d⟩ := geometric_cut (N := 2) (by decide) hY.1 hY.2 hYt
  have hc : c.pre.length = h + 1 := by
    cases X with
    | nil => exact (hX.2 rfl).elim
    | cons a xs => simp at hXh; subst hXh; exact cut_len_two hP ih hX hXt c
  have hd : d.pre.length = h + 1 := by
    cases Y with
    | nil => exact (hY.2 rfl).elim
    | cons a ys => simp at hYh; subst hYh; exact cut_len_two hP ih hY hYt d
  have hw := flatBlock X Y hX hY hXt hYt c d hflat
  have hs : BlockStrict c d := by
    rcases Nat.lt_or_ge i (h + 1) with hih | hih
    · exact hw.2 (Or.inr ⟨i, by rw [hc, hd]; simpa using hih, hlt⟩)
    · have hieq : i = h + 1 := by omega
      subst hieq
      refine ⟨hw.1, Or.inr ⟨hw.1.2, Or.inr ?_⟩⟩
      rw [← drop_of_cut c, ← drop_of_cut d, hc, hd, headD_drop, headD_drop]
      exact hlt
  exact (dom.2 X Y hX hY hXP hXf hXt hYt c d).2 hs

/-! ## More counting helpers -/

theorem g_map_sub (l : Word) (τ i : ℕ) : g (l.map (· - τ)) i = g l i - τ := by
  simp only [g, List.getElem?_map]
  cases l[i]? <;> simp

theorem startBit_eq_g (w : Word) : startBit w = g w 0 := by
  cases w <;> simp [startBit, g]

theorem top_block {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (pS : ∀ i ∈ S, 0 < i) (pA : ∀ i ∈ A, 0 < i) (pD : ∀ i ∈ D, 0 < i)
    (hv : value S = value A + value D) (T : ℕ) :
    cnt S T ≤ cnt A T + cnt D T + carry S A D T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [cnt_zero_pos pS]; omega
  have hb := block_ineq hS hA hD hv hT
  rw [cnt_zero_pos pS, cnt_zero_pos pA, cnt_zero_pos pD] at hb
  omega

theorem block_to_top {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (hv : value S = value A + value D) (T0 : ℕ) :
    S.length + 2 * carry S A D T0 + cnt A T0 + cnt D T0 ≤ A.length + D.length + cnt S T0 := by
  set M := T0 + 1 + S.sum + A.sum + D.sum with hM
  have hb := block_ineq hS hA hD hv (show T0 < M by omega)
  have eS := cnt_all (w := S) (T := M) (fun i hi => by have := List.le_sum_of_mem hi; omega)
  have eA := cnt_all (w := A) (T := M) (fun i hi => by have := List.le_sum_of_mem hi; omega)
  have eD := cnt_all (w := D) (T := M) (fun i hi => by have := List.le_sum_of_mem hi; omega)
  obtain ⟨-, c1, c2⟩ := carry_spec hS hA hD hv M
  have c0 : carry S A D M = 0 := by
    by_contra h
    have := (c2 (by omega)).1; omega
  omega

theorem carry_one_le {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (hv : value S = value A + value D) (T : ℕ) :
    carry S A D T ≤ 1 ∧ (carry S A D T = 1 → cnt A T < A.length ∧ cnt D T < D.length) :=
  (carry_spec hS hA hD hv T).2

theorem long_word {w : Word} {k : ℕ} (hv : Valid w) (hh : w.head? = some k)
    (hf : ¬ IsFusible (Point 2 w - 1)) : k + 2 < w.length := valid_long hv hh hf

/-! ## List position helpers -/

theorem take_succ_g {w : Word} {n : ℕ} (h : n < w.length) : w.take (n + 1) = w.take n ++ [g w n] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; simp [g, List.getElem?_eq_getElem h]

theorem take_lt {w : Word} (hw : Ordered w) {n : ℕ} (h : n < w.length) :
    ∀ i ∈ w.take n, i < g w n := by
  induction w generalizing n with
  | nil => simp at h
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    intro i hi
    cases n with
    | zero => simp at hi
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons] at hi
      have hn : n < w.length := by simp at h; omega
      have hg : g (a :: w) (n + 1) = g w n := by simp [g]
      rw [hg]
      rcases hi with rfl | hi
      · exact ha _ (by simpa [g, List.getElem?_eq_getElem hn] using List.getElem_mem hn)
      · exact ih hw' hn i hi

theorem drop_ge {w : Word} (hw : Ordered w) {n : ℕ} (h : n < w.length) :
    ∀ i ∈ w.drop n, g w n ≤ i := by
  induction w generalizing n with
  | nil => simp at h
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    intro i hi
    cases n with
    | zero =>
      simp only [List.drop_zero, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [g]
      · simp [g]; exact (ha i hi).le
    | succ n =>
      simp only [List.drop_succ_cons] at hi
      have hn : n < w.length := by simp at h; omega
      have hg : g (a :: w) (n + 1) = g w n := by simp [g]
      rw [hg]; exact ih hw' hn i hi

theorem g_mono {w : Word} (hw : Ordered w) {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    g w i ≤ g w j := by
  have := get_spacing hw i (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at this; omega

theorem drop_eq_singleton {w : Word} {n : ℕ} (h : w.length = n + 1) : w.drop n = [g w n] := by
  have hl : (w.drop n).length = 1 := by simp; omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  have := headD_drop w n
  rw [hx] at this ⊢
  simp [startBit] at this
  rw [this]

theorem head_g {w : Word} {k : ℕ} (h : w.head? = some k) : g w 0 = k := head_get h

end FusibleNumber.Theorem6
