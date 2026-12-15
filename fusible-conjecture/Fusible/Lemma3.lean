module

public import Fusible.Count

@[expose] public section

/-! # Lemma 3(1)-(2) at level two

A walk of block exits from a level-two word `U` keeps the shape
`Y.drop m = (U.drop (m + δ)).map (· - τ)` (Lemma 3(1): `δ = T_tot + C_sum`, `τ = T_tot`).
`phaseA` stops at the first carry that lowers the lead `k` to `k-1` (Lemma 3(2) bounds);
`phaseB` stops at the first carry that reaches a protected index `j`.
Each exit is the repaired Theorem 6 block exit (`exact_exit`) with carry destination `x-1`. -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords

abbrev g (w : Word) (i : ℕ) : ℕ := w[i]?.getD 0

/-! ## Runs of consecutive positions -/

def run : ℕ → ℕ → Word
  | _, 0 => []
  | x, n + 1 => x :: run (x + 1) n

theorem run_length (x n : ℕ) : (run x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [run, ih]

theorem mem_run {x n i : ℕ} : i ∈ run x n ↔ x ≤ i ∧ i < x + n := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => simp only [run, List.mem_cons, ih]; omega

theorem run_ordered (x n : ℕ) : Ordered (run x n) := by
  induction n generalizing x with
  | zero => simp [run, Ordered]
  | succ n ih =>
    exact List.pairwise_cons.mpr ⟨fun j hj => by have := mem_run.mp hj; omega, ih (x + 1)⟩

theorem run_get {x n i : ℕ} (h : i < n) : g (run x n) i = x + i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [run, g]
    | succ i =>
      have := ih (x := x + 1) (i := i) (by omega)
      simp only [g, run, List.getElem?_cons_succ] at this ⊢
      rw [this]; omega

theorem run_value {x n : ℕ} (hx : 1 ≤ x) (hn : 1 ≤ n) :
    value (run x n) + bit (x + n - 1) = bit (x - 1) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have hb := bit_succ (x - 1)
    rw [show x - 1 + 1 = x by omega] at hb
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · show value [x] + bit (x + (0 + 1) - 1) = bit (x - 1)
      rw [show x + (0 + 1) - 1 = x by omega, value_cons, value_nil]; linarith
    · show value (x :: run (x + 1) n) + _ = _
      have h := ih (x := x + 1) (by omega) hn'
      rw [show x + 1 + n - 1 = x + (n + 1) - 1 by omega, show x + 1 - 1 = x by omega] at h
      rw [value_cons]; linarith

theorem get_append_left {a b : Word} {i : ℕ} (h : i < a.length) : g (a ++ b) i = g a i := by
  simp only [g, List.getElem?_append_left h]

theorem get_append_right {a b : Word} {i : ℕ} (h : a.length ≤ i) :
    g (a ++ b) i = g b (i - a.length) := by
  simp only [g, List.getElem?_append_right h]

theorem get_spacing {w : Word} (hw : Ordered w) (i d : ℕ) (h : i + d < w.length) :
    g w i + d ≤ g w (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ : i + d < w.length := by omega
    have hlt : g w (i + d) < g w (i + (d + 1)) := by
      simp only [g, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h, Option.getD_some]
      exact hw.rel_get_of_lt (a := ⟨i + d, h₁⟩) (b := ⟨i + (d + 1), h⟩) (by
        change i + d < i + (d + 1); omega)
    have := ih h₁
    omega

theorem endBit_get (w : Word) : endBit w = g w (w.length - 1) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => simp [endBit, g]
    | cons b w =>
      have e : endBit (a :: b :: w) = endBit (b :: w) := by simp [endBit]
      rw [e, ih]
      simp [g]

/-- Every nonempty ordered word ends in a maximal run of consecutive positions. -/
theorem run_decomp : ∀ w : Word, Ordered w → w ≠ [] →
    ∃ a x n, w = a ++ run x n ∧ 1 ≤ n ∧ ∀ y ∈ a, y + 1 < x := by
  intro w
  induction w with
  | nil => intro _ h; exact (h rfl).elim
  | cons y w ih =>
    intro ho _
    obtain ⟨hy, hw⟩ := List.pairwise_cons.mp ho
    by_cases hne : w = []
    · subst hne; exact ⟨[], y, 1, rfl, le_rfl, by simp⟩
    obtain ⟨a, x, n, hw', hn, hax⟩ := ih hw hne
    have hxw : x ∈ w := by rw [hw']; simp [mem_run]; omega
    have hyx := hy x hxw
    by_cases hc : a = [] ∧ y + 1 = x
    · refine ⟨[], y, n + 1, ?_, by omega, by simp⟩
      rw [hw', hc.1, ← hc.2]; rfl
    · refine ⟨y :: a, x, n, by rw [hw']; rfl, hn, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · cases ha : a with
        | nil => simp [ha] at hc; omega
        | cons a0 as =>
          have h0 : a0 ∈ w := by rw [hw', ha]; simp
          have := hy a0 h0
          have := hax a0 (by simp [ha])
          omega
      · exact hax z hz

theorem carried_eq {a e : Word} {x n : ℕ} (hn : 1 ≤ n) (ha : Ordered a)
    (hax : ∀ y ∈ a, y + 1 < x) (hx : 1 ≤ x) (he : Ordered e)
    (hv : value e = value (a ++ run x n) + bit (x + n - 1)) : e = a ++ [x - 1] := by
  apply value_injective he
  · refine List.pairwise_append.mpr ⟨ha, by simp, fun y hy z hz => ?_⟩
    simp at hz; subst hz; have := hax y hy; omega
  · rw [hv, value_append, value_append, add_assoc, run_value hx hn]
    simp [value_cons, value_nil]

/-! ## One block exit at level two -/

theorem sub_one_point (w : Word) : Point 2 w - 1 = Point 1 w := by
  norm_num [Point]; ring

theorem cut_len_two {P : ℚ} {k : ℕ} {r : Word} (hp : (2 : ℚ) < P)
    (ih : IH P) (hw : Valid (k :: r)) (hn : ¬ IsFusible (Point 2 (k :: r) - 1))
    (c : Cut 2 (k :: r)) : c.pre.length = k + 1 := by
  have hf : k + 2 < (k :: r).length := by
    by_contra! h
    exact hn (by rw [sub_one_point]; exact (level_one hw.1).1.mpr h)
  exact (repaired_theorem6.2.1 P 2 (by decide) (by exact_mod_cast hp) ih _ hw hn c
    (k + 1) 0 (k :: r) (Failure.leaf hf)).1

theorem length_le_interval {w : Word} (hw : Ordered w) {q h : ℕ}
    (hi : ∀ i ∈ w, q < i ∧ i ≤ h) : w.length ≤ h - q := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    have h0 := hi a (by simp)
    have := ih hw' (q := a) (fun j hj => ⟨ha j hj, (hi j (by simp [hj])).2⟩)
    simp only [List.length_cons]; omega

theorem limit_of_fusible_pred {Y : Word} (hf : IsFusible (Point 2 Y - 1)) : Limit (Point 2 Y) := by
  have := add_one_limit hf
  rwa [show Point 2 Y - 1 + 1 = Point 2 Y by ring] at this

/-- One exit of a level-two word with lead `k ≥ 2`: either the walk reaches a limit, or the cut
    prefix is `a ++ run x n`, the carry lands at `x-1`, and the exit word is explicit. -/
theorem exit_step {P : ℚ} (hP : (2 : ℚ) < P) (ih : IH P) {k : ℕ} {Y : Word} (hY : Valid Y)
    (hk : 2 ≤ k) (hh : Y.head? = some k) :
    Limit (Point 2 Y) ∨ ∃ a x n t r, Y = a ++ run x n ++ t :: r ∧ a.length + n = k + 1 ∧
      1 ≤ n ∧ (∀ y ∈ a, y + 1 < x) ∧ x + n ≤ t ∧ t + 1 - (x + n) < r.length ∧
      Valid (a ++ [x - 1] ++ survivor (t + 1 - (x + n)) r) ∧
      Walk (t + 1 - (x + n)) (Point 2 Y) (Point 2 (a ++ [x - 1] ++ survivor (t + 1 - (x + n)) r)) := by
  by_cases hf : IsFusible (Point 2 Y - 1)
  · exact Or.inl (limit_of_fusible_pred hf)
  obtain ⟨c⟩ := geometric_cut (N := 2) (by decide) hY.1 hY.2 hf
  obtain ⟨Yr, rfl⟩ : ∃ Yr, Y = k :: Yr := by
    cases Y with
    | nil => simp at hh
    | cons y Yr => simp at hh; exact ⟨Yr, by rw [hh]⟩
  have hlen := cut_len_two hP ih hY hf c
  have hsplit : Ordered (c.pre ++ c.tail) := c.split ▸ hY.1.1
  have hpo : Ordered c.pre := (List.pairwise_append.mp hsplit).1
  have ho : Ordered c.tail := (List.pairwise_append.mp hsplit).2.1
  obtain ⟨t, r, ht⟩ : ∃ t r, c.tail = t :: r := by
    cases h : c.tail with
    | nil => exact (c.tailNonempty h).elim
    | cons t r => exact ⟨t, r, rfl⟩
  have hr : r ≠ [] := by
    have h := cut_tail_two c hf
    rw [ht, List.length_cons] at h
    exact List.length_pos_iff.mp (by omega)
  by_cases hs : r.length ≤ t - hmax c.W
  · obtain ⟨q, hq, -, hL⟩ := block_stops c ht ho hr hs
    exact Or.inl (hq.inverse_limit hL)
  push_neg at hs
  obtain ⟨M, u, -, -, hu, -, hout, hwalk⟩ := exact_exit (N := 2) (by decide) hY.1 c ht hs
  have hpne : c.pre ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨a, x, n, hpre, hn, hax⟩ := run_decomp c.pre hpo hpne
  have hplen : c.pre.length = a.length + n := by rw [hpre, List.length_append, run_length]
  have hpW : hmax c.W = x + n - 1 := by
    rw [← c.last, endBit_get, hpre, List.length_append, run_length,
      get_append_right (by omega), run_get (by omega)]
    omega
  have hdig : ∀ i ∈ c.pre, 0 < i := fun i hi => hY.1.2 i (by rw [c.split]; simp [hi])
  have hx1 : 1 ≤ x := by
    have := hdig x (by rw [hpre]; simp [mem_run]; omega); omega
  have htW := c.tailFine t (by simp [ht])
  rcases hout with ⟨hW, -, -⟩ | ⟨-, hM, e, he, hev, -, hu'⟩
  · exfalso
    have hW1 : c.W = 1 := by rw [hW]; norm_num
    have hgrid := c.prefixGrid
    rw [hW1, R2.hmax_one_eq] at hgrid
    have := length_le_interval hpo (q := 0) (h := 2) (fun i hi => ⟨hdig i hi, hgrid i hi⟩)
    omega
  subst hM
  have heq : e = a ++ [x - 1] := carried_eq hn (List.pairwise_append.mp (hpre ▸ hpo)).1 hax hx1 he.1
    (by rw [hev, hpre, hpW])
  rw [heq] at hu'
  subst hu'
  right
  have hs' : t - hmax c.W = t + 1 - (x + n) := by omega
  rw [hs'] at hwalk hs hu
  refine ⟨a, x, n, t, r, ?_, by omega, hn, hax, by omega, hs, hu, hwalk⟩
  rw [c.split, hpre, ht]

/-- Lemma 3(1) for one exit: the surviving positions are original positions, shifted. -/
theorem rel_step {U Y pre r : Word} {t δ τ m s : ℕ}
    (hY : Y = pre ++ t :: r) (hm : m ≤ pre.length + 1)
    (hrel : Y.drop m = (U.drop (m + δ)).map (· - τ)) :
    survivor s r = (U.drop (pre.length + 1 + s + δ)).map (· - (τ + s)) := by
  have hr : r = Y.drop (pre.length + 1) := by
    rw [hY]
    rw [show pre.length + 1 = (pre ++ [t]).length by simp]
    rw [show pre ++ t :: r = (pre ++ [t]) ++ r by simp, List.drop_left]
  have h1 : r.drop s = (Y.drop m).drop (pre.length + 1 + s - m) := by
    rw [hr, List.drop_drop, List.drop_drop]; congr 1; omega
  unfold survivor
  rw [h1, hrel, ← List.map_drop, List.drop_drop, List.map_map]
  have e : m + δ + (pre.length + 1 + s - m) = pre.length + 1 + s + δ := by omega
  rw [e]
  congr 1
  funext z
  simp only [Function.comp, Nat.sub_sub]

theorem head_of_append {a b : Word} {k : ℕ} (ha : a ≠ []) (h : (a ++ b).head? = some k) :
    a.head? = some k := by
  cases a with
  | nil => exact (ha rfl).elim
  | cons y a => simpa using h

theorem valid_long {Y : Word} {k : ℕ} (hv : Valid Y) (hh : Y.head? = some k)
    (hf : ¬ IsFusible (Point 2 Y - 1)) : k + 2 < Y.length := by
  cases Y with
  | nil => simp at hh
  | cons y Y =>
    simp at hh; subst hh
    by_contra! h
    exact hf (by rw [sub_one_point]; exact (level_one hv.1).1.mpr h)

theorem head_get {Y : Word} {k : ℕ} (hh : Y.head? = some k) : g Y 0 = k := by
  cases Y with
  | nil => simp at hh
  | cons y Y => simp at hh; simp [g, hh]

/-! ## Phase A: walk until the lead drops (Lemma 3(2)) -/

theorem phaseA {P : ℚ} (hP : (2 : ℚ) < P) (ih : IH P) (U : Word) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (N : ℕ) (Y : Word) (δ τ m : ℕ), Y.length ≤ N → Valid Y → Y.head? = some k →
      m ≤ k + 1 → τ ≤ δ → Y.drop m = (U.drop (m + δ)).map (· - τ) →
      Limit (Point 2 Y) ∨ ∃ i Yf δf τf, Walk i (Point 2 Y) (Point 2 Yf) ∧ Valid Yf ∧
        Yf = (k - 1) :: (U.drop (1 + δf)).map (· - τf) ∧ τf ≤ δf ∧
        δ - τ + g Y k + 1 ≤ δf - τf + k ∧ δ + 2 * g Y k + 2 ≤ δf + 3 * k ∧
        (δf ≤ δ + k + 2 → Y.take (k + 1) = run k (k + 1) ∧ g Y (k + 1) = 2 * k + 1 ∧
          τf = τ + 1 ∧ δf = δ + k + 2) := by
  intro N
  induction N with
  | zero =>
    intro Y _ _ _ hl hv
    have := List.length_pos_iff.mpr hv.2; omega
  | succ N IHN =>
    intro Y δ τ m hl hv hh hm hτ hrel
    rcases exit_step hP ih hv hk hh with hL | ⟨a, x, n, t, r, hY, hlen, hn, hax, hxt, hs, hval, hwalk⟩
    · exact Or.inl hL
    have hY' : Y = (a ++ run x n) ++ t :: r := hY
    have hpl : (a ++ run x n).length = k + 1 := by simp [run_length]; omega
    have hsurv := rel_step (s := t + 1 - (x + n)) hY' (by omega) hrel
    rw [hpl] at hsurv
    have hYo : Ordered Y := hv.1.1
    have hgk : g Y k = x + n - 1 := by
      rw [hY', get_append_left (by omega), get_append_right (by omega), run_get (by omega)]; omega
    have hgk1 : g Y (k + 1) = t := by
      rw [hY', get_append_right (by omega), hpl]; simp [g]
    have hrget : ∀ i, i < r.length → t + 1 + i ≤ g r i := by
      intro i hi
      have hto : Ordered (t :: r) := by rw [hY'] at hYo; exact (List.pairwise_append.mp hYo).2.1
      have := get_spacing hto 0 (i + 1) (by simp; omega)
      simp only [g] at this ⊢; simp at this; omega
    by_cases ha : a = []
    · subst ha
      have hn' : n = k + 1 := by simpa using hlen
      subst hn'
      have hxk : x = k := by
        have h0 := head_get hh
        rw [hY', List.nil_append, get_append_left (by rw [run_length]; omega),
          run_get (by omega)] at h0
        omega
      subst hxk
      right
      refine ⟨_, _, δ + (t + 1 - (x + (x + 1))) + (x + 1), τ + (t + 1 - (x + (x + 1))),
        hwalk, hval, ?_, by omega, ?_, ?_, ?_⟩
      · rw [hsurv]; simp only [List.nil_append, List.singleton_append]; congr 2; congr 1; omega
      · rw [hgk]; omega
      · rw [hgk]; omega
      · intro htight
        refine ⟨?_, by rw [hgk1]; omega, by omega, by omega⟩
        rw [hY', List.nil_append, List.take_append_of_le_length (by rw [run_length]),
          List.take_of_length_le (by rw [run_length])]
    · generalize hsdef : t + 1 - (x + n) = s at hs hval hwalk hsurv
      generalize hout : a ++ [x - 1] ++ survivor s r = out at hval hwalk
      have hhead : out.head? = some k := by
        have h1 := head_of_append (b := run x n ++ t :: r) ha
          (by rw [← List.append_assoc, ← hY]; exact hh)
        rw [← hout]
        cases a with
        | nil => exact (ha rfl).elim
        | cons y a => simpa using h1
      by_cases hf : IsFusible (Point 2 out - 1)
      · exact Or.inl (hwalk.inverse_limit (limit_of_fusible_pred hf))
      have hol := valid_long hval hhead hf
      have hrel' : out.drop (a.length + 1) =
          (U.drop ((a.length + 1) + (δ + s + n))).map (· - (τ + s)) := by
        rw [← hout, show a.length + 1 = (a ++ [x - 1]).length by simp, List.drop_left, hsurv]
        congr 2; simp; omega
      have hlo : out.length < Y.length := by
        rw [hY, ← hout]; simp [survivor, run_length]; omega
      rcases IHN out (δ + s + n) (τ + s) (a.length + 1) (by omega) hval hhead (by omega)
          (by omega) hrel' with hL | ⟨i, Yf, δf, τf, hw', hvf, hYf, hτf, h1, h2, h3⟩
      · exact Or.inl (hwalk.inverse_limit hL)
      have hok : 2 * k ≤ g out k := by
        have := get_spacing hval.1.1 0 k (by omega)
        rw [head_get hhead] at this; simp at this; omega
      have hx2 : 2 ≤ x := by
        cases a with
        | nil => exact (ha rfl).elim
        | cons y a => have := hax y (by simp); omega
      have hgo : (n = 1 ∧ g out k + 1 = x) ∨ (2 ≤ n ∧ x + n - 1 + s + n - 1 ≤ g out k) := by
        rcases Nat.lt_or_ge n 2 with h | h
        · left
          refine ⟨by omega, ?_⟩
          have : g out k = x - 1 := by
            rw [← hout, get_append_left (by simp; omega), get_append_right (by omega)]
            simp [g, show k - a.length = 0 by omega]
          omega
        · right
          refine ⟨h, ?_⟩
          have hal : (a ++ [x - 1]).length = a.length + 1 := by simp
          rw [← hout] at hol ⊢
          rw [get_append_right (by simp; omega)]
          have hidx : k - (a ++ [x - 1]).length < (survivor s r).length := by
            simp [survivor] at hol ⊢; omega
          have hsg : g (survivor s r) (k - (a ++ [x - 1]).length) =
              g r (s + (k - (a ++ [x - 1]).length)) - s := by
            simp only [g, survivor, List.getElem?_map, List.getElem?_drop]
            have hr' : s + (k - (a ++ [x - 1]).length) < r.length := by
              simp [survivor] at hidx ⊢; omega
            rw [List.getElem?_eq_getElem hr']; simp
          rw [hsg]
          have := hrget (s + (k - (a ++ [x - 1]).length)) (by simp [survivor] at hidx ⊢; omega)
          rw [hal] at this ⊢
          omega
      right
      refine ⟨_ + i, Yf, δf, τf, hwalk.append hw', hvf, hYf, hτf, ?_, ?_, ?_⟩
      · rw [hgk]; rcases hgo with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
      · rw [hgk]; rcases hgo with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
      · intro htight; exfalso; omega

/-! ## Phase B: walk until the carry reaches index `j` -/

theorem phaseB {P : ℚ} (hP : (2 : ℚ) < P) (ih : IH P) (U : Word) {k j : ℕ} (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hgap : g U (j - 1) + 2 ≤ g U j) :
    ∀ (N : ℕ) (Y : Word) (δ τ m : ℕ), Y.length ≤ N → Valid Y → Y.head? = some k →
      Y.take (j + 1) = U.take (j + 1) → m ≤ k + 1 → τ ≤ δ →
      Y.drop m = (U.drop (m + δ)).map (· - τ) →
      Limit (Point 2 Y) ∨ ∃ i Yf δf τf, Walk i (Point 2 Y) (Point 2 Yf) ∧ Valid Yf ∧
        Yf = U.take j ++ (g U j - 1) :: (U.drop (j + 1 + δf)).map (· - τf) ∧ τf ≤ δf ∧
        δ - τ + k + 1 ≤ δf - τf + j ∧ δ + k + 2 ≤ δf + j ∧
        (δf + j ≤ δ + k + 2 → g Y (k + 1) = g Y k + 1 ∧ τf = τ + 1 ∧
          Y.take (k + 1) = Y.take j ++ run (g Y j) (k + 1 - j)) := by
  intro N
  induction N with
  | zero =>
    intro Y _ _ _ hl hv
    have := List.length_pos_iff.mpr hv.2; omega
  | succ N IHN =>
    intro Y δ τ m hl hv hh htake hm hτ hrel
    rcases exit_step hP ih hv hk hh with hL | ⟨a, x, n, t, r, hY, hlen, hn, hax, hxt, hs, hval, hwalk⟩
    · exact Or.inl hL
    have hY' : Y = (a ++ run x n) ++ t :: r := hY
    have hpl : (a ++ run x n).length = k + 1 := by simp [run_length]; omega
    have hsurv := rel_step (s := t + 1 - (x + n)) hY' (by omega) hrel
    rw [hpl] at hsurv
    have hgk : g Y k = x + n - 1 := by
      rw [hY', get_append_left (by omega), get_append_right (by omega), run_get (by omega)]; omega
    have hgk1 : g Y (k + 1) = t := by
      rw [hY', get_append_right (by omega), hpl]; simp [g]
    have hYU : ∀ i, i ≤ j → g Y i = g U i := by
      intro i hi
      have e1 : g Y i = g (Y.take (j + 1)) i := by
        simp only [g, List.getElem?_take]; rw [if_pos (by omega)]
      have e2 : g U i = g (U.take (j + 1)) i := by
        simp only [g, List.getElem?_take]; rw [if_pos (by omega)]
      rw [e1, e2, htake]
    generalize hsdef : t + 1 - (x + n) = s at hs hval hwalk hsurv
    generalize hout : a ++ [x - 1] ++ survivor s r = out at hval hwalk
    by_cases hja : j + 1 ≤ a.length
    · have ha : a ≠ [] := by intro h; rw [h] at hja; simp at hja
      have hhead : out.head? = some k := by
        have h1 := head_of_append (b := run x n ++ t :: r) ha
          (by rw [← List.append_assoc, ← hY]; exact hh)
        rw [← hout]
        cases a with
        | nil => exact (ha rfl).elim
        | cons y a => simpa using h1
      by_cases hf : IsFusible (Point 2 out - 1)
      · exact Or.inl (hwalk.inverse_limit (limit_of_fusible_pred hf))
      have hrel' : out.drop (a.length + 1) =
          (U.drop ((a.length + 1) + (δ + s + n))).map (· - (τ + s)) := by
        rw [← hout, show a.length + 1 = (a ++ [x - 1]).length by simp, List.drop_left, hsurv]
        congr 2; simp; omega
      have hlo : out.length < Y.length := by
        rw [hY, ← hout]; simp [survivor, run_length]; omega
      have htake' : out.take (j + 1) = U.take (j + 1) := by
        rw [← htake, hY', ← hout, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length hja, List.take_append_of_le_length hja]
      rcases IHN out (δ + s + n) (τ + s) (a.length + 1) (by omega) hval hhead htake' (by omega)
          (by omega) hrel' with hL | ⟨i, Yf, δf, τf, hw', hvf, hYf, hτf, h1, h2, h3⟩
      · exact Or.inl (hwalk.inverse_limit hL)
      right
      exact ⟨_ + i, Yf, δf, τf, hwalk.append hw', hvf, hYf, hτf, by omega, by omega,
        fun h => by exfalso; omega⟩
    · have haj : a.length = j := by
        by_contra hne
        have hlt : a.length < j := by omega
        have e1 : g Y (j - 1) = x + (j - 1 - a.length) := by
          rw [hY', get_append_left (by omega), get_append_right (by omega), run_get (by omega)]
        have e2 : g Y j = x + (j - a.length) := by
          rw [hY', get_append_left (by omega), get_append_right (by omega), run_get (by omega)]
        rw [hYU _ (by omega)] at e1
        rw [hYU _ le_rfl] at e2
        omega
      have hxj : x = g U j := by
        rw [← hYU _ le_rfl, hY', get_append_left (by omega), get_append_right (by omega),
          run_get (by omega)]; omega
      have hat : a = U.take j := by
        have h1 : Y.take j = a := by
          rw [hY', List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have h2 : Y.take j = U.take j := by
          rw [show j = min j (j + 1) by omega, ← List.take_take, htake, List.take_take]
        rw [← h1, h2]
      right
      refine ⟨_, out, δ + s + n, τ + s, hwalk, hval, ?_, by omega, by omega, by omega, ?_⟩
      · have e : k + 1 + 1 + s + δ = j + 1 + (δ + s + n) := by omega
        rw [← hout, hsurv, ← hat, ← hxj, e]
        simp only [List.append_assoc, List.singleton_append]
      · intro htight
        refine ⟨by rw [hgk1, hgk]; omega, by omega, ?_⟩
        have h1 : Y.take j = a := by
          rw [hY', List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have hx' : g Y j = x := by
          rw [hY', get_append_left (by omega), get_append_right (by omega), run_get (by omega)]
          omega
        rw [h1, hx', show k + 1 - j = n by omega, hY', List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]

end FusibleNumber.Theorem6
