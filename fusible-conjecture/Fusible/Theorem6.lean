module

public import Fusible.UpperBands

@[expose] public section

namespace FusibleNumber.Theorem6

open GapA2 EnxLimit Splits RunWords

noncomputable section

abbrev bit (p : ℕ) : ℚ := 1 / 2 ^ p
abbrev Word := List ℕ

def value (w : Word) : ℚ := (w.map bit).sum
def Point (N : ℕ) (w : Word) : ℚ := (N : ℚ) + 1 - value w
def Ordered (w : Word) : Prop := w.Pairwise (· < ·)
def Digits (w : Word) : Prop := Ordered w ∧ ∀ i ∈ w, 0 < i

abbrev startBit (w : Word) := w.headD 0
abbrev endBit (w : Word) := w.getLastD 0

theorem bit_pos (i : ℕ) : 0 < bit i := by positivity

theorem bit_succ (i : ℕ) : bit (i + 1) = bit i / 2 := by
  change (1 : ℚ) / 2 ^ (i + 1) = (1 / 2 ^ i) / 2
  rw [pow_succ]; ring

theorem bit_lt {i j : ℕ} (h : i < j) : bit j < bit i :=
  one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)

theorem bit_le {i j : ℕ} (h : i ≤ j) : bit j ≤ bit i := by
  rcases h.lt_or_eq with h | rfl
  · exact (bit_lt h).le
  · rfl

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_cons (i : ℕ) (w : Word) : value (i :: w) = bit i + value w := rfl
@[simp] theorem value_append (v w : Word) : value (v ++ w) = value v + value w := by
  simp [value]

theorem value_nonneg (w : Word) : 0 ≤ value w := by
  induction w with
  | nil => simp
  | cons i w ih => simpa using add_nonneg (bit_pos i).le ih

theorem value_pos {w : Word} (hne : w ≠ []) : 0 < value w := by
  cases w with
  | nil => contradiction
  | cons i w => exact add_pos_of_pos_of_nonneg (bit_pos i) (value_nonneg w)

/-- A finite suffix strictly below the weight of the preceding bit. -/
theorem value_lt {w : Word} (hw : Ordered w) {k : ℕ} (hk : ∀ i ∈ w, k < i) : value w < bit k := by
  induction w generalizing k with
  | nil => exact bit_pos k
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.pairwise_cons.mp hw
    have h := ih hw hi
    have hki := hk i (by simp)
    have hle := bit_le (show k + 1 ≤ i by omega)
    rw [bit_succ] at hle
    rw [value_cons]
    linarith

theorem head_bounds {i : ℕ} {w : Word} (hw : Ordered (i :: w)) :
    bit i ≤ value (i :: w) ∧ value (i :: w) < 2 * bit i := by
  rw [value_cons]
  have h := (List.pairwise_cons.mp hw)
  exact ⟨by linarith [value_nonneg w], by linarith [value_lt h.2 h.1]⟩

theorem value_shift {s : ℕ} {w : Word} (hw : ∀ i ∈ w, s ≤ i) :
    value (w.map (· - s)) = (2 : ℚ) ^ s * value w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi := hw i (by simp)
    simp only [List.map_cons, value_cons]
    rw [ih (fun j hj => hw j (by simp [hj]))]
    have hb : bit (i - s) = (2 : ℚ) ^ s * bit i := by
      have e : i = (i - s) + s := by omega
      conv_rhs => arg 2; unfold bit; rw [e, pow_add]
      field_simp
    rw [hb, mul_add]

/-- Pointwise weak dominance, using zero-based ranks. -/
def Flat (x y : Word) : Prop :=
  y.length ≤ x.length ∧ ∀ i < y.length, x[i]?.getD 0 ≤ y[i]?.getD 0

/-- Strict means a length drop or a first-position rise, not inequality of words. -/
def FlatStrict (x y : Word) : Prop :=
  Flat x y ∧ (y.length < x.length ∨ startBit x < startBit y)

theorem flat_value {x y : Word} (h : Flat x y) : value y ≤ value x := by
  induction y generalizing x with
  | nil => exact value_nonneg x
  | cons b y ih =>
    cases x with
    | nil => have := h.1; simp at this
    | cons a x =>
      have hab : a ≤ b := h.2 0 (by simp)
      have htail : Flat x y := by
        refine ⟨by simpa using h.1, ?_⟩
        intro i hi
        have := h.2 (i + 1) (by simpa using hi)
        simpa using this
      simp only [value_cons]
      exact add_le_add (bit_le hab) (ih htail)

abbrev Limit (q : ℚ) := IsFusible q ∧ 0 < q ∧ ¬ IsSucc q
noncomputable abbrev S (v : ℚ) := v + gapOf v
noncomputable abbrev Z (v : ℚ) := v + 2 * gapOf v
noncomputable def edge (v : ℚ) (n : ℕ) := S v + 1 - gapOf v / 2 ^ n

def Bottom (x : ℚ) : Prop := ∃ v n, IsFusible v ∧ x = edge v n

theorem integer_fusible (N : ℕ) : IsFusible (N : ℚ) := by
  induction N with
  | zero => simpa using IsFusible.zero
  | succ n ih => simpa [Nat.cast_succ] using add_one ih

theorem add_one_limit {a : ℚ} (ha : IsFusible a) : Limit (a + 1) := by
  have h := le_hmax (fusH_add_one (fusH_hmax ha))
  have hg : Grid (a + 1) (hmax a) := gAdd (fusH_hmax ha).dyadic_self (gOne _)
  exact ⟨add_one ha, by linarith [ha.nonneg],
    RunLow32.not_succ_of_grid (q := hmax (a + 1) - 1) (by omega) (gUp hg (by omega))⟩

theorem translate_bottom {x : ℚ} (hx : IsFusible (x - 1)) : Bottom x := by
  exact ⟨x - 1, 0, hx, by simp [edge]; ring⟩

/-- If a limit is on or before a successor, it is on or before that successor's predecessor. -/
theorem limit_le_pred {l p : ℚ} (hl : Limit l) (hp : IsFusible p) (hle : l ≤ S p) : l ≤ p := by
  by_contra! h
  rcases hle.lt_or_eq with hlt | he
  · exact (succ_eq hp).2 l hl.1 ⟨h, hlt⟩
  · exact hl.2.2 ⟨p, hp, he⟩

theorem sj_bit (w : ℚ) (j : ℕ) : sj w j = Z w - bit (hmax w + j) := sj_c w j

theorem run_point_succ' {w : ℚ} (hw : IsFusible w) (j : ℕ) : IsSucc (sj w (j + 1)) :=
  ⟨sj w j, (sj_fus hw j).1, sj_succ hw j⟩

/-- A nonfusible translate is inside an open run, not in a gap of its run start in general. -/
theorem canonical_run {N : ℕ} (hN : 2 ≤ N) {x : ℚ} (hlo : (N : ℚ) < x)
    (hhi : x < (N : ℚ) + 1) (hx : ¬ IsFusible (x - 1)) :
    ∃ W, Limit W ∧ (N : ℚ) - 1 ≤ W ∧ Z W ≤ N ∧ W < x - 1 ∧ x - 1 < Z W := by
  have hNq : (2 : ℚ) ≤ N := by exact_mod_cast hN
  obtain ⟨v, hv, hvle, hvmax⟩ := exists_pred (t := x - 1) (by linarith)
  have hsv : IsFusible (S v) := (succ_eq hv).1
  have hvs : x - 1 < S v := by
    by_contra! hn
    have hh := hvmax _ hsv hn
    change v + gapOf v ≤ v at hh
    linarith [Cell.gapOf_pos v]
  obtain ⟨W, j, hW, hWns, hvW⟩ := run_start v hv
  change v = sj W j at hvW
  have hWv := (UpperWire.sj_bounds (R := W) j).1
  have hWlt := (UpperWire.sj_bounds (R := W) j).2
  have hZ : Z v = Z W := by
    have he := (sj_fus hW j).2
    rw [← hvW] at he
    change v + 2 * gapOf v = Z W
    rw [Cell.two_gapOf, he, hvW, sj_bit]; ring
  have hz : x - 1 < Z W := by rw [← hZ]; linarith [Cell.gapOf_pos v]
  have hiF : IsFusible ((N : ℚ) - 1) := by
    have he : (↑(N - 1) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← he]; exact integer_fusible _
  have hiL : Limit ((N : ℚ) - 1) := by
    have he : (↑(N - 2) : ℚ) + 1 = (N : ℚ) - 1 := by rw [Nat.cast_sub hN]; norm_num; ring
    rw [← he]
    exact add_one_limit (integer_fusible (N - 2))
  have hWlo : (N : ℚ) - 1 ≤ W := by
    have hvlo : (N : ℚ) - 1 ≤ sj W j := by rw [← hvW]; exact hvmax _ hiF (by linarith)
    suffices key : ∀ k, (N : ℚ) - 1 ≤ sj W k → (N : ℚ) - 1 ≤ W from key j hvlo
    intro k
    induction k with
    | zero => simp [sj_zero]
    | succ k ih =>
      intro hk
      rw [sj_succ hW] at hk
      exact ih (limit_le_pred hiL (sj_fus hW k).1 hk)
  have hZhi : Z W ≤ N := by
    by_contra! hn
    have hwN : W ≤ (N : ℚ) := by rw [hvW] at hvle; linarith
    change (N : ℚ) < W + 2 * gapOf W at hn
    obtain ⟨k, hk, -⟩ := run_char hW (integer_fusible N) hwN (by rwa [Cell.two_gapOf] at hn)
    have he : (N : ℚ) = sj W k := hk
    have hNN : ¬ IsSucc (N : ℚ) := by
      have he : (↑(N - 1) : ℚ) + 1 = (N : ℚ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [← he]; exact (add_one_limit (integer_fusible (N - 1))).2.2
    cases k with
    | zero => rw [sj_zero] at he; linarith
    | succ k => exact hNN (he ▸ run_point_succ' hW k)
  refine ⟨W, ⟨hW, ?_, ?_⟩, hWlo, hZhi, ?_, hz⟩
  · have hn : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    linarith
  · rintro ⟨p, hp, he⟩
    exact hWns p hp he.symm
  · rw [hvW] at hvle
    exact hWv.trans_lt (lt_of_le_of_ne hvle (fun e => hx (e ▸ (sj_fus hW j).1)))

theorem edge_eq (v : ℚ) (n : ℕ) : edge v n = Z v + 1 - bit (hmax v + 1) - bit (hmax v + 1 + n) := by
  have hp := pw_add (hmax v + 1) n
  change bit (hmax v + 1 + n) = bit (hmax v + 1) / 2 ^ n at hp
  unfold edge Z S gapOf
  rw [hp]; ring

theorem edge_zero (v : ℚ) : edge v 0 = v + 1 := by simp [edge]; ring

theorem edge_strict (v : ℚ) : StrictMono (edge v) := by
  intro i j hij
  rw [edge_eq, edge_eq]
  linarith [bit_lt (show hmax v + 1 + i < hmax v + 1 + j by omega)]

theorem iv_of_edges {v q : ℚ} {n : ℕ} (hv : IsFusible v)
    (hlo : edge v n ≤ q) (hhi : q < edge v (n + 1)) : InIv v (S v) q n := by
  refine ⟨hv, (succ_eq hv).1, ?_, (succ_eq hv).2, ?_⟩
  · dsimp [S]; linarith [Cell.gapOf_pos v]
  · simpa [edge, show S v - v = gapOf v by unfold S; ring] using And.intro hlo hhi

theorem partner_eq (v q : ℚ) (n : ℕ) :
    partner v (S v) q n = 2 * q - 1 - (Z v - bit (hmax v + 1 + n)) := by
  have hp := pw_add (hmax v + 1) n
  change bit (hmax v + 1 + n) = gapOf v / 2 ^ n at hp
  rw [hp, partner, show S v - v = gapOf v by unfold S; ring]; unfold Z; ring

theorem edge_limit {v : ℚ} (hv : IsFusible v) (hv0 : 0 < v) (n : ℕ) : Limit (edge v n) := by
  let k := hmax v + 1 + n
  let r := v + 1 - bit k
  have hrT : FusH r (hmax v + k) := fusH_window (fusH_hmax hv) k
  have hh := le_hmax hrT
  have hvh := SE1.hmax_pos hv hv0
  have hr0 : 0 < r := by
    have he : bit k ≤ 1 := (bit_le (Nat.zero_le k)).trans (by norm_num [bit])
    change 0 < v + 1 - bit k
    linarith
  have gr : Grid r k := gSub (gAdd (gridF hv (by dsimp [k]; omega)) (gOne _)) (gPow _ _ le_rfl)
  have hrN := RunLow32.not_succ_of_grid (q := hmax r - 1) (by omega) (gUp gr (by omega))
  have hc := (sj_fus hv (n + 1)).1
  have hce : sj v (n + 1) = Z v - bit k := by
    rw [sj_bit]; congr 2; dsimp [k]; omega
  have hg := Cell.gapOf_pos v
  have hg' := inv_pow_le_half (i := hmax v + 1) (by omega)
  have hvalid : |r - sj v (n + 1)| < 1 := by
    rw [hce, abs_lt]; unfold r Z; change gapOf v ≤ 1 / 2 at hg'
    constructor <;> linarith
  have eq : (r + sj v (n + 1) + 1) / 2 = edge v n := by
    rw [hce, edge_eq]; unfold r k Z gapOf; ring
  have hl := R2.limit_fuse_ns hrT.isFusible hr0 hrN hc hvalid
  exact ⟨eq ▸ IsFusible.fuse _ _ hrT.isFusible hc hvalid,
    by rw [← eq]; linarith [hc.nonneg], eq ▸ hl⟩

/-- Inverse fusing is legal on every interior window. It needs no Good at the parent. -/
theorem window_fusion {v q : ℚ} {n : ℕ} (hlo : edge v n ≤ q)
    (hhi : q < edge v (n + 1)) :
    |sj v (n + 1) - partner v (S v) q n| < 1 ∧
    (sj v (n + 1) + partner v (S v) q n + 1) / 2 = q := by
  let c := sj v (n + 1)
  have hce : c = Z v - bit (hmax v + 1 + n) := by
    unfold c; rw [sj_bit]; congr 2; omega
  have heq : (c + partner v (S v) q n + 1) / 2 = q := by rw [hce, partner_eq]; ring
  have he := bit_succ (hmax v + 1 + n)
  have hp := bit_pos (hmax v + 1 + n)
  have hg := Cell.gapOf_pos v
  have hg' : gapOf v ≤ 1 / 2 := inv_pow_le_half (i := hmax v + 1) (by omega)
  have hvalid : |c - partner v (S v) q n| < 1 := by
    rw [hce, partner_eq, abs_lt]
    rw [edge_eq] at hlo hhi
    rw [← Nat.add_assoc] at hhi
    -- The children differ by at most `1 - 2 m(v)` and by more than its negative.
    have e : bit (hmax v + 1) = gapOf v := rfl
    have hd := bit_le (show hmax v + 1 ≤ hmax v + 1 + n by omega)
    rw [e] at hlo hhi hd
    constructor <;> linarith
  exact ⟨hvalid, heq⟩

theorem inverse_window {v q : ℚ} {n : ℕ} (hv : IsFusible v) (hlo : edge v n ≤ q)
    (hhi : q < edge v (n + 1)) (h : IsFusible (partner v (S v) q n)) : IsFusible q := by
  obtain ⟨hvld, he⟩ := window_fusion hlo hhi
  exact he ▸ IsFusible.fuse _ _ (sj_fus hv (n + 1)).1 h hvld

inductive Interior : ℚ → ℚ → Prop where
  | step {v q : ℚ} {n : ℕ} : IsFusible v → 0 < v → edge v n < q → q < edge v (n + 1) →
      Interior q (partner v (S v) q n)

theorem Interior.descends {q r : ℚ} (h : Interior q r) : r < q := by
  cases h with
  | step hv hp hlo hhi =>
    obtain ⟨hl, he⟩ := window_fusion hlo.le hhi
    have h := (abs_lt.mp hl).1
    linarith

theorem Interior.forward {P q r : ℚ} (h : Interior q r) (hIH : IH P) (hc : q < P)
    (hf : IsFusible q) : IsFusible r ∧ hmax q = hmax r + 1 := by
  cases h with
  | step hv hp hlo hhi => exact hIH _ hf hc _ _ _ (iv_of_edges hv hlo.le hhi)

theorem Interior.inverse {q r : ℚ} (h : Interior q r) (hr : IsFusible r) : IsFusible q := by
  cases h with
  | step hv hp hlo hhi => exact inverse_window hv hlo.le hhi hr

theorem Interior.inverse_limit {q r : ℚ} (h : Interior q r) (hr : Limit r) : Limit q := by
  cases h with
  | @step v q n hv hp hlo hhi =>
    obtain ⟨hvld, he⟩ := window_fusion hlo.le hhi
    have hf := (sj_fus hv (n + 1)).1
    have hh := (abs_lt.mp hvld).1
    refine ⟨inverse_window hv hlo.le hhi hr.1, by linarith [hr.2.1], ?_⟩
    have hn := R2.limit_fuse_ns hr.1 hr.2.1 hr.2.2 hf (by rwa [abs_sub_comm])
    rw [← he]
    convert hn using 2; ring

inductive Walk : ℕ → ℚ → ℚ → Prop where
  | refl (q : ℚ) : Walk 0 q q
  | snoc {k : ℕ} {q r t : ℚ} : Walk k q r → Interior r t → Walk (k + 1) q t

theorem Walk.inverse {k q r} (h : Walk k q r) (hr : IsFusible r) : IsFusible q := by
  induction h with
  | refl => exact hr
  | snoc _ h ih => exact ih (h.inverse hr)

theorem Walk.inverse_limit {k q r} (h : Walk k q r) (hr : Limit r) : Limit q := by
  induction h with
  | refl => exact hr
  | snoc _ h ih => exact ih (h.inverse_limit hr)

theorem Walk.forward {k q r P} (h : Walk k q r) (hIH : IH P) (hc : q < P) (hf : IsFusible q) :
    IsFusible r ∧ hmax q = hmax r + k ∧ r < P := by
  induction h with
  | refl => exact ⟨hf, by simp, hc⟩
  | snoc _ h ih =>
    obtain ⟨hr, hh, hrP⟩ := ih hc hf
    have ⟨ht, hht⟩ := h.forward hIH hrP hr
    exact ⟨ht, by omega, h.descends.trans hrP⟩

theorem Walk.append {i j : ℕ} {q r t : ℚ} (h : Walk i q r) (h' : Walk j r t) : Walk (i + j) q t := by
  induction h' with
  | refl => simpa using h
  | snoc _ hs hi => rw [← Nat.add_assoc]; exact .snoc (hi h) hs

theorem value_grid {w : Word} {K : ℕ} (hw : ∀ i ∈ w, i ≤ K) : Grid (value w) K := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons i w ih =>
    rw [value_cons]
    exact gAdd (gPow _ _ (hw i (by simp))) (ih (fun j hj => hw j (by simp [hj])))

theorem value_injective {x y : Word} (hx : Ordered x) (hy : Ordered y)
    (he : value x = value y) : x = y := by
  induction x generalizing y with
  | nil =>
    by_contra hn
    have hp := value_pos (w := y) (Ne.symm hn)
    rw [← he] at hp
    exact lt_irrefl _ hp
  | cons a x ih =>
    cases y with
    | nil =>
      have hp := value_pos (w := a :: x) (by simp)
      rw [he] at hp
      exact (lt_irrefl _ hp).elim
    | cons b y =>
      have ha := head_bounds hx
      have hb := head_bounds hy
      have hab : a = b := by
        rcases lt_trichotomy a b with h | h | h
        · have hle := bit_le (show a + 1 ≤ b by omega)
          rw [bit_succ] at hle; linarith
        · exact h
        · have hle := bit_le (show b + 1 ≤ a by omega)
          rw [bit_succ] at hle; linarith
      subst b
      congr 1
      apply ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
      simp only [value_cons] at he
      exact add_left_cancel he

/-- Existence of the finite binary word in a fixed grid cell. -/
theorem digits_of_grid (k b : ℕ) (d : ℚ) (hg : Grid d (b + k)) (hd : 0 ≤ d) (hlt : d < bit b) :
    ∃ w : Word, Ordered w ∧ value w = d ∧ ∀ i ∈ w, b < i ∧ i ≤ b + k := by
  induction k generalizing b d with
  | zero =>
    have hz : d = 0 := by
      by_contra! h
      have hh := gStep (u := (0 : ℚ)) (v := d) (n := b) ⟨0, by simp⟩
        (by simpa using hg) (hd.lt_of_ne (Ne.symm h))
      linarith
    exact ⟨[], .nil, hz.symm, by simp⟩
  | succ k ih =>
    have e : b + (k + 1) = b + 1 + k := by omega
    rw [e] at hg ⊢
    rcases lt_or_ge d (bit (b + 1)) with h | h
    · obtain ⟨w, hw, hv, hi⟩ := ih (b + 1) d hg hd h
      exact ⟨w, hw, hv, fun i hiw => ⟨by have := (hi i hiw).1; omega, (hi i hiw).2⟩⟩
    · have hh : d - bit (b + 1) < bit (b + 1) := by rw [bit_succ]; linarith
      obtain ⟨w, hw, hv, hi⟩ := ih (b + 1) (d - bit (b + 1))
        (gSub hg (gPow _ _ (by omega))) (sub_nonneg.mpr h) hh
      refine ⟨(b + 1) :: w, List.pairwise_cons.mpr ⟨fun i hiw => (hi i hiw).1, hw⟩, ?_, ?_⟩
      · simp [hv]
      · intro i hiw
        rcases List.mem_cons.mp hiw with rfl | hiw
        · omega
        · exact ⟨by have := (hi i hiw).1; omega, (hi i hiw).2⟩

/-- The cut is a cut of the original word, proved by the geometry of the run.
    This does not yet identify its rank with the lower failed transcript. -/
structure Cut (N : ℕ) (w : Word) where
  W : ℚ
  pre : Word
  tail : Word
  runStart : Limit W
  lower : (N : ℚ) - 1 ≤ W
  upper : Z W < (N : ℚ)
  split : w = pre ++ tail
  prefixValue : value pre = (N : ℚ) - Z W
  prefixGrid : ∀ i ∈ pre, i ≤ hmax W
  last : endBit pre = hmax W
  tailFine : ∀ i ∈ tail, hmax W < i
  tailNonempty : tail ≠ []

theorem one_bit_on_run {W : ℚ} (hW : IsFusible W) {t : ℕ} (ht : hmax W ≤ t) :
    IsFusible (Z W - bit t) ∧ hmax (Z W - bit t) = t := by
  have h := sj_fus hW (t - hmax W)
  rw [sj_bit, Nat.add_sub_of_le ht] at h
  exact h

theorem geometric_cut {N : ℕ} (hN : 2 ≤ N) {w : Word} (hw : Digits w) (hne : w ≠ [])
    (hx : ¬ IsFusible (Point N w - 1)) : Nonempty (Cut N w) := by
  have hval := value_lt hw.1 hw.2
  norm_num [bit] at hval
  have hp := value_pos hne
  obtain ⟨W, hW, hWlo, hWhi, hxlo, hxhi⟩ := canonical_run hN (x := Point N w)
    (by unfold Point; linarith) (by unfold Point; linarith) hx
  let p := hmax W
  have hWpos := SE1.hmax_pos hW.1 hW.2.1
  have hZ : Z W = W + bit p := by unfold Z p; rw [Cell.two_gapOf]
  have hZlt : Z W < (N : ℚ) := by
    by_contra! hh
    have hze : Z W = (N : ℚ) := le_antisymm hWhi hh
    -- The end has exact grid exponent `p`, since W is a limit on a coarser grid.
    obtain ⟨k, hk, hkW⟩ := limit_grid W hW.1 (leftLim_of_lim hW.1 hW.2.1 hW.2.2)
    have hcoarse : Grid W (p - 1) := gUp hkW (by omega)
    have hbit : Grid (bit p) (p - 1) := by
      have hg : Grid (N : ℚ) (p - 1) := ⟨N * (2 ^ (p - 1) : ℕ), by push_cast; field_simp⟩
      convert gSub hg hcoarse using 1
      linarith
    have hstep := gStep (u := (0 : ℚ)) ⟨0, by simp⟩ hbit (bit_pos p)
    have hlt : bit p < bit (p - 1) := bit_lt (by dsimp [p]; omega)
    exact (not_le_of_gt hlt) (by linarith)
  have hC : Grid ((N : ℚ) - Z W) p := by
    have hg : Grid (N : ℚ) p := ⟨N * (2 ^ p : ℕ), by push_cast; field_simp⟩
    rw [hZ]
    exact gSub hg (gAdd (fusH_hmax hW.1).dyadic_self (gPow _ _ le_rfl))
  have hClt : (N : ℚ) - Z W < bit 0 := by
    rw [show bit 0 = 1 by norm_num [bit]]
    linarith [bit_pos p]
  obtain ⟨pre, hpre, hpreval, hprei⟩ := digits_of_grid p 0 _ (by simpa using hC) (by linarith) hClt
  have hprelast : endBit pre = p := by
    have hprele : endBit pre ≤ p := by
      by_cases hnil : pre = []
      · simp [hnil]
      · have hm : pre.getLast hnil ∈ pre := List.getLast_mem hnil
        simpa [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hnil] using (hprei _ hm).2
    by_contra! hne
    have hpl : endBit pre < p := lt_of_le_of_ne hprele hne
    have hgrid : Grid (value pre) (p - 1) := by
      apply value_grid
      intro i hi
      have hle : i ≤ endBit pre := by
        have hnil : pre ≠ [] := List.ne_nil_of_mem hi
        simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hnil, Option.getD_some]
        exact hpre.imp Nat.le_of_lt |>.rel_getLast hi
      omega
    obtain ⟨k, hk, hkW⟩ := limit_grid W hW.1 (leftLim_of_lim hW.1 hW.2.1 hW.2.2)
    have hgN : Grid (N : ℚ) (p - 1) := ⟨N * (2 ^ (p - 1) : ℕ), by push_cast; field_simp⟩
    have hbit : Grid (bit p) (p - 1) := by
      convert gSub (gSub hgN hgrid) (gUp hkW (show k ≤ p - 1 by omega)) using 1
      linarith
    have hstep := gStep (u := (0 : ℚ)) ⟨0, by simp⟩ hbit (bit_pos p)
    have hlt : bit p < bit (p - 1) := bit_lt (by dsimp [p]; omega)
    exact (not_le_of_gt hlt) (by linarith)
  have hCutTail : 0 < value w - value pre ∧ value w - value pre < bit p := by
    unfold Point at hxlo hxhi
    constructor <;> linarith
  let K := w.foldr max p
  have max_bound (u : Word) : p ≤ u.foldr max p ∧ ∀ i ∈ u, i ≤ u.foldr max p := by
    induction u with
    | nil => simp
    | cons i u ih =>
      refine ⟨ih.1.trans (le_max_right _ _), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (ih.2 j hj).trans (le_max_right _ _)
  obtain ⟨hKp, hKw⟩ := max_bound w
  change p ≤ K at hKp
  change ∀ i ∈ w, i ≤ K at hKw
  have hg := gSub (value_grid hKw) (gUp (hpreval ▸ hC : Grid (value pre) p) hKp)
  obtain ⟨tail, ht, htv, hti⟩ := digits_of_grid (K - p) p _
    (by rwa [Nat.add_sub_of_le hKp]) hCutTail.1.le hCutTail.2
  have hjoin : Ordered (pre ++ tail) := List.pairwise_append.mpr
    ⟨hpre, ht, fun i hi j hj => (show i ≤ p by simpa using (hprei i hi).2).trans_lt (hti j hj).1⟩
  have hsplit : w = pre ++ tail := value_injective hw.1 hjoin (by rw [value_append, htv]; ring)
  exact ⟨⟨W, pre, tail, hW, hWlo, hZlt, hsplit, hpreval,
    fun i hi => by simpa using (hprei i hi).2, hprelast, fun i hi => (hti i hi).1,
    fun hz => by rw [hz, value_nil] at htv; linarith [hCutTail.1]⟩⟩

theorem cut_value {N w} (c : Cut N w) : Point N w = Z c.W + 1 - value c.tail := by
  have he := congrArg value c.split
  rw [value_append, c.prefixValue] at he
  unfold Point; linarith

theorem run_end_eq {X Y t : ℚ} (hx : Limit X) (hy : Limit Y)
    (hxt : X ≤ t) (htx : t < Z X) (hyt : Y ≤ t) (hty : t < Z Y) : X = Y := by
  have key {a b : ℚ} (ha : IsFusible a) (hb : Limit b) (hab : a ≤ b) (hbz : b < Z a) : a = b := by
    change b < a + 2 * gapOf a at hbz
    rw [Cell.two_gapOf] at hbz
    obtain ⟨k, hk, -⟩ := run_char ha hb.1 hab hbz
    change b = sj a k at hk
    cases k with
    | zero => simpa [sj_zero] using hk.symm
    | succ k => exact (hb.2.2 (hk ▸ run_point_succ' ha k)).elim
  rcases le_total X Y with h | h
  · exact key hx.1 hy h (hyt.trans_lt htx)
  · exact (key hy.1 hx h (hxt.trans_lt hty)).symm

/-- Geometric locality, including the condition that the replacement tail be nonempty. -/
theorem cut_locality {N w} (c : Cut N w) {t : Word} (ht : Ordered t) (hn : t ≠ [])
    (hf : ∀ i ∈ t, hmax c.W < i) :
    c.W < Point N (c.pre ++ t) - 1 ∧ Point N (c.pre ++ t) - 1 < Z c.W := by
  have hp := value_pos hn
  have hlt := value_lt ht hf
  unfold Point
  rw [value_append, c.prefixValue]
  have hz : Z c.W = c.W + bit (hmax c.W) := by unfold Z; rw [Cell.two_gapOf]
  constructor <;> linarith

theorem cut_unique {N w} (hw : Digits w) (c d : Cut N w) :
    c.W = d.W ∧ c.pre = d.pre ∧ c.tail = d.tail := by
  have hc : c.W < Point N w - 1 ∧ Point N w - 1 < Z c.W := by
    have ho : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1
    have h := cut_locality c (List.pairwise_append.mp ho).2.1 c.tailNonempty c.tailFine
    rwa [← c.split] at h
  have hd : d.W < Point N w - 1 ∧ Point N w - 1 < Z d.W := by
    have ho : Ordered (d.pre ++ d.tail) := d.split ▸ hw.1
    have h := cut_locality d (List.pairwise_append.mp ho).2.1 d.tailNonempty d.tailFine
    rwa [← d.split] at h
  have he := run_end_eq c.runStart d.runStart hc.1.le hc.2 hd.1.le hd.2
  have hpc : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1
  have hpd : Ordered (d.pre ++ d.tail) := d.split ▸ hw.1
  have hp := value_injective (List.pairwise_append.mp hpc).1 (List.pairwise_append.mp hpd).1
    (by rw [c.prefixValue, d.prefixValue, he])
  refine ⟨he, hp, List.append_cancel_left (as := c.pre) ?_⟩
  calc
    c.pre ++ c.tail = w := c.split.symm
    _ = d.pre ++ d.tail := d.split
    _ = c.pre ++ d.tail := by rw [hp]

theorem cut_tail_two {N w} (c : Cut N w) (hx : ¬ IsFusible (Point N w - 1)) :
    2 ≤ c.tail.length := by
  cases ht : c.tail with
  | nil => exact (c.tailNonempty ht).elim
  | cons t u =>
    cases u with
    | nil =>
      have hp : hmax c.W ≤ t := (c.tailFine t (by simp [ht])).le
      have h := (one_bit_on_run c.runStart.1 hp).1
      -- The singleton tail is the point itself on the run of the translate.
      exfalso
      apply hx
      rw [cut_value c, ht, value_cons, value_nil]
      convert h using 1; ring
    | cons u v => simp

/-- Predecessor in a run: the first tail bit determines the local base. -/
theorem predecessor_first_bit {N w} (c : Cut N w) {t : ℕ} {rest : Word}
    (ht : c.tail = t :: rest) (ho : Ordered c.tail) (hr : rest ≠ []) :
    let v := Z c.W - bit (t - 1)
    IsBase (Point N w) v ∧ hmax v = t - 1 ∧ gapOf v = bit t ∧ Z v = Z c.W := by
  let v := Z c.W - bit (t - 1)
  have hp := c.tailFine t (by simp [ht])
  have ht1 : t - 1 + 1 = t := by omega
  obtain ⟨hv, hh⟩ := one_bit_on_run c.runStart.1 (show hmax c.W ≤ t - 1 by omega)
  change IsFusible v at hv
  change hmax v = t - 1 at hh
  have hg : gapOf v = bit t := by unfold gapOf; rw [hh, ht1]
  have h2 : bit (t - 1) = 2 * bit t := by
    have := bit_succ (t - 1); rw [ht1] at this; linarith
  rw [ht] at ho
  have hlo := (head_bounds ho).2
  have hhi := value_pos hr
  have hq := cut_value c
  rw [ht, value_cons] at hq
  have hle : v ≤ Point N w - 1 := by rw [hq]; unfold v; rw [h2]; rw [value_cons] at hlo; linarith
  have hlt : Point N w - 1 < S v := by rw [hq]; unfold S; rw [hg]; unfold v; linarith
  refine ⟨⟨hv, hle, ?_⟩, hh, hg, ?_⟩
  · intro z hz hzq
    by_contra! hh
    exact (succ_eq hv).2 z hz ⟨hh, hzq.trans_lt hlt⟩
  · change v + 2 * gapOf v = Z c.W
    rw [hg]; unfold v; linarith

/-- Two tails give exactly a left endpoint; with a further bit the point is in the strict
    interior of window `u - t - 1`. The height and gap are from `predecessor_first_bit`. -/
theorem window_from_tail {N w} (c : Cut N w) {t u : ℕ} {r : Word}
    (ht : c.tail = t :: u :: r) (ho : Ordered c.tail) :
    let v := Z c.W - bit (t - 1)
    let n := u - t - 1
    (r = [] → Point N w = edge v (n + 1)) ∧
    (r ≠ [] → edge v n < Point N w ∧ Point N w < edge v (n + 1)) ∧
    partner v (S v) (Point N w) n =
      (N : ℚ) + 1 - (value c.pre + bit (t - 1) + value (r.map (· - 1))) := by
  let v := Z c.W - bit (t - 1)
  let n := u - t - 1
  obtain ⟨_, hh, hg, hz⟩ := predecessor_first_bit c ht ho (by simp)
  change hmax v = t - 1 at hh
  change gapOf v = bit t at hg
  change Z v = Z c.W at hz
  have ht0 : 0 < t := by have := c.tailFine t (by simp [ht]); omega
  rw [ht] at ho
  have htu : t < u := (List.pairwise_cons.mp ho).1 u (by simp)
  have hfine := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2)
  have hV := value_lt hfine.2 hfine.1
  have hq := cut_value c
  rw [ht, value_cons, value_cons] at hq
  have ht1 : t - 1 + 1 = t := by omega
  have htn : t + n = u - 1 := by unfold n; omega
  have htn1 : t + (n + 1) = u := by unfold n; omega
  have htwo : ∀ i, 0 < i → bit (i - 1) = 2 * bit i := by
    intro i hi
    have hh := bit_succ (i - 1)
    rw [show i - 1 + 1 = i by omega] at hh
    linarith
  change (r = [] → Point N w = edge v (n + 1)) ∧
    (r ≠ [] → edge v n < Point N w ∧ Point N w < edge v (n + 1)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro hr; rw [edge_eq, hh, ht1, htn1, hz, hq, hr, value_nil]; ring
  · intro hr
    rw [edge_eq, edge_eq, hh, ht1, htn, htn1, hz, hq, htwo u (by omega)]
    constructor <;> linarith [value_pos hr]
  · rw [partner_eq, hh, ht1, htn, hz, hq, value_shift (fun i hi => show 1 ≤ i by have := hfine.1 i hi; omega)]
    rw [htwo u (by omega), htwo t ht0, c.prefixValue]; norm_num; ring

def numerator (K : ℕ) (w : Word) : ℕ := (w.map (fun i => 2 ^ (K - i))).sum

theorem numerator_eq {K : ℕ} {w : Word} (h : ∀ i ∈ w, i ≤ K) :
    (numerator K w : ℚ) / 2 ^ K = value w := by
  induction w with
  | nil => simp [numerator]
  | cons i w ih =>
    change ((2 ^ (K - i) + numerator K w : ℕ) : ℚ) / 2 ^ K = _
    have hi := h i (by simp)
    have he : (2 : ℚ) ^ (K - i) / 2 ^ K = bit i := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel hi, pow_add]
      field_simp
    push_cast
    rw [add_div, he, ih (fun j hj => h j (by simp [hj])), value_cons]

theorem numerator_stats {K a : ℕ} {w : Word} (hw : Ordered (a :: w))
    (hk : ∀ i ∈ a :: w, i ≤ K) :
    pc (numerator K (a :: w)) = (a :: w).length ∧ Nat.log 2 (numerator K (a :: w)) = K - a := by
  have hpc : ∀ u : Word, Ordered u → (∀ i ∈ u, i ≤ K) → pc (numerator K u) = u.length := by
    intro u
    induction u with
    | nil => simp [numerator, pc_zero]
    | cons i u ih =>
      intro hu hKu
      obtain ⟨hi, hO⟩ := List.pairwise_cons.mp hu
      have hl := value_lt hO hi
      have hK := hKu i (by simp)
      have hTail : ∀ j ∈ u, j ≤ K := fun j hj => hKu j (by simp [hj])
      have hval := numerator_eq hTail
      have hlt : numerator K u < 2 ^ (K - i) := by
        have e : (2 : ℚ) ^ (K - i) / 2 ^ K = bit i := by
          conv_lhs => arg 2; rw [← Nat.sub_add_cancel hK, pow_add]
          field_simp
        rw [← hval, ← e] at hl
        exact_mod_cast (div_lt_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ K by positivity)).mp hl
      change pc (2 ^ (K - i) + numerator K u) = _
      have h := pc_split (K - i) 1 (numerator K u) hlt
      simpa [pc_one, ih hO hTail, Nat.add_comm] using h
  refine ⟨hpc _ hw hk, ?_⟩
  have hval := numerator_eq hk
  have ha := hk a (by simp)
  have he : (2 : ℚ) ^ (K - a) / 2 ^ K = bit a := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel ha, pow_add]
    field_simp
  have hb := head_bounds hw
  have h₁ : 2 ^ (K - a) ≤ numerator K (a :: w) := by
    rw [← hval, ← he] at hb
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ K by positivity)).mp hb.1
  have h₂ : numerator K (a :: w) < 2 ^ (K - a + 1) := by
    rw [← hval, ← he, ← mul_div_assoc] at hb
    rw [pow_succ']
    exact_mod_cast (div_lt_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ K by positivity)).mp hb.2
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by
    have h := Nat.one_le_two_pow (n := K - a); omega) h₂)) (Nat.le_log_of_pow_le (by norm_num) h₁)

theorem endBit_bound {w : Word} (hw : Ordered w) (i : ℕ) (hi : i ∈ w) : i ≤ endBit w := by
  have hne : w ≠ [] := List.ne_nil_of_mem hi
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact (hw.imp Nat.le_of_lt).rel_getLast hi

theorem endBit_mem {w : Word} (h : w ≠ []) : endBit w ∈ w := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some]
  exact List.getLast_mem h

theorem numerator_odd {w : Word} (hw : Ordered w) (hne : w ≠ []) :
    numerator (endBit w) w % 2 = 1 := by
  have h := List.dropLast_append_getLast hne
  let K := endBit w
  have he : w.dropLast ++ [K] = w := by
    simpa only [K, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some] using h
  have hp : ∀ i ∈ w.dropLast, i < K := fun i hi => by
    have ho : Ordered (w.dropLast ++ [K]) := he.symm ▸ hw
    exact (List.pairwise_append.mp ho).2.2 i hi K (by simp)
  have ev : ∀ u : Word, (∀ i ∈ u, i < K) → numerator K u % 2 = 0 := by
    intro u
    induction u with
    | nil => simp [numerator]
    | cons i u ih =>
      intro h
      have hi := h i (by simp)
      change (2 ^ (K - i) + numerator K u) % 2 = _
      have e : K - i = (K - i - 1) + 1 := by omega
      rw [e, pow_succ, Nat.add_mod,
        ih (fun j hj => h j (by simp [hj]))]
      have hmod : (2 ^ (K - i - 1) * 2) % 2 = 0 := Nat.mul_mod_left _ _
      simp [hmod]
  change numerator K w % 2 = 1
  calc
    _ = (numerator K w.dropLast + 1) % 2 := by
      have ha : numerator K (w.dropLast ++ [K]) = numerator K w.dropLast + 1 := by
        simp [numerator]
      rw [he] at ha
      rw [ha]
    _ = 1 := by rw [Nat.add_mod, ev _ hp]

/-- The level-one membership and limit tests, with their exact E/H height. -/
theorem level_one_height {a : ℕ} {r : Word} (hw : Digits (a :: r)) :
    (IsFusible (Point 1 (a :: r)) ↔ (a :: r).length ≤ a + 2) ∧
    (Limit (Point 1 (a :: r)) ↔ (a :: r).length ≤ a + 1) ∧
    (IsFusible (Point 1 (a :: r)) → hmax (Point 1 (a :: r)) =
      if (a :: r).length = 1 then 2 * endBit (a :: r) + 2
      else endBit (a :: r) + a + 2 - (a :: r).length) := by
  let w := a :: r
  let K := endBit w
  let M := numerator K w
  let x := Point 1 w
  have hw0 : Digits w := hw
  have hne : w ≠ [] := by simp [w]
  have hKr := fun i hi => endBit_bound hw0.1 i hi
  have hk : a ≤ K := hKr a (by simp [w])
  obtain ⟨hpc, hlog⟩ := numerator_stats (K := K) hw.1 hKr
  have hrep : 2 - x = (M : ℚ) / 2 ^ K := by rw [numerator_eq hKr]; unfold x Point; norm_num
  have hodd : M % 2 = 1 := numerator_odd hw.1 hne
  have hpos : 0 < M := by omega
  have hx1 : 1 < x := by
    have h := value_lt hw0.1 hw0.2
    have h1 : bit 0 = 1 := by norm_num [bit]
    rw [h1] at h; unfold x Point; norm_num; linarith
  have hx2 : x < 2 := by unfold x Point; norm_num; linarith [value_pos hne]
  have hM : M ≤ 2 ^ (K + 1) := by
    have e : (M : ℚ) = (2 - x) * 2 ^ K := by rw [hrep]; field_simp
    have h : (M : ℚ) ≤ 2 ^ (K + 1) := by rw [e, pow_succ]; nlinarith
    exact_mod_cast h
  have hF : IsFusible x ↔ w.length ≤ a + 2 := by
    constructor
    · intro h
      have hf := fa_good h hx2 K M hpos hrep
      change pc M = w.length at hpc
      change Nat.log 2 M = K - a at hlog
      rw [fv, hpc, hlog] at hf
      omega
    · intro h
      have hfv : fv M ≤ K + 2 := by
        change pc M = w.length at hpc
        change Nat.log 2 M = K - a at hlog
        rw [fv, hpc, hlog]; omega
      have hf := e_sup K M hpos hM hfv
      rwa [← hrep, sub_sub_cancel] at hf
  have hG : Grid x K := by
    have e : x = 1 + 1 - value w := by unfold x Point; norm_num
    rw [e]; exact gSub (gAdd (gOne _) (gOne _)) (value_grid hKr)
  have hpK : 0 < K := lt_of_lt_of_le (hw.2 a (by simp)) hk
  have hExact : ¬ Grid x (K - 1) := by
    rintro ⟨z, hz⟩
    have hh : (M : ℚ) = 2 ^ K * 2 - 2 * z := by
      have e : (2 : ℚ) ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      have hr := (eq_div_iff (by positivity : (2 : ℚ) ^ K ≠ 0)).mp hrep
      rw [← hr, hz, e]; field_simp
    have hhi : (M : ℤ) = 2 ^ K * 2 - 2 * z := by exact_mod_cast hh
    omega
  have hm_one (hl : w.length = 1) : M = 1 := by
    have hr : r = [] := by simpa [w] using hl
    simp [M, K, w, hr, numerator]
  have height (hf : IsFusible x) :
      hmax x = (if w.length = 1 then 2 * K + 2 else K + a + 2 - w.length) := by
    by_cases hm : M = 1
    · have hx : x = 2 - bit K := by rw [hm] at hrep; push_cast at hrep; linarith
      have hl : w.length = 1 := by have := hpc; change pc M = w.length at this; rw [hm, pc_one] at this; omega
      have hka : K = a := by have := hlog; change Nat.log 2 M = K - a at this; rw [hm, Nat.log_one_right] at this; omega
      rw [hx, if_pos hl]
      exact lemmaH_pow K
    · have hh := lemmaH_paper hf K M hodd (by omega) hrep
      change pc M = w.length at hpc
      change Nat.log 2 M = K - a at hlog
      rw [hpc, hlog] at hh
      rw [if_neg (fun h => hm (hm_one h))]; omega
  change (IsFusible x ↔ w.length ≤ a + 2) ∧ (Limit x ↔ w.length ≤ a + 1) ∧
    (IsFusible x → hmax x = if w.length = 1 then 2 * K + 2 else K + a + 2 - w.length)
  refine ⟨hF, ?_, height⟩
  constructor
  · rintro ⟨hf, _, hns⟩
    have hh := height hf
    obtain ⟨k, hk', hg⟩ := limit_grid x hf (leftLim_of_lim hf (by linarith) hns)
    by_contra! hn
    have h : w.length ≤ a + 2 := hF.mp hf
    rw [if_neg (by omega)] at hh
    exact hExact (gUp hg (by omega))
  · intro h
    have hf := hF.mpr (by omega)
    have hh := height hf
    have hk' : K < hmax x := by split at hh <;> omega
    exact ⟨hf, by linarith, RunLow32.not_succ_of_grid (q := hmax x - 1) (by omega) (gUp hG (by omega))⟩

/-- The level-one membership and limit tests in their original interface. -/
theorem level_one {a : ℕ} {r : Word} (hw : Digits (a :: r)) :
    (IsFusible (Point 1 (a :: r)) ↔ (a :: r).length ≤ a + 2) ∧
    (Limit (Point 1 (a :: r)) ↔ (a :: r).length ≤ a + 1) :=
  ⟨(level_one_height hw).1, (level_one_height hw).2.1⟩

theorem level_one_dominance {a b : ℕ} {x y : Word}
    (hx : Digits (a :: x)) (hy : Digits (b :: y)) (h : Flat (a :: x) (b :: y)) :
    (IsFusible (Point 1 (a :: x)) → IsFusible (Point 1 (b :: y))) ∧
    (FlatStrict (a :: x) (b :: y) → IsFusible (Point 1 (a :: x)) → Limit (Point 1 (b :: y))) ∧
    a + 1 ≤ b + 1 := by
  have h₁ : a ≤ b := h.2 0 (by simp)
  refine ⟨?_, ?_, by omega⟩
  · intro hf
    have := (level_one hx).1.mp hf
    exact (level_one hy).1.mpr (by have := h.1; omega)
  · intro hs hf
    have := (level_one hx).1.mp hf
    apply (level_one hy).2.mpr
    rcases hs.2 with hlt | hlt
    · omega
    · change a < b at hlt
      have := h.1
      omega

/-- Run ends of disjoint open blocks are ordered by the order of their points. -/
theorem cut_order {N x y} (hx : Digits x) (hy : Digits y) (c : Cut N x) (d : Cut N y)
    (hle : Point N x ≤ Point N y) : Z c.W ≤ Z d.W := by
  have xc : c.W < Point N x - 1 ∧ Point N x - 1 < Z c.W := by
    have ho : Ordered (c.pre ++ c.tail) := c.split ▸ hx.1
    have h := cut_locality c (List.pairwise_append.mp ho).2.1 c.tailNonempty c.tailFine
    rwa [← c.split] at h
  have yc : d.W < Point N y - 1 ∧ Point N y - 1 < Z d.W := by
    have ho : Ordered (d.pre ++ d.tail) := d.split ▸ hy.1
    have h := cut_locality d (List.pairwise_append.mp ho).2.1 d.tailNonempty d.tailFine
    rwa [← d.split] at h
  rcases le_or_gt (Z c.W) (Point N y - 1) with h | h
  · exact h.trans yc.2.le
  · have he := run_end_eq c.runStart d.runStart (t := Point N y - 1) (by linarith) h yc.1.le yc.2
    rw [he]

def BlockWeak {N x y} (c : Cut N x) (d : Cut N y) : Prop := Z c.W ≤ Z d.W ∧ Flat c.tail d.tail

def BlockStrict {N x y} (c : Cut N x) (d : Cut N y) : Prop :=
  BlockWeak c d ∧ (Z c.W < Z d.W ∨ FlatStrict c.tail d.tail)

theorem flat_drop {x y : Word} (hx : Ordered x) (h : Flat x y) {a b : ℕ} (hab : a ≤ b) :
    Flat (x.drop a) (y.drop b) := by
  have hlen := h.1
  refine ⟨by simp only [List.length_drop]; omega, ?_⟩
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem?_drop]
  have hib : b + i < y.length := by omega
  have hia : a + i < x.length := by omega
  have hix : b + i < x.length := by omega
  have h₂ : x[a + i] ≤ x[b + i] := by
    rcases hab.lt_or_eq with hab | rfl
    · exact (hx.rel_get_of_lt (a := ⟨a + i, hia⟩) (b := ⟨b + i, hix⟩) (by simpa using hab)).le
    · rfl
  calc
    _ = x[a + i] := by simp [List.getElem?_eq_getElem hia]
    _ ≤ x[b + i] := h₂
    _ = x[b + i]?.getD 0 := by simp [List.getElem?_eq_getElem hix]
    _ ≤ y[b + i]?.getD 0 := h.2 _ hib

/-- I2(1), given exactly the lower-level rank comparison. A rise anywhere in the
    common cut prefix implies strictness once flat dominance holds. -/
theorem flat_to_block {N x y} (hx : Digits x) (hy : Digits y) (c : Cut N x) (d : Cut N y)
    (h : Flat x y) (hr : c.pre.length ≤ d.pre.length) :
    BlockWeak c d ∧
      ((FlatStrict x y ∨ ∃ i < min c.pre.length d.pre.length,
          x[i]?.getD 0 < y[i]?.getD 0) → BlockStrict c d) := by
  have hle := flat_value h
  have hz := cut_order hx hy c d (by unfold Point; linarith)
  have dx : x.drop c.pre.length = c.tail := (congrArg (List.drop c.pre.length) c.split).trans List.drop_left
  have dy : y.drop d.pre.length = d.tail := (congrArg (List.drop d.pre.length) d.split).trans List.drop_left
  have ht := flat_drop hx.1 h hr
  rw [dx, dy] at ht
  refine ⟨⟨hz, ht⟩, fun hs => ⟨⟨hz, ht⟩, ?_⟩⟩
  rcases hz.lt_or_eq with hz | hz
  · exact Or.inl hz
  have pc : Ordered (c.pre ++ c.tail) := c.split ▸ hx.1
  have pd : Ordered (d.pre ++ d.tail) := d.split ▸ hy.1
  have hp := value_injective (List.pairwise_append.mp pc).1 (List.pairwise_append.mp pd).1
    (by rw [c.prefixValue, d.prefixValue, hz])
  right
  refine ⟨ht, ?_⟩
  have hlx := congrArg List.length c.split
  have hly := congrArg List.length d.split
  rw [List.length_append] at hlx hly
  have hlp := congrArg List.length hp
  rcases hs with ⟨_, hs | hs⟩ | ⟨i, hi, hxy⟩
  · exact Or.inl (by omega)
  · have hne : c.pre ≠ [] := by
      intro hn
      have hh := c.last
      simp [hn] at hh
      have := SE1.hmax_pos c.runStart.1 c.runStart.2.1
      omega
    cases he : c.pre with
    | nil => contradiction
    | cons k p =>
      have hsx : startBit x = k := (congrArg startBit c.split).trans (by rw [he]; rfl)
      have hsy : startBit y = k := (congrArg startBit d.split).trans (by rw [← hp, he]; rfl)
      rw [hsx, hsy] at hs; omega
  · have hi' : i < c.pre.length := by omega
    have hi'' : i < d.pre.length := by omega
    have hx' : x[i]? = c.pre[i]? := by
      conv_lhs => arg 1; rw [c.split]
      exact List.getElem?_append_left hi'
    have hy' : y[i]? = d.pre[i]? := by
      conv_lhs => arg 1; rw [d.split]
      exact List.getElem?_append_left hi''
    rw [hx', hy', hp] at hxy; omega

def survivor (s : ℕ) (r : Word) : Word := (r.drop s).map (· - s)

def edited (pre : Word) (t : ℕ) (r : Word) (s : ℕ) : Word := pre ++ (t - s) :: survivor s r

theorem ordered_survivor {t s : ℕ} {r : Word} (h : Ordered (t :: r)) (hs : s ≤ t) :
    Ordered ((t - s) :: survivor s r) ∧ ∀ i ∈ survivor s r, t - s < i := by
  obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
  have horder : Ordered (survivor s r) := by
    unfold survivor Ordered
    rw [List.pairwise_map]
    exact (h₂.drop (i := s)).imp_of_mem (fun {a b} ha hb hab => by
      have := h₁ a (List.mem_of_mem_drop ha)
      have := h₁ b (List.mem_of_mem_drop hb)
      omega)
  have hf : ∀ i ∈ survivor s r, t - s < i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := h₁ j (List.mem_of_mem_drop hj)
    omega
  exact ⟨List.pairwise_cons.mpr ⟨hf, horder⟩, hf⟩

private theorem survivor_next (k : ℕ) (r : Word) :
    survivor (k + 1) r = ((survivor k r).drop 1).map (· - 1) := by
  unfold survivor
  rw [← List.map_drop, List.drop_drop, List.map_map]
  exact List.map_congr_left (fun i _ => (Nat.sub_sub i k 1).symm)

/-- Holding the original cut fixed, each interior step drops the next bit and shifts by one.
    `k ≤ t - p` includes the last step, which carries into the prefix. -/
theorem block_walk {N w} (c : Cut N w) {t : ℕ} {r : Word} (ht : c.tail = t :: r)
    (ho : Ordered c.tail) {k : ℕ} (hk : k ≤ t - hmax c.W) (hr : k < r.length) :
    Walk k (Point N w) (Point N (edited c.pre t r k)) := by
  have htW := c.tailFine t (by simp [ht])
  rw [ht] at ho
  induction k with
  | zero =>
    have he : edited c.pre t r 0 = w := by simp [edited, survivor, c.split, ht]
    rw [he]; exact .refl _
  | succ k ih =>
    have hwalk := ih (by omega) (by omega)
    have horder := ordered_survivor ho (show k ≤ t by omega)
    have hlen : 2 ≤ (survivor k r).length := by simp [survivor]; omega
    obtain ⟨u, z, rest, hsurv⟩ : ∃ u z rest, survivor k r = u :: z :: rest := by
      cases he : survivor k r with
      | nil => simp [he] at hlen
      | cons u rest =>
        cases rest with
        | nil => simp [he] at hlen
        | cons z rest => exact ⟨u, z, rest, rfl⟩
    let hc : Cut N (edited c.pre t r k) :=
      ⟨c.W, c.pre, (t - k) :: survivor k r, c.runStart, c.lower, c.upper, rfl,
        c.prefixValue, c.prefixGrid, c.last, by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · omega
          · have := horder.2 i hi; omega,
        by simp⟩
    have htail : hc.tail = (t - k) :: u :: (z :: rest) := by dsimp [hc]; rw [hsurv]
    obtain ⟨_, hwin, heq⟩ := window_from_tail hc htail horder.1
    obtain ⟨hlo, hhi⟩ := hwin (by simp)
    let v := Z c.W - bit (t - k - 1)
    have hvb := (predecessor_first_bit hc htail horder.1 (by simp)).1
    change IsBase (Point N (edited c.pre t r k)) v at hvb
    have hv0 : 0 < v := by
      unfold v
      have he := Cell.two_gapOf c.W
      have hle := bit_le (show hmax c.W ≤ t - k - 1 by omega)
      unfold Z
      linarith [c.runStart.2.1]
    have hstep := Interior.step hvb.1 hv0 hlo hhi
    have htarget : Point N (edited c.pre t r (k + 1)) =
        (N : ℚ) + 1 - (value hc.pre + bit (t - k - 1) + value ((z :: rest).map (· - 1))) := by
      unfold Point
      rw [edited, survivor_next, hsurv, List.drop_succ_cons, List.drop_zero, value_append, value_cons, Nat.sub_sub]
      dsimp [hc]; ring
    rw [heq, ← htarget] at hstep
    exact .snoc hwalk hstep

/-- A short tail hits a bottom before exiting its block. -/
theorem block_stops {N w} (c : Cut N w) {t : ℕ} {r : Word} (ht : c.tail = t :: r)
    (ho : Ordered c.tail) (hr : r ≠ []) (hs : r.length ≤ t - hmax c.W) :
    ∃ q, Walk (r.length - 1) (Point N w) q ∧ Bottom q ∧ Limit q := by
  let k := r.length - 1
  have hlen := List.length_pos_iff.mpr hr
  have htW := c.tailFine t (by simp [ht])
  have hk : k < r.length := by dsimp [k]; omega
  have hk' : k < t - hmax c.W := by dsimp [k]; omega
  have hwalk := block_walk c ht ho hk'.le hk
  have ho' : Ordered (t :: r) := ht ▸ ho
  have horder := ordered_survivor ho' (show k ≤ t by omega)
  have hSurvLen : (survivor k r).length = 1 := by simp [survivor, k]; omega
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hSurvLen
  let d : Cut N (edited c.pre t r k) :=
    ⟨c.W, c.pre, (t - k) :: survivor k r, c.runStart, c.lower, c.upper, rfl,
      c.prefixValue, c.prefixGrid, c.last, by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := horder.2 i hi; omega,
      by simp⟩
  have htail : d.tail = [t - k, u] := by dsimp [d]; rw [hu]
  obtain ⟨hB, _, _⟩ := window_from_tail d htail horder.1
  have he := hB rfl
  let v := Z c.W - bit (t - k - 1)
  have hvF : IsFusible v := (one_bit_on_run c.runStart.1 (show hmax c.W ≤ t - k - 1 by omega)).1
  have hv0 : 0 < v := by
    unfold v
    have he' := Cell.two_gapOf c.W
    have hle := bit_le (show hmax c.W ≤ t - k - 1 by omega)
    unfold Z
    linarith [c.runStart.2.1]
  refine ⟨_, hwalk, ⟨v, u - (t - k) - 1 + 1, hvF, he⟩, ?_⟩
  rw [he]
  exact edge_limit hvF hv0 _

/-- A long tail exits after exactly `t - p` steps and retains the stated shifted suffix. -/
theorem block_exits {N w} (c : Cut N w) {t : ℕ} {r : Word} (ht : c.tail = t :: r)
    (ho : Ordered c.tail) (hs : t - hmax c.W < r.length) :
    let s := t - hmax c.W
    Walk s (Point N w) (c.W + 1 - value (survivor s r)) := by
  let s := t - hmax c.W
  have hwalk := block_walk c ht ho (k := s) le_rfl hs
  have hp := c.tailFine t (by simp [ht])
  have hn : t - s = hmax c.W := by unfold s; omega
  have he : Point N (edited c.pre t r s) = c.W + 1 - value (survivor s r) := by
    unfold Point
    rw [edited, value_append, value_cons, hn, c.prefixValue]
    have e := Cell.two_gapOf c.W
    unfold Z
    linarith
  rw [he] at hwalk
  exact hwalk

theorem pc_carry {M : ℕ} (h : M % 2 = 1) : pc (M + 1) ≤ pc M := by
  rw [pc_rec M, pc_rec (M + 1), h]
  have he : (M + 1) / 2 = M / 2 + 1 := by omega
  have hzero : (M + 1) % 2 = 0 := by omega
  rw [he, hzero, Nat.add_zero]
  simpa [pc_one] using pc_add (M / 2) 1

private theorem pc_numerator {K : ℕ} {w : Word} (ho : Ordered w) (hf : ∀ i ∈ w, i ≤ K) :
    pc (numerator K w) = w.length := by
  cases w with
  | nil => simp [numerator, pc_zero]
  | cons a r => exact (numerator_stats ho hf).1

/-- Word for the carried prefix, with the exact length bound needed by the rank debit. -/
theorem carried_prefix {N w} (c : Cut N w) (hO : Ordered c.pre) (h : (N : ℚ) - 1 < c.W) :
    ∃ e : Word, Digits e ∧ value e = (N : ℚ) - c.W ∧
      (∀ i ∈ e, i ≤ hmax c.W) ∧ e.length ≤ c.pre.length := by
  let p := hmax c.W
  have hz : Z c.W = c.W + bit p := by unfold Z p; rw [Cell.two_gapOf]
  have hpreNe : c.pre ≠ [] := by
    intro hnil
    have hh := c.last
    simp [hnil] at hh
    have := SE1.hmax_pos c.runStart.1 c.runStart.2.1
    omega
  have hc0 : 0 ≤ (N : ℚ) - c.W := by linarith [c.upper, bit_pos p]
  have hc1 : (N : ℚ) - c.W < bit 0 := by
    rw [show bit 0 = 1 by norm_num [bit]]; linarith
  have hgp : Grid ((N : ℚ) - c.W) p := by
    have hG : Grid (N : ℚ) p := ⟨N * (2 ^ p : ℕ), by push_cast; field_simp⟩
    exact gSub hG (fusH_hmax c.runStart.1).dyadic_self
  obtain ⟨e, he, hv, hi⟩ := digits_of_grid p 0 _ (by simpa using hgp) hc0 hc1
  have hf : ∀ i ∈ e, i ≤ p := fun i hi' => by simpa using (hi i hi').2
  refine ⟨e, ⟨he, fun i hi' => (hi i hi').1⟩, hv, hf, ?_⟩
  have hpre := numerator_eq c.prefixGrid
  have hval := numerator_eq hf
  rw [c.prefixValue, hz] at hpre
  rw [hv] at hval
  have heq : numerator p e = numerator p c.pre + 1 := by
    have h' : (numerator p e : ℚ) = (numerator p c.pre : ℚ) + 1 := by
      have h' : (numerator p e : ℚ) / 2 ^ p = ((numerator p c.pre : ℚ) + 1) / 2 ^ p := by
        rw [add_div]
        change _ = (numerator (hmax c.W) c.pre : ℚ) / 2 ^ hmax c.W + bit p
        rw [hval, hpre]; ring
      exact (div_left_inj' (by positivity : (2 : ℚ) ^ p ≠ 0)).mp h'
    exact_mod_cast h'
  have hodd := numerator_odd hO hpreNe
  rw [c.last] at hodd
  rw [← pc_numerator he hf, heq, ← pc_numerator hO c.prefixGrid]
  exact pc_carry hodd

def Valid (w : Word) : Prop := Digits w ∧ w ≠ []

theorem point_bounds {N : ℕ} {w : Word} (h : Valid w) : (N : ℚ) < Point N w ∧ Point N w < (N : ℚ) + 1 := by
  have h₁ := value_lt h.1.1 h.1.2
  have h₂ := value_pos h.2
  rw [show bit 0 = 1 by norm_num [bit]] at h₁
  unfold Point; constructor <;> linarith

/-- Ψ, after carrying the old prefix plus its last bit. The lower-level branch discards
    the entire prefix; the other keeps the (uniquely determined) carried word. -/
def BlockOutput {N w} (c : Cut N w) (r : Word) (s M : ℕ) (u : Word) : Prop :=
  (c.W = (N : ℚ) - 1 ∧ M = N - 1 ∧ u = survivor s r) ∨
  ((N : ℚ) - 1 < c.W ∧ M = N ∧ ∃ e : Word, Digits e ∧
    value e = value c.pre + bit (hmax c.W) ∧ (∀ i ∈ e, i ≤ hmax c.W) ∧
    u = e ++ survivor s r)

/-- Exact block exit, including both possible output levels. -/
theorem exact_exit {N w} (hN : 2 ≤ N) (hw : Digits w) (c : Cut N w) {t : ℕ} {r : Word}
    (ht : c.tail = t :: r) (hl : t - hmax c.W < r.length) :
    let s := t - hmax c.W
    ∃ M u, 1 ≤ M ∧ M ≤ N ∧ Valid u ∧ u.length < w.length ∧
      BlockOutput c r s M u ∧ Walk s (Point N w) (Point M u) := by
  let s := t - hmax c.W
  have hOo : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1
  have ho := (List.pairwise_append.mp hOo).2.1
  have hwalk := block_exits c ht ho hl
  have hp := c.tailFine t (by simp [ht])
  have hs : 0 < s := by dsimp [s]; omega
  have hord := ordered_survivor (ht ▸ ho) (show s ≤ t by dsimp [s]; omega)
  have hfin : ∀ i ∈ survivor s r, hmax c.W < i := by
    have he : t - s = hmax c.W := by dsimp [s]; omega
    simpa only [he] using hord.2
  have hv : Valid (survivor s r) := by
    refine ⟨⟨(List.pairwise_cons.mp hord.1).2, fun i hi => by have := hfin i hi; omega⟩, ?_⟩
    apply List.length_pos_iff.mp
    simp only [survivor, List.length_map, List.length_drop]; omega
  have hlen := congrArg List.length (c.split.trans (congrArg (c.pre ++ ·) ht))
  simp only [List.length_append, List.length_cons] at hlen
  have hsurvlen : (survivor s r).length = r.length - s := by simp [survivor]
  rcases c.lower.eq_or_lt with h0 | h1
  · have he : Point (N - 1) (survivor s r) = c.W + 1 - value (survivor s r) := by
      rw [Point, Nat.cast_sub (by omega), ← h0]; simp
    refine ⟨N - 1, _, by omega, by omega, hv, by omega, Or.inl ⟨h0.symm, rfl, rfl⟩, ?_⟩
    rw [he]; exact hwalk
  · obtain ⟨e, he, hval, hgrid, hle⟩ := carried_prefix c (List.pairwise_append.mp hOo).1 h1
    have hU : Valid (e ++ survivor s r) := by
      refine ⟨⟨List.pairwise_append.mpr ⟨he.1, hv.1.1, fun i hi j hj => (hgrid i hi).trans_lt (hfin j hj)⟩,
        ?_⟩, by simp [hv.2]⟩
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact he.2 i hi
      · exact hv.1.2 i hi
    have hZ : Z c.W = c.W + bit (hmax c.W) := by unfold Z; rw [Cell.two_gapOf]
    refine ⟨N, e ++ survivor s r, by omega, le_rfl, hU, ?_,
      Or.inr ⟨h1, rfl, e, he, ?_, hgrid, rfl⟩, ?_⟩
    · rw [List.length_append, hsurvlen]; omega
    · rw [hval, c.prefixValue, hZ]; ring
    · have heq : Point N (e ++ survivor s r) = c.W + 1 - value (survivor s r) := by
        unfold Point; rw [value_append, hval]; ring
      rw [heq]
      exact hwalk

/-- The failed-transcript rank. Each step charges all digits it removed, including those
    removed by a carry; all surviving ranks retain their order. -/
inductive Failure : ℕ → Word → ℕ → ℕ → Word → Prop where
  | leaf {a : ℕ} {r : Word} : a + 2 < (a :: r).length → Failure 1 (a :: r) (a + 1) 0 (a :: r)
  | exit {N M : ℕ} {w u r leaf : Word} {t B S : ℕ} (c : Cut N w) :
      2 ≤ N → ¬ IsFusible (Point N w - 1) → c.tail = t :: r → t - hmax c.W < r.length →
      BlockOutput c r (t - hmax c.W) M u →
      Failure M u B S leaf →
      Failure N w (w.length - u.length + B) (S + (t - hmax c.W)) leaf

/-- Either the exact interior dynamics hit a bottom (or an accepted level-one leaf),
    or their failed transcript has an excess-bit leaf. -/
theorem classified {N : ℕ} (hN : 1 ≤ N) {w : Word} (hw : Valid w) :
    (∃ q k, Walk k (Point N w) q ∧ (Limit q ∨ ∃ v : Word, Valid v ∧ q = Point 1 v ∧ IsFusible q)) ∨
    ∃ B S leaf, Failure N w B S leaf := by
  let A (w : Word) := ∀ N : ℕ, 1 ≤ N → Valid w →
    (∃ q k, Walk k (Point N w) q ∧ (Limit q ∨ ∃ v : Word, Valid v ∧ q = Point 1 v ∧ IsFusible q)) ∨
    ∃ B S leaf, Failure N w B S leaf
  suffices h : A w from h N hN hw
  refine (measure (fun w : Word => w.length)).wf.induction w ?_
  intro w ih N hN hw
  by_cases nh : N = 1
  · subst N
    cases w with
    | nil => exact (hw.2 rfl).elim
    | cons a r =>
      rcases le_or_gt (a :: r).length (a + 2) with h | h
      · exact Or.inl ⟨_, 0, .refl _, Or.inr ⟨a :: r, hw, rfl, (level_one hw.1).1.mpr h⟩⟩
      · exact Or.inr ⟨_, _, _, .leaf h⟩
  have hN2 : 2 ≤ N := by omega
  by_cases ht : IsFusible (Point N w - 1)
  · have ht' := add_one_limit ht
    have he : Point N w - 1 + 1 = Point N w := by ring
    exact Or.inl ⟨_, 0, .refl _, Or.inl (he ▸ ht')⟩
  · obtain ⟨c⟩ := geometric_cut hN2 hw.1 hw.2 ht
    obtain ⟨a, r, hr⟩ : ∃ a r, c.tail = a :: r := by
      cases he : c.tail with
      | nil => exact (c.tailNonempty he).elim
      | cons a r => exact ⟨a, r, rfl⟩
    have ho : Ordered c.tail := by
      have h : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1.1
      exact (List.pairwise_append.mp h).2.1
    have hrne : r ≠ [] := by
      have h := cut_tail_two c ht
      rw [hr, List.length_cons] at h
      exact List.length_pos_iff.mp (by omega)
    rcases le_or_gt r.length (a - hmax c.W) with h | h
    · obtain ⟨q, hq, _, hL⟩ := block_stops c hr ho hrne h
      exact Or.inl ⟨_, _, hq, Or.inl hL⟩
    · obtain ⟨M, u, hM, _, hu, hlen, hOut, hh⟩ := exact_exit hN2 hw.1 c hr h
      rcases ih u hlen M hM hu with ⟨q, k, hq, hStop⟩ | ⟨B, S, leaf, hFail⟩
      · exact Or.inl ⟨q, _, hh.append hq, hStop⟩
      · exact Or.inr ⟨_, _, _, .exit c hN2 ht hr h hOut hFail⟩

theorem BlockOutput.unique {N w} {c : Cut N w} {r s M M' u u'}
    (h : BlockOutput c r s M u) (h' : BlockOutput c r s M' u') : M = M' ∧ u = u' := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨hW, rfl, e, he, hv, _, rfl⟩ <;>
    rcases h' with ⟨hW', rfl, rfl⟩ | ⟨hW', rfl, e', he', hv', _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · linarith
  · linarith
  · have h := value_injective he.1 he'.1 (hv.trans hv'.symm)
    exact ⟨rfl, by rw [h]⟩

theorem Failure.trace {N w B S leaf} (h : Failure N w B S leaf) (hw : Valid w) :
    0 < B ∧ B < w.length ∧ Valid leaf ∧ Walk S (Point N w) (Point 1 leaf) ∧
      startBit leaf + 2 < leaf.length := by
  induction h with
  | leaf h => exact ⟨by omega, by omega, hw, .refl _, h⟩
  | @exit N M w u r leaf t B S c hN ht htail hlong hOut hf ih =>
    obtain ⟨M', u', _, _, hu', hlen, hout', hwalk⟩ := exact_exit hN hw.1 c htail hlong
    have ⟨rfl, rfl⟩ := hOut.unique hout'
    obtain ⟨hb, hb', hl, hh, hfine⟩ := ih hu'
    refine ⟨by omega, by omega, hl, ?_, hfine⟩
    rw [Nat.add_comm]
    exact hwalk.append hh

theorem Failure.nonfusible {N w B S leaf P} (h : Failure N w B S leaf) (hw : Valid w)
    (hIH : IH P) (hP : Point N w < P) : ¬ IsFusible (Point N w) := by
  obtain ⟨_, _, hL, hwalk, hbudget⟩ := h.trace hw
  intro hf
  have ht := (hwalk.forward hIH hP hf).1
  cases leaf with
  | nil => exact hL.2 rfl
  | cons a r => have hl := (level_one hL.1).1.mp ht; exact (not_le_of_gt hbudget) hl

theorem Failure.exists_of_nonfusible {N w} (hN : 1 ≤ N) (hw : Valid w)
    (hn : ¬ IsFusible (Point N w)) : ∃ B S leaf, Failure N w B S leaf := by
  rcases classified hN hw with ⟨q, k, hh, h | ⟨v, hv, he, h⟩⟩ | h
  · exact (hn (hh.inverse h.1)).elim
  · exact (hn (hh.inverse h)).elim
  · exact h

private theorem rank_spacing {w : Word} (hw : Ordered w) (i d : ℕ) (h : i + d < w.length) :
    w[i]?.getD 0 + d ≤ w[i + d]?.getD 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ : i + d < w.length := by omega
    have hroom : i + (d + 1) < w.length := h
    have hlt : w[i + d]?.getD 0 < w[i + (d + 1)]?.getD 0 := by
      rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem hroom]
      exact hw.rel_get_of_lt (a := ⟨i + d, h₁⟩) (b := ⟨i + (d + 1), hroom⟩) (by
        change i + d < i + (d + 1); omega)
    have hle := ih h₁
    omega

def suffix (w : Word) (s : ℕ) : Word := (w.drop (s + 1)).map (· - s)

theorem suffix_cons (t : ℕ) (r : Word) (s : ℕ) : suffix (t :: r) s = survivor s r := rfl

theorem suffix_flat {x y : Word} {a b : ℕ} (hx : Ordered x) (h : Flat x y) (hab : a ≤ b) :
    Flat (suffix x a) (suffix y b) := by
  have hlen := h.1
  refine ⟨by simp only [suffix, List.length_map, List.length_drop]; omega, ?_⟩
  intro i hi
  simp only [suffix, List.length_map, List.length_drop] at hi
  have hj : b + 1 + i < y.length := by omega
  have hk : a + 1 + i < x.length := by omega
  have hjx : b + 1 + i < x.length := by omega
  have he : a + 1 + i + (b - a) = b + 1 + i := by omega
  have hspan := rank_spacing hx (a + 1 + i) (b - a) (by rwa [he])
  rw [he] at hspan
  have hcomp := h.2 _ hj
  simp only [suffix, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at *
  omega

theorem suffix_strict {x y : Word} {a b : ℕ} (hx : Ordered x) (h : Flat x y) (hab : a ≤ b)
    (hl : b + 1 < y.length) (hs : y.length < x.length ∨ a < b) :
    FlatStrict (suffix x a) (suffix y b) := by
  have hlen := h.1
  exact ⟨suffix_flat hx h hab, Or.inl (by simp only [suffix, List.length_map, List.length_drop]; omega)⟩

/-- In different blocks only the target steps. Its surviving suffix is shorter and
    strictly later than the source tail, with no comparison of the carry digits needed. -/
theorem suffix_target_only {x y : Word} {b : ℕ} (hx : Ordered x) (h : Flat x y)
    (hl : b + 1 < y.length) :
    (suffix y b).length < x.length ∧ ∀ i < (suffix y b).length,
      x[i]?.getD 0 < (suffix y b)[i]?.getD 0 := by
  have hlen := h.1
  refine ⟨by simp only [suffix, List.length_map, List.length_drop]; omega, ?_⟩
  intro i hi
  simp only [suffix, List.length_map, List.length_drop] at hi
  have hj : b + 1 + i < y.length := by omega
  have he : i + (b + 1) = b + 1 + i := by omega
  have hs := rank_spacing hx i (b + 1) (by rw [he]; omega)
  rw [he] at hs
  have hc := h.2 _ hj
  simp only [suffix, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some] at *
  omega

/-- The cutoff required for replay is the *whole lower level*, not the candidate target. -/
def CutReplay : Prop :=
  ∀ (P : ℚ) (N : ℕ), 2 ≤ N → (N : ℚ) < P → IH P →
  ∀ (w : Word), Valid w → ¬ IsFusible (Point N w - 1) →
  ∀ (c : Cut N w) (B S : ℕ) (leaf : Word), Failure (N - 1) w B S leaf →
    c.pre.length = B ∧
    endBit c.pre = leaf[startBit leaf]?.getD 0 + S

/-- I2(2), on the block domain and on the whole flat domain. Forward extraction is
    restricted to a fusible source below P; the target is allowed to be the paired successor.
    The extra strict-prefix case belongs to `flat_to_block`, not to `FlatStrict`. -/
def DominanceAt (P : ℚ) (N : ℕ) : Prop :=
  (∀ x y : Word, Valid x → Valid y → Point N x < P → IsFusible (Point N x) →
    (Flat x y → IsFusible (Point N y)) ∧ (FlatStrict x y → Limit (Point N y))) ∧
  (∀ x y : Word, Valid x → Valid y → Point N x < P → IsFusible (Point N x) →
    ¬ IsFusible (Point N x - 1) → ¬ IsFusible (Point N y - 1) →
    ∀ (c : Cut N x) (d : Cut N y),
      (BlockWeak c d → IsFusible (Point N y)) ∧ (BlockStrict c d → Limit (Point N y)))

/-- I3 on both domains. The flat clause at the lower level feeds I2(1) at the next one. -/
def RankAt (N : ℕ) : Prop :=
  (∀ x y : Word, Valid x → Valid y → Flat x y →
    ∀ B C S T l m, Failure N x B S l → Failure N y C T m → B ≤ C) ∧
  (∀ x y : Word, Valid x → Valid y →
    ∀ (c : Cut N x) (d : Cut N y), BlockWeak c d →
    ∀ B C S T l m, Failure N x B S l → Failure N y C T m → B ≤ C)

/-- I2(1) follows precisely from the lower-level failed-rank comparison and cut replay. -/
theorem I2_one_of_lower {P : ℚ} {N : ℕ} (hN : 2 ≤ N) (hP : (N : ℚ) < P) (hIH : IH P)
    (hReplay : CutReplay) (hRank : RankAt (N - 1)) {x y : Word} (hx : Valid x) (hy : Valid y)
    (hxn : ¬ IsFusible (Point N x - 1)) (hyn : ¬ IsFusible (Point N y - 1))
    (c : Cut N x) (d : Cut N y) (h : Flat x y) :
    BlockWeak c d ∧
      ((FlatStrict x y ∨ ∃ i < min c.pre.length d.pre.length,
          x[i]?.getD 0 < y[i]?.getD 0) → BlockStrict c d) := by
  have he (v : Word) : Point N v - 1 = Point (N - 1) v := by
    simp only [Point, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  rw [he] at hxn hyn
  obtain ⟨B, S, l, hl⟩ := Failure.exists_of_nonfusible (by omega : 1 ≤ N - 1) hx hxn
  obtain ⟨C, T, m, hm⟩ := Failure.exists_of_nonfusible (by omega : 1 ≤ N - 1) hy hyn
  have hB := (hReplay P N hN hP hIH x hx (he x ▸ hxn) c B S l hl).1
  have hC := (hReplay P N hN hP hIH y hy (he y ▸ hyn) d C T m hm).1
  exact flat_to_block hx.1 hy.1 c d h (by rw [hB, hC]; exact hRank.1 x y hx hy h B C S T l m hl hm)

theorem cut_bounds {N w} (hw : Digits w) (c : Cut N w) :
    c.W < Point N w - 1 ∧ Point N w - 1 < Z c.W := by
  have h : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1
  have hh := cut_locality c (List.pairwise_append.mp h).2.1 c.tailNonempty c.tailFine
  rwa [← c.split] at hh

theorem run_has_no_limit {W y : ℚ} (hW : IsFusible W) (hy : Limit y) (h₁ : W < y) (h₂ : y < Z W) : False := by
  change y < W + 2 * gapOf W at h₂
  rw [Cell.two_gapOf] at h₂
  obtain ⟨j, hj, -⟩ := run_char hW hy.1 h₁.le h₂
  change y = sj W j at hj
  cases j with
  | zero => rw [sj_zero] at hj; exact (ne_of_gt h₁) hj
  | succ j => exact hy.2.2 (hj ▸ run_point_succ' hW j)

theorem limit_above_run {W l : ℚ} (hW : Limit W) (hl : Limit l) (h : W < l) : Z W ≤ l :=
  le_of_not_gt (run_has_no_limit hW.1 hl h)

/-- Among prefixes of one word, weight order implies length order. -/
theorem prefix_length_of_value_le {w a b x y : Word}
    (ha : w = a ++ x) (hb : w = b ++ y) (h : value a ≤ value b) : a.length ≤ b.length := by
  by_contra! hh
  have h₁ : w.take b.length = b := (congrArg (List.take b.length) hb).trans List.take_left
  have h₂ : w.take b.length = a.take b.length :=
    (congrArg (List.take b.length) ha).trans (List.take_append_of_le_length hh.le)
  have hv := congrArg value (List.take_append_drop b.length a)
  have hne : a.drop b.length ≠ [] := List.length_pos_iff.mp (by simp; omega)
  rw [value_append, ← h₂, h₁] at hv
  linarith [value_pos hne]

/-- A distinct-block comparison after stepping only the target. The source is below
    the edited target because its end is at most the target's run start, and its
    tail has greater weight than the edited suffix. -/
theorem cross_block_step {N x y u} (hx : Digits x) (hu : Valid u) (c : Cut N x) (d : Cut N y)
    (h : BlockWeak c d) (hd : Z c.W < Z d.W) {t : ℕ} {r : Word} (ht : d.tail = t :: r)
    (hl : t - hmax d.W < r.length) (ho : BlockOutput d r (t - hmax d.W) N u)
    (e' : Cut N u) : BlockStrict c e' := by
  let s := t - hmax d.W
  have hz : Z c.W ≤ d.W := by
    apply le_of_not_gt
    intro hW
    exact run_has_no_limit d.runStart.1 (SE1.runlim_ns c.runStart.1) hW hd
  have hN : (N : ℚ) - 1 < d.W := by
    have h₀ := Cell.gapOf_pos c.W
    change Z c.W ≤ d.W at hz
    unfold Z at hz
    linarith [c.lower]
  rcases ho with ⟨heq, _, _⟩ | ⟨_, _, carried, hcW, hC, _, heU⟩
  · linarith
  have hxO : Ordered c.tail := by
    have h' : Ordered (c.pre ++ c.tail) := c.split ▸ hx.1
    exact (List.pairwise_append.mp h').2.1
  have hlong : s + 1 < d.tail.length := by rw [ht]; simp; exact hl
  obtain ⟨hshort, hpointwise⟩ := suffix_target_only hxO h.2 hlong
  rw [ht, suffix_cons] at hshort hpointwise
  have hf : Flat c.tail (survivor s r) := ⟨hshort.le, fun i hi => (hpointwise i hi).le⟩
  have hval : value (survivor s r) < value c.tail := by
    -- Spend the extra source bit: compare only the initial common ranks.
    have hTake : Flat (c.tail.take (survivor s r).length) (survivor s r) := by
      refine ⟨by simp; omega, ?_⟩
      intro i hi
      simpa [List.getElem?_take, hi] using hf.2 i hi
    have hV := flat_value hTake
    have hExtra : c.tail.drop (survivor s r).length ≠ [] := List.length_pos_iff.mp (by
      simp only [List.length_drop]; omega)
    have heq := congrArg value (List.take_append_drop (survivor s r).length c.tail)
    rw [value_append] at heq
    linarith [value_pos hExtra]
  have heq : Point N u = d.W + 1 - value (survivor s r) := by
    rw [Point, heU, value_append, hC, d.prefixValue]
    have he := Cell.two_gapOf d.W
    unfold Z
    linarith
  have hxu : Point N x < Point N u := by rw [heq, cut_value c]; linarith
  have hnewZ := cut_order hx hu.1 c e' hxu.le
  have hnewZ' : Z e'.W ≤ d.W := by
    have hb := cut_bounds hu.1 e'
    have hval0 := value_nonneg (survivor s r)
    have hW : e'.W < d.W := by linarith
    exact limit_above_run e'.runStart d.runStart hW
  have hpreVal : value carried ≤ value e'.pre := by
    rw [hC, d.prefixValue, e'.prefixValue]
    have he := Cell.two_gapOf d.W
    unfold Z at *
    linarith
  have hpreLen := prefix_length_of_value_le heU e'.split hpreVal
  have hTail := (congrArg (List.drop e'.pre.length) e'.split).trans List.drop_left
  have hSurv := (congrArg (List.drop carried.length) heU).trans List.drop_left
  have hdrop : (survivor s r).drop (e'.pre.length - carried.length) = e'.tail := by
    rw [← hSurv, List.drop_drop, Nat.add_sub_of_le hpreLen, hTail]
  have hb := flat_drop hxO hf (a := 0) (b := e'.pre.length - carried.length) (by omega)
  rw [List.drop_zero, hdrop] at hb
  refine ⟨⟨hnewZ, hb⟩, Or.inr ⟨hb, Or.inl ?_⟩⟩
  rw [← hdrop, List.length_drop]; omega

theorem base_unique {q a b : ℚ} (ha : IsBase q a) (hb : IsBase q b) : a = b :=
  le_antisymm (hb.2.2 _ ha.1 ha.2.1) (ha.2.2 _ hb.1 hb.2.1)

theorem base_edges {v q : ℚ} {n : ℕ} (hv : IsFusible v) (hlo : edge v n ≤ q) (hhi : q < edge v (n + 1)) :
    IsBase q v := by
  have h₁ : v + 1 ≤ edge v n := by
    rw [← edge_zero]
    exact (edge_strict v).monotone (Nat.zero_le _)
  have h₂ : edge v (n + 1) < S v + 1 := by unfold edge; linarith [div_pos (Cell.gapOf_pos v) (by positivity : (0 : ℚ) < 2 ^ (n + 1))]
  exact ⟨hv, by linarith, fun z hz hzq => by
    by_contra! hn
    exact (succ_eq hv).2 z hz ⟨hn, show z < S v by linarith⟩⟩

theorem bottom_iff_two {N w} (hw : Digits w) (c : Cut N w) (hf : ¬ IsFusible (Point N w - 1)) :
    Bottom (Point N w) ↔ c.tail.length = 2 := by
  have h := cut_tail_two c hf
  have ho : Ordered c.tail := by
    have h' : Ordered (c.pre ++ c.tail) := c.split ▸ hw.1
    exact (List.pairwise_append.mp h').2.1
  obtain ⟨t, u, r, ht⟩ : ∃ t u r, c.tail = t :: u :: r := by
    cases he : c.tail with
    | nil => simp [he] at h
    | cons a b =>
      cases b with
      | nil => simp [he] at h
      | cons b r => exact ⟨a, b, r, rfl⟩
  let v := Z c.W - bit (t - 1)
  let n := u - t - 1
  obtain ⟨hbt, hwi, _⟩ := window_from_tail c ht ho
  have hb := (predecessor_first_bit c ht ho (by simp)).1
  change IsBase (Point N w) v at hb
  constructor
  · rintro ⟨b, k, hbF, he⟩
    have hb' : IsBase (Point N w) b := base_edges hbF he.ge (he.symm ▸ edge_strict b (Nat.lt_succ_self k))
    have hab := base_unique hb hb'
    by_cases hr : r = []
    · simp [ht, hr]
    · obtain ⟨hlo, hhi⟩ := hwi hr
      change edge v n < Point N w at hlo
      change Point N w < edge v (n + 1) at hhi
      rw [hab, he] at hlo hhi
      have hk : n < k := (edge_strict b).lt_iff_lt.mp hlo
      have hk' : k < n + 1 := (edge_strict b).lt_iff_lt.mp hhi
      omega
  · intro hl
    have hr : r = [] := by
      rw [ht, List.length_cons, List.length_cons] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨v, n + 1, hb.1, hbt hr⟩

theorem flat_append_same (e : Word) {x y : Word} (h : Flat x y) : Flat (e ++ x) (e ++ y) := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, ?_⟩
  intro i hi
  rcases lt_or_ge i e.length with ha | ha
  · rw [List.getElem?_append_left ha, List.getElem?_append_left ha]
  · rw [List.getElem?_append_right ha, List.getElem?_append_right ha]
    simp only [List.length_append] at hi
    exact h.2 _ (by omega)

theorem cut_common {N x y} (hx : Digits x) (hy : Digits y) {c : Cut N x} {d : Cut N y}
    (hz : Z c.W = Z d.W) : c.pre = d.pre ∧ c.W = d.W := by
  have hc : Ordered (c.pre ++ c.tail) := c.split ▸ hx.1
  have hd : Ordered (d.pre ++ d.tail) := d.split ▸ hy.1
  have h := value_injective (List.pairwise_append.mp hc).1 (List.pairwise_append.mp hd).1
    (by rw [c.prefixValue, d.prefixValue, hz])
  have hh : hmax c.W = hmax d.W := by rw [← c.last, ← d.last, h]
  refine ⟨h, ?_⟩
  unfold Z at hz
  rw [Cell.two_gapOf, Cell.two_gapOf, hh] at hz
  linarith

/-- Same-block comparison: both exits exist if the target does not stop. Strictness
    pays a strict length drop in the two output words, even after a common carry. -/
theorem same_block_outputs {N M M' x y U V} (hx : Digits x) (hy : Digits y)
    {c : Cut N x} {d : Cut N y} (hz : Z c.W = Z d.W) (h : BlockWeak c d)
    {a b : ℕ} {r s : Word} (ha : c.tail = a :: r) (hb : d.tail = b :: s)
    (hl : b - hmax d.W < s.length)
    (ho : BlockOutput c r (a - hmax c.W) M U) (ho' : BlockOutput d s (b - hmax d.W) M' V) :
    M = M' ∧ Flat U V ∧ (BlockStrict c d → FlatStrict U V) ∧
    x.length - U.length ≤ y.length - V.length := by
  obtain ⟨hp, hw⟩ := cut_common hx hy hz
  have hpLen := congrArg List.length hp
  have hhmax := congrArg hmax hw
  have hF := h.2
  rw [ha, hb] at hF
  have hle : a ≤ b := hF.2 0 (by simp)
  have hstep : a - hmax c.W ≤ b - hmax d.W := by rw [hw]; omega
  have hfa : hmax c.W < a := c.tailFine a (by simp [ha])
  have hfb : hmax d.W < b := d.tailFine b (by simp [hb])
  have hlen := hF.1
  have hgo : a - hmax c.W < r.length := by simp at hlen; omega
  have hO : Ordered (a :: r) := by
    have h' : Ordered (c.pre ++ c.tail) := c.split ▸ hx.1
    exact ha ▸ (List.pairwise_append.mp h').2.1
  have hSurv := suffix_flat hO hF hstep
  rw [suffix_cons, suffix_cons] at hSurv
  have hS : BlockStrict c d → (survivor (b - hmax d.W) s).length < (survivor (a - hmax c.W) r).length := by
    rintro ⟨_, hlt | hst⟩
    · rw [hz] at hlt; exact (lt_irrefl _ hlt).elim
    · rw [ha, hb] at hst
      rcases hst.2 with hL | hH
      · simp only [survivor, List.length_map, List.length_drop, List.length_cons] at *; omega
      · change a < b at hH
        rw [hw] at hfa
        simp only [survivor, List.length_map, List.length_drop, List.length_cons] at *; omega
  have hX := congrArg List.length (c.split.trans (congrArg (c.pre ++ ·) ha))
  have hY := congrArg List.length (d.split.trans (congrArg (d.pre ++ ·) hb))
  rcases ho with ⟨hcW, rfl, rfl⟩ | ⟨hcW, rfl, e, he, hec, _, rfl⟩ <;>
    rcases ho' with ⟨hdW, rfl, rfl⟩ | ⟨hdW, rfl, e', he', hec', _, rfl⟩
  · refine ⟨rfl, hSurv, fun hs => ⟨hSurv, Or.inl (hS hs)⟩, ?_⟩
    simp only [survivor, List.length_map, List.length_drop, List.length_append, List.length_cons] at *
    omega
  · linarith
  · linarith
  · have eEq := value_injective he.1 he'.1 (by rw [hec, hec', hp, hw])
    rw [eEq]
    refine ⟨rfl, flat_append_same _ hSurv, fun hs => ⟨flat_append_same _ hSurv, Or.inl ?_⟩, ?_⟩
    · simpa only [List.length_append, Nat.add_lt_add_iff_left] using hS hs
    · simp only [survivor, List.length_map, List.length_drop, List.length_append, List.length_cons] at *
      omega

def LevelOne : Prop := ∀ w : Word, Valid w →
  (IsFusible (Point 1 w) ↔ w.length ≤ startBit w + 2) ∧
  (Limit (Point 1 w) ↔ w.length ≤ startBit w + 1)

theorem level_one_all : LevelOne := by
  rintro (_ | ⟨a, r⟩) h
  · exact (h.2 rfl).elim
  · exact level_one h.1

/-- I1's geometric part. `Cut` encodes the common prefix and run start. `BlockOutput`
    specifies the carry and the integer exit, rather than stopping at a bound on T. -/
def DynamicsAt (N : ℕ) : Prop := ∀ w : Word, Valid w →
  (IsFusible (Point N w - 1) → Bottom (Point N w) ∧ Limit (Point N w)) ∧
  (¬ IsFusible (Point N w - 1) → Nonempty (Cut N w) ∧ ∀ c : Cut N w,
    (Bottom (Point N w) ↔ c.tail.length ≤ 2) ∧
    (∀ t u r, c.tail = t :: u :: r →
      let v := Z c.W - bit (t - 1)
      let n := u - t - 1
      IsBase (Point N w) v ∧ hmax v = t - 1 ∧ gapOf v = bit t ∧ Z v = Z c.W ∧
      (r ≠ [] → edge v n < Point N w ∧ Point N w < edge v (n + 1)) ∧
      partner v (S v) (Point N w) n =
        (N : ℚ) + 1 - (value c.pre + bit (t - 1) + value (r.map (· - 1)))) ∧
    (∀ t r, c.tail = t :: r →
      let s := t - hmax c.W
      (r.length ≤ s → ∃ q, Walk (r.length - 1) (Point N w) q ∧ Bottom q ∧ Limit q) ∧
      (s < r.length → ∃ M u, BlockOutput c r s M u ∧ Valid u ∧ u.length < w.length ∧
        Walk s (Point N w) (Point M u))))

theorem I1_geometry {N : ℕ} (hN : 2 ≤ N) : DynamicsAt N := by
  intro w hw
  refine ⟨?_, ?_⟩
  · intro h
    have he : Point N w - 1 + 1 = Point N w := by ring
    exact ⟨translate_bottom h, he ▸ add_one_limit h⟩
  · intro hn
    refine ⟨geometric_cut hN hw.1 hw.2 hn, fun c => ⟨?_, ?_, ?_⟩⟩
    · rw [bottom_iff_two hw.1 c hn]
      have := cut_tail_two c hn
      omega
    · intro t u r ht
      have ho : Ordered c.tail := (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1
      obtain ⟨hb, hh, hg, hz⟩ := predecessor_first_bit c ht ho (by simp)
      obtain ⟨_, hwi, hT⟩ := window_from_tail c ht ho
      exact ⟨hb, hh, hg, hz, hwi, hT⟩
    · intro t r ht
      have ho : Ordered c.tail := (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1
      have hr : r ≠ [] := by
        have hh := cut_tail_two c hn
        rw [ht, List.length_cons] at hh
        exact List.length_pos_iff.mp (by omega)
      refine ⟨block_stops c ht ho hr, ?_⟩
      intro hl
      obtain ⟨M, u, _, _, hu, hlen, hO, hW⟩ := exact_exit hN hw.1 c ht hl
      exact ⟨M, u, hO, hu, hlen, hW⟩

def FlatToBlockAt (N : ℕ) : Prop :=
  ∀ x y : Word, Valid x → Valid y →
    ¬ IsFusible (Point N x - 1) → ¬ IsFusible (Point N y - 1) →
    ∀ (c : Cut N x) (d : Cut N y), Flat x y → BlockWeak c d ∧
      ((FlatStrict x y ∨ ∃ i < min c.pre.length d.pre.length,
        x[i]?.getD 0 < y[i]?.getD 0) → BlockStrict c d)

/-- The repaired Theorem 6, not the stronger unequal-word assertion. Level 1 uses
    the E/H budget and failed rank `a + 1` (`Failure.leaf`). Above level 1, the
    geometric cut must also agree with the position in the failed lower transcript.
    `DominanceAt` permits inverse certification of the target past the Good cutoff. -/
def RepairedTheorem6 : Prop := LevelOne ∧ CutReplay ∧
  ∀ (P : ℚ) (N : ℕ), 2 ≤ N → (N : ℚ) < P → IH P →
    DynamicsAt N ∧ FlatToBlockAt N ∧ DominanceAt P N ∧ RankAt N

/-- The remaining outer/inner induction interface. The local comparison lemmas above
    check the two Ψ transitions, but this joint assertion has not been discharged. -/
def TranscriptInduction : Prop := CutReplay ∧
  ∀ (P : ℚ) (N : ℕ), 2 ≤ N → (N : ℚ) < P → IH P → DominanceAt P N ∧ RankAt N

private theorem rank_one_flat {x y : Word} (h : Flat x y) {B C S T l m}
    (hf : Failure 1 x B S l) (hg : Failure 1 y C T m) : B ≤ C := by
  cases hf with
  | leaf _ =>
    cases hg with
    | leaf _ => have h₀ := h.2 0 (by simp); simpa using h₀
    | exit _ hn => omega
  | exit _ hn => omega

theorem repaired_of_transcript_induction (hh : TranscriptInduction) : RepairedTheorem6 := by
  refine ⟨level_one_all, hh.1, ?_⟩
  intro P N hN hP hIH
  obtain ⟨hD, hR⟩ := hh.2 P N hN hP hIH
  refine ⟨I1_geometry hN, ?_, hD, hR⟩
  intro x y hx hy hxn hyn c d h
  by_cases ht : 2 ≤ N - 1
  · have hn : (↑(N - 1) : ℚ) < P := by rw [Nat.cast_sub (by omega)]; simp; linarith
    exact I2_one_of_lower hN hP hIH hh.1 (hh.2 P (N - 1) ht hn hIH).2 hx hy hxn hyn c d h
  · have hN' : N - 1 = 1 := by omega
    have he (v : Word) : Point N v - 1 = Point 1 v := by
      have e : N = 2 := by omega
      rw [e]; simp [Point]; ring
    obtain ⟨B, S, l, hl⟩ := Failure.exists_of_nonfusible (N := 1) le_rfl hx (he x ▸ hxn)
    obtain ⟨C, T, m, hm⟩ := Failure.exists_of_nonfusible (N := 1) le_rfl hy (he y ▸ hyn)
    have h1 := (hh.1 P N hN hP hIH x hx hxn c B S l (hN'.symm ▸ hl)).1
    have h2 := (hh.1 P N hN hP hIH y hy hyn d C T m (hN'.symm ▸ hm)).1
    exact flat_to_block hx.1 hy.1 c d h (by rw [h1, h2]; exact rank_one_flat h hl hm)

#print axioms I1_geometry
#print axioms Failure.nonfusible
#print axioms same_block_outputs
#print axioms cross_block_step
#print axioms repaired_of_transcript_induction

end
end FusibleNumber.Theorem6
