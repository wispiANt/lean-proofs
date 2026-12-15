module

public import Fusible.ScreensMix

@[expose] public section

/-!
# step 2: the digit edit at base 2, windows 0 and 1 

At base 2 write `A = a - 2`, `B = 3 - b`, `g = m(2)`, `H = g·2^-n`. On a paired HIGH row the window
gives `0 ≤ A - B < 2g` and HIGH gives `A ≥ 2g`. For a shift `C` (a multiple of `2H`) put `α = A - C`.
The digit move (`wordList_split_rec` in `DblUpper`) splits `B - α = X + Y` with the word of
`X` a sublist of the word of `(2 - T a)/2` and the word of `Y` flat-dominated by the word of `3 - b`.
Then `2 - X` is a level-one limit (Lemma E/H), `3 - Y` is fusible by repaired Theorem 6 (source
`b < P`), and `w = (2 - X) ~ (3 - Y) = S P - C/2` is a fusible **limit** in `(5/2, 3)`.

Choices (all exact):
* window 0, `B ≥ 2H`: `L` = leading power of `B`, `C = L·⌊A/L⌋`;
* window 0, `B < 2H`: `C = 2g`, split at `D = 2H`;
* window 1 (`33/16 ≤ a < 67/32`): `C = 1/16`, split at `D = 1/32`.
The digit move covers windows 0 and 1 directly. Only windows `≥ 2` (`67/32 ≤ a < 17/8`) remain.
Good and dominance are used only strictly below `P`; nothing at `P` or `u`.
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section
namespace D2
open FusibleNumber.Theorem6 (Word Valid Digits Ordered Point value Flat bit point_bounds value_pos
  value_cons value_lt value_nonneg head_bounds bit_succ bit_le bit_lt bit_pos flat_value level_one
  value_shift)

/-! ## Word helpers -/

theorem grid_small_zero {z : ℚ} {j : ℕ} (g : EnxLimit.Grid z j) (h : |z| < bit j) : z = 0 := by
  obtain ⟨Z, rfl⟩ := g
  have hp : (0:ℚ) < 2^j := by positivity
  have h' : |(Z:ℚ)| < 1 := by
    rw [abs_div, abs_of_pos hp] at h
    have h2 : |(Z:ℚ)| / 2^j < 1/2^j := h
    rwa [div_lt_div_iff_of_pos_right hp] at h2
  have h3 : |Z| < 1 := by exact_mod_cast h'
  have hz : Z = 0 := by rw [abs_lt] at h3; omega
  simp [hz]

theorem value_grid_le : ∀ (w : Word) (j : ℕ), (∀ i ∈ w, i ≤ j) → EnxLimit.Grid (value w) j
  | [], j, _ => ⟨0, by simp⟩
  | i :: w, j, h => by
    rw [value_cons]
    exact gAdd (gPow i j (h i (by simp))) (value_grid_le w j (fun k hk => h k (by simp [hk])))

theorem value_filter_split (p : ℕ → Bool) :
    ∀ w : Word, value w = value (w.filter p) + value (w.filter (fun i => !p i))
  | [] => by simp
  | i :: w => by
    have ih := value_filter_split p w
    cases h : p i
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]),
        value_cons, value_cons, ih]
      ring
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]),
        value_cons, value_cons, ih]
      ring

/-- The part of an ordered word finer than bit `j` has the value of the word modulo `2^-j`. -/
theorem low_tail {t : Word} (ht : Ordered t) {j : ℕ} {ρ : ℚ} (hg : EnxLimit.Grid (value t - ρ) j)
    (h0 : 0 ≤ ρ) (h1 : ρ < bit j) :
    value (t.filter (fun i => decide (j < i))) = ρ ∧ (t.filter (fun i => decide (j < i))).Sublist t ∧
      Ordered (t.filter (fun i => decide (j < i))) ∧
      ∀ i ∈ t.filter (fun i => decide (j < i)), j < i := by
  have hm : ∀ i ∈ t.filter (fun i => decide (j < i)), j < i := by
    intro i hi; simpa using (List.mem_filter.mp hi).2
  have ho : Ordered (t.filter (fun i => decide (j < i))) := ht.filter _
  have hlo : ∀ i ∈ t.filter (fun i => !decide (j < i)), i ≤ j := by
    intro i hi
    have h := (List.mem_filter.mp hi).2
    simp at h; omega
  have hsplit := value_filter_split (fun i => decide (j < i)) t
  have g1 := value_grid_le _ j hlo
  have hlt := value_lt ho hm
  have hnn := value_nonneg (t.filter (fun i => decide (j < i)))
  have gz : EnxLimit.Grid (value (t.filter (fun i => decide (j < i))) - ρ) j := by
    have e : value (t.filter (fun i => decide (j < i))) - ρ
        = (value t - ρ) - value (t.filter (fun i => !decide (j < i))) := by rw [hsplit]; ring
    rw [e]; exact gSub hg g1
  have z := grid_small_zero gz (by rw [abs_lt]; constructor <;> linarith)
  exact ⟨by linarith, List.filter_sublist, ho, hm⟩

theorem word_of {N : ℕ} {b : ℚ} (hb : IsFusible b)
    (lo : (N : ℚ) < b) (hi : b < (N : ℚ)+1) : ∃ w : Word, Valid w ∧ Point N w = b := by
  let k := hmax b
  have g₀ : EnxLimit.Grid ((N : ℚ)+1) k :=
    gAdd ⟨(N : ℤ) * 2^k, by push_cast; field_simp⟩ (gOne k)
  have g := gSub g₀ (Splits.gridF hb (show hmax b ≤ k from le_rfl))
  obtain ⟨w, ho, hv, hw⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 ((N : ℚ)+1-b)
    (by simpa using g) (by linarith) (by norm_num; linarith)
  have hw0 : w ≠ [] := by intro he; subst w; simp [value] at hv; linarith
  exact ⟨w, ⟨⟨ho, fun i hi => (hw i hi).1⟩, hw0⟩, by unfold Point; rw [hv]; ring⟩

theorem two_limit_t6 : FusibleNumber.Theorem6.Limit 2 := by
  convert FusibleNumber.Theorem6.add_one_limit R2.one_fus using 1; norm_num

/-- A level-one limit `2 - X` (word of `X` a sublist of `t`) fused with `3 - Y` (word of `Y`
flat-dominated by the word of `b`, `b < P`) is a fusible limit `3 - (X+Y)/2`. -/
theorem limit_point {P b : ℚ} (hP2 : (2:ℚ) < P) (gP : IH P) (hb : IsFusible b) (bP : b < P)
    {β t x y : Word} (hβ : Valid β) (eb : Point 2 β = b)
    (ht : Digits t) (tlen : ∀ c r, t = c :: r → t.length ≤ c + 1)
    (hx : x.Sublist t) (hy : Ordered y) (hy0 : y ≠ []) (hf : Flat β y) (hlt : value x < value y) :
    IsFusible (3 - (value x + value y)/2) ∧ ¬ IsSucc (3 - (value x + value y)/2) := by
  have hlim : FusibleNumber.Theorem6.Limit (Point 1 x) := by
    cases x with
    | nil =>
      rw [show Point 1 [] = (2:ℚ) by norm_num [Point, value]]
      exact two_limit_t6
    | cons c x' =>
      cases t with
      | nil => exact absurd hx.length_le (by simp)
      | cons a0 t0 =>
        have hl := tlen a0 t0 rfl
        have hxl := hx.length_le
        obtain ⟨hac, -⟩ := wordList_flat_cons.mp (wordList_flat_sublist ht.1 hx)
        have hdx : Digits (c :: x') :=
          ⟨List.Pairwise.sublist hx ht.1, fun i hi => ht.2 i (hx.subset hi)⟩
        exact (level_one hdx).2.mpr (by simp at hl hxl ⊢; omega)
  have hyv : Valid y :=
    ⟨⟨hy, fun i hi => by
      have := wordList_flat_ge (k := 1) hf (fun j hj => by have := hβ.1.2 j hj; omega) i hi
      omega⟩, hy0⟩
  have hP2' : ((2:ℕ):ℚ) < P := by exact_mod_cast hP2
  have dom := (FusibleNumber.Theorem6.repaired_theorem6.2.2 P 2 (by norm_num) hP2' gP).2.2.1
  have hr : IsFusible (Point 2 y) := (dom.1 β y hβ hyv (eb.symm ▸ bP) (eb.symm ▸ hb)).1 hf
  have hbv : value β = 3 - b := by
    rw [← eb]; unfold Point; push_cast; ring
  have hyb := flat_value hf
  have hx0 := value_nonneg x
  have b2 := (point_bounds (N := 2) hβ).1
  rw [eb] at b2
  push_cast at b2
  have legal : |Point 1 x - Point 2 y| < 1 := by
    unfold Point; push_cast; rw [abs_lt]; constructor <;> linarith
  have e : (Point 1 x + Point 2 y + 1)/2 = 3 - (value x + value y)/2 := by
    unfold Point; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [← e]; exact IsFusible.fuse _ _ hlim.1 hr legal
  · rw [← e]; exact R2.limit_fuse_ns hlim.1 hlim.2.1 hlim.2.2 hr legal

/-- **The digit edit, generic form.** Split point `bit j`, remainder `α ∈ [0, min(B, bit j))`, the
word of `B` starting no earlier than position `j-1`, and `(2 - T a)/2 ≡ bit j - α` modulo `bit j`.
Then `3 - (B - α)/2` is a fusible limit. -/
theorem build {P b : ℚ} (hP2 : (2:ℚ) < P) (gP : IH P) (hb : IsFusible b) (bP : b < P)
    {β t : Word} (hβ : Valid β) (eb : Point 2 β = b)
    (ht : Digits t) (tlen : ∀ c r, t = c :: r → t.length ≤ c + 1)
    {j : ℕ} {α : ℚ} (hα0 : 0 ≤ α) (hαB : α < value β) (hαj : α < bit j)
    (hβj : ∀ i ∈ β, j ≤ i + 1) (hg : EnxLimit.Grid (value t - (bit j - α)) j) :
    IsFusible (3 - (value β - α)/2) ∧ ¬ IsSucc (3 - (value β - α)/2) := by
  rcases hα0.lt_or_eq with hα | hα
  · obtain ⟨hv, hs, ho, hm⟩ := low_tail ht.1 hg (by linarith) (by linarith [bit_pos j])
    obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := wordList_split_rec _ j β _ le_rfl hβ.1.1 ho hβj hm
      (by rw [hv]; linarith)
    have h := limit_point hP2 gP hb bP hβ eb ht tlen (hx.trans hs) hy hy0 hf hlt
    have e2 : value x + value y = value β - α := by rw [he, hv]; ring
    rwa [e2] at h
  · subst hα
    have h := limit_point hP2 gP hb bP hβ eb ht tlen (List.nil_sublist t) hβ.1.1 hβ.2
      (wordList_flat_refl β) (by rw [FusibleNumber.Theorem6.value_nil]; exact value_pos hβ.2)
    simpa [FusibleNumber.Theorem6.value_nil] using h

/-- `a ∈ (2, 67/32)` has base 1, window 0 or 1, with the explicit image (copy of DblUpper's
private `wordList_low_window`). -/
theorem low_window {a : ℚ} (a2 : 2 < a) (hi : a < 67/32) :
    (T a = 2*a - 17/8 ∧ a < 33/16) ∨ (T a = 2*a - 35/16 ∧ 33/16 ≤ a) := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have b1 : 1 ≤ base a := bs.2.2 1 R2.one_fus (by linarith)
  have b_eq : base a = 1 := by
    rcases b1.lt_or_eq with h | h
    · exfalso
      apply (succ_eq R2.one_fus).2 _ bs.1
      refine ⟨h, ?_⟩
      change base a < 1+gapOf 1
      rw [R2.gapOf_one]
      linarith [bs.2.1]
    · exact h.symm
  have iv := strip_spec a1
  rw [b_eq, R2.gapOf_one] at iv
  obtain ⟨lo, up⟩ := iv.2.2.2.2
  have hT : T a = partner (base a) (base a + gapOf (base a)) a (idx a) := rfl
  rw [b_eq, R2.gapOf_one] at hT
  have hn : idx a = 0 ∨ idx a = 1 := by
    by_contra! h
    have h2 : 2 ≤ idx a := by omega
    have hp : (4:ℚ) ≤ 2^(idx a) := by
      calc (4:ℚ) = 2^2 := by norm_num
        _ ≤ 2^(idx a) := pow_le_pow_right₀ (by norm_num) h2
    have : (1 + 1/8 - 1 : ℚ) / 2^(idx a) ≤ 1/32 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hn with h | h
  · left
    rw [h] at lo up hT
    norm_num at lo up
    refine ⟨?_, by linarith⟩
    rw [hT]; unfold partner; norm_num; ring
  · right
    rw [h] at lo up hT
    norm_num at lo up
    refine ⟨?_, by linarith⟩
    rw [hT]; unfold partner; norm_num; ring

theorem pow_bit (c d : ℕ) : (2:ℚ)^d * bit (c + 1 + d) = bit c / 2 := by
  show (2:ℚ)^d * (1 / 2^(c+1+d)) = 1/2^c/2
  rw [pow_add, pow_succ]; field_simp

theorem lt_of_bit_lt {p q : ℕ} (h : bit p < bit q) : q < p := by
  by_contra h'; push_neg at h'
  linarith [bit_le h']

/-! ## The digit edit at base 2, windows 0 and 1 -/

set_option maxHeartbeats 4000000 in
/-- **DigitEdit2 on windows 0 and 1, proved** (`a < 67/32`). -/
theorem digitEdit_low : ∀ P a b n, PairedHigh P 2 a b n → HeightIHFromOne P → a < 67/32 →
    ∃ (w : ℚ) (k : ℕ), IsFusible w ∧ ¬ IsSucc w ∧ 5/2 < w ∧ w < 3 ∧
      w = S P - k * (gapOf 2 / 2 ^ n) := by
  intro P a b n row ih ha
  have s := row.split
  have sv : (a+b+1)/2 = S P := s.value
  have b3 := B2.b_lt_three row
  have bb := Band.band_bounds row (by norm_num)
  have bP : b < P := by linarith [bb.2.1]
  have aP : a < P := row.ordered.trans_lt bP
  have hP2 : (2:ℚ) < P := by linarith [bb.2.1]
  have gP : IH P := fun t ht lt => (ih t ht lt).1
  have za : 2 + 2 * gapOf (2:ℚ) ≤ a := row.high
  have h4 := MD.hmax_two_ge
  obtain ⟨G, hG⟩ : ∃ G, G = hmax (2:ℚ) + 1 := ⟨_, rfl⟩
  have gG : gapOf (2:ℚ) = bit G := by rw [hG]; rfl
  have G5 : 5 ≤ G := by omega
  have g32 : gapOf (2:ℚ) ≤ 1/32 := by
    rw [gG]; exact (bit_le G5).trans_eq (by norm_num)
  have g0 : 0 < gapOf (2:ℚ) := gapOf_pos 2
  have hHb : gapOf (2:ℚ) / 2^n = bit (G+n) := by
    rw [gG]; show (1:ℚ)/2^G/2^n = 1/2^(G+n); rw [pow_add]; field_simp
  have H0 : 0 < gapOf (2:ℚ) / 2^n := by positivity
  have Hg : gapOf (2:ℚ) / 2^n ≤ gapOf 2 := div_le_self g0.le (one_le_pow₀ (by norm_num))
  have L1 : 3 + gapOf (2:ℚ) - gapOf 2 / 2^n ≤ S P := by
    have h := row.window.2.2.2.2.1
    simp only [S] at h ⊢
    rw [show (2:ℚ) + gapOf 2 - 2 = gapOf 2 by ring] at h; linarith
  have L2 : S P < 3 + gapOf (2:ℚ) - gapOf 2 / 2^n / 2 := by
    have h := row.window.2.2.2.2.2
    simp only [S] at h ⊢
    rw [show (2:ℚ) + gapOf 2 - 2 = gapOf 2 by ring, pow_succ] at h
    have e : gapOf (2:ℚ) / (2^n * 2) = gapOf 2 / 2^n / 2 := by field_simp
    linarith
  -- `0 ≤ A - B < 2g`
  have hBA : 3 - b ≤ a - 2 := by linarith
  have hBA2 : a - 2 - 2 * gapOf 2 < 3 - b := by linarith
  -- words
  have a2 : 2 < a := by linarith
  have af := (ih a s.left aP).1 _ _ _ (strip_spec (by linarith : (1:ℚ) ≤ a))
  change IsFusible (T a) ∧ hmax a = hmax (T a)+1 at af
  have win := low_window a2 ha
  have la : 15/8 ≤ T a ∧ T a < 2 := by
    rcases win with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> constructor <;> linarith
  obtain ⟨w, hw, ew⟩ := word_of (N := 1) af.1 (by norm_num; linarith) (by norm_num; linarith [la.2])
  obtain ⟨β, hβ, eb⟩ := word_of (N := 2) s.right (by norm_num; linarith) (by norm_num; linarith)
  have hbv : value β = 3 - b := by rw [← eb]; unfold Point; push_cast; ring
  have hwv : value w = 2 - T a := by rw [← ew]; unfold Point; push_cast; ring
  obtain ⟨c, r, rfl⟩ : ∃ c r, w = c :: r := by
    cases w with
    | nil => exact (hw.2 rfl).elim
    | cons c r => exact ⟨c, r, rfl⟩
  have hlen : (c :: r).length ≤ c + 2 := (level_one hw.1).1.mp (ew ▸ af.1)
  let t : Word := (c :: r).map (·+1)
  have htd : Digits t := by
    refine ⟨List.pairwise_map.mpr (hw.1.1.imp (fun h => Nat.succ_lt_succ h)), ?_⟩
    intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega
  have htv : value t = value (c :: r) / 2 := by
    have hv := value_shift (s := 1) (w := t) (by
      intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega)
    have he : t.map (· - 1) = c :: r := by
      simp only [t, List.map_map]
      conv_rhs => rw [← List.map_id (c :: r)]
      congr 1
    rw [he, pow_one] at hv
    linarith
  have tlen : ∀ c' r', t = c' :: r' → t.length ≤ c' + 1 := by
    intro c' r' e
    simp only [t, List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    simp only [t, List.length_map]
    omega
  have bld := @build P b hP2 gP s.right bP β t hβ eb htd tlen
  -- common closing step
  have b2 : 2 < b := a2.trans_le row.ordered
  have close : ∀ (α : ℚ) (k : ℕ), (k : ℚ) * (gapOf 2 / 2^n) = (a - 2 - α)/2 → 0 ≤ α → α < 3 - b →
      IsFusible (3 - (value β - α)/2) ∧ ¬ IsSucc (3 - (value β - α)/2) →
      ∃ (w : ℚ) (k : ℕ), IsFusible w ∧ ¬ IsSucc w ∧ 5/2 < w ∧ w < 3 ∧
        w = S P - k * (gapOf 2 / 2 ^ n) := by
    intro α k hk hα0 hαB hf
    refine ⟨_, k, hf.1, hf.2, ?_, ?_, ?_⟩
    · rw [hbv]
      have : 0 ≤ (a - 2 - α)/2 := by rw [← hk]; positivity
      linarith
    · rw [hbv]; linarith
    · rw [hbv, hk, ← sv]; ring
  rcases win with ⟨e, aw⟩ | ⟨e, aw⟩
  · -- window 0: (2 - T a)/2 = 1/16 - A
    have htv0 : value t = 33/16 - a := by rw [htv, hwv, e]; ring
    by_cases hB : 2 * (gapOf 2 / 2^n) ≤ 3 - b
    · -- first case: `L` = leading power of `B`, `C = L ⌊A/L⌋`
      obtain ⟨c0, ρ, rfl⟩ : ∃ c0 ρ, β = c0 :: ρ := by
        cases β with
        | nil => exact (hβ.2 rfl).elim
        | cons c0 ρ => exact ⟨c0, ρ, rfl⟩
      have hb1 := head_bounds hβ.1.1
      rw [hbv] at hb1
      have c5 : 5 ≤ c0 := by
        by_contra h; push_neg at h
        have h1 : (1:ℚ)/16 ≤ bit c0 := calc
          (1:ℚ)/16 = bit 4 := by norm_num [bit]
          _ ≤ bit c0 := bit_le (by omega)
        have h3 := hb1.1
        linarith [hBA, aw]
      have cG : c0 < G + n := by
        apply lt_of_bit_lt; rw [← hHb]; linarith [hb1.2]
      obtain ⟨d, hd⟩ : ∃ d, G + n = c0 + 1 + d := ⟨G + n - 1 - c0, by omega⟩
      have Lp := bit_pos c0
      obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(a - 2) / bit c0⌋ := ⟨_, rfl⟩
      have m0 : 0 ≤ m := by rw [hm]; exact Int.floor_nonneg.mpr (div_nonneg (by linarith) Lp.le)
      have fl1 : (m : ℚ) ≤ (a - 2) / bit c0 := by rw [hm]; exact Int.floor_le _
      have fl2 : (a - 2) / bit c0 < m + 1 := by rw [hm]; exact Int.lt_floor_add_one _
      rw [le_div_iff₀ Lp] at fl1
      rw [div_lt_iff₀ Lp] at fl2
      have hβj : ∀ i ∈ c0 :: ρ, c0 ≤ i + 1 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := (List.pairwise_cons.mp hβ.1.1).1 i hi; omega
      have hg : EnxLimit.Grid (value t - (bit c0 - (a - 2 - m * bit c0))) c0 := by
        have eq : value t - (bit c0 - (a - 2 - m * bit c0)) = 1/2^4 - ((m + 1 : ℤ) : ℚ) / 2^c0 := by
          rw [htv0]; push_cast; show _ = _ - _ / 2^c0
          have : bit c0 = 1 / 2^c0 := rfl
          rw [this]; field_simp; ring
        rw [eq]; exact gSub (gPow 4 c0 (by omega)) ⟨m + 1, rfl⟩
      have f := bld (j := c0) (α := a - 2 - m * bit c0) (by nlinarith) (by rw [hbv]; nlinarith [hb1.1])
        (by nlinarith) hβj hg
      refine close _ (m.toNat * 2^d) ?_ (by nlinarith) (by nlinarith [hb1.1]) f
      have mt : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg m0
      rw [hHb, hd]; push_cast; rw [mt]
      have pb := pow_bit c0 d
      have e2 : (m : ℚ) * 2 ^ d * bit (c0 + 1 + d) = m * ((2:ℚ)^d * bit (c0 + 1 + d)) := by ring
      rw [e2, pb]; ring
    · -- second case: `C = 2g`, split at `D = 2H`
      push_neg at hB
      obtain ⟨j, hj⟩ : ∃ j, G + n = j + 1 := ⟨G + n - 1, by omega⟩
      have bj : bit j = 2 * (gapOf 2 / 2^n) := by
        rw [hHb, hj, bit_succ]; ring
      have gj : 2 * gapOf (2:ℚ) = bit (G - 1) := by
        rw [gG]; obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
        rw [bit_succ, show G' + 1 - 1 = G' by omega]; ring
      have hβj : ∀ i ∈ β, j ≤ i + 1 := by
        intro i hi
        have := wordList_gt_of_value_lt hβ.1.1 (j := j) (by rw [hbv, bj]; linarith) i hi
        omega
      have hg : EnxLimit.Grid (value t - (bit j - (a - 2 - 2 * gapOf 2))) j := by
        have eq : value t - (bit j - (a - 2 - 2 * gapOf 2)) = 1/2^4 - bit (G - 1) - bit j := by
          rw [htv0, ← gj]; ring
        rw [eq]
        exact gSub (gSub (gPow 4 j (by omega)) (gPow (G-1) j (by omega))) (gPow j j le_rfl)
      have hα0 : 0 ≤ a - 2 - 2 * gapOf 2 := by linarith
      have hαB : a - 2 - 2 * gapOf 2 < value β := by rw [hbv]; linarith
      have hαj : a - 2 - 2 * gapOf 2 < bit j := by rw [bj]; linarith
      have f := bld hα0 hαB hαj hβj hg
      have e2 : ((2^n : ℕ) : ℚ) * (gapOf 2 / 2^n) = (a - 2 - (a - 2 - 2 * gapOf 2))/2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
      exact close _ (2^n) e2 hα0 (by linarith) f
  · -- window 1: (2 - T a)/2 = 3/32 - A; `C = 1/16`, split at `D = 1/32`
    have htv1 : value t = 67/32 - a := by rw [htv, hwv, e]; ring
    have b5 : bit 5 = (1:ℚ)/32 := by norm_num [bit]
    have hβj : ∀ i ∈ β, 5 ≤ i + 1 := by
      intro i hi
      have := wordList_gt_of_value_lt hβ.1.1 (j := 3) (by rw [hbv]; norm_num [bit]; linarith) i hi
      omega
    have hg : EnxLimit.Grid (value t - (bit 5 - (a - 33/16))) 5 := by
      have eq : value t - (bit 5 - (a - 33/16)) = 0 := by rw [htv1, b5]; ring
      rw [eq]; exact ⟨0, by simp⟩
    have f := bld (j := 5) (α := a - 33/16) (by linarith) (by rw [hbv]; linarith)
      (by rw [b5]; linarith) hβj hg
    obtain ⟨d, hd⟩ : ∃ d, G + n = 4 + 1 + d := ⟨G + n - 5, by omega⟩
    refine close _ (2^d) ?_ (by linarith) (by linarith) f
    rw [hHb, hd]; push_cast
    rw [pow_bit 4 d]; norm_num [bit]

/-- **Narrowed premise:** base-2 rows whose small operand has window index at least 2
(`67/32 ≤ a < 17/8`). (positive index excluded by the
earlier-run edit at `P`). -/
def Base2Hi : Prop := ∀ P a b n, PairedHigh P 2 a b n → HeightIHFromOne P → 67/32 ≤ a →
  a < 17/8 → False

/-- `Base2Hi` + the windows-0/1 digit edit give `B2.DigitEdit2`. -/
theorem digitEdit2_of_hi (hi : Base2Hi) : B2.DigitEdit2 := by
  intro P a b n row _ ih a17 _
  by_cases ha : a < 67/32
  · exact digitEdit_low P a b n row ih ha
  · exact (hi P a b n row ih (le_of_not_gt ha) a17).elim

end D2

/-- **7.1 below 13/4 (step 2)**: DigitEdit2 replaced by the window-≥2 premise `D2.Base2Hi`. -/
theorem conj_below_13_4_hi (race : Race.RaceBand) (scr : LowT.ScreenLow) (hi : D2.Base2Hi)
    (mix : SM.ScreensOffStripMixed) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) : IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_13_4_mix race scr (D2.digitEdit2_of_hi hi) mix iv hq hlt

end
end FusibleNumber.TheoremC.HeightBridge

#print axioms FusibleNumber.TheoremC.HeightBridge.D2.build
#print axioms FusibleNumber.TheoremC.HeightBridge.D2.digitEdit_low
#print axioms FusibleNumber.TheoremC.HeightBridge.D2.digitEdit2_of_hi
#print axioms FusibleNumber.TheoremC.HeightBridge.conj_below_13_4_hi
