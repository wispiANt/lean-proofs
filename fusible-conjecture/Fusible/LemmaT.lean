module

public import Fusible.Merged

@[expose] public section

/-! # Lemma T and the low-row residual 

Level-three points `u ∈ (3, 3 + 1/32)` have words `[1,2,3,4,5] ++ ξ` (`ξ = θ(u)/2`, bits `≥ 6`).
Part A: the window-zero map over base 1, `x ↦ 2x - 17/8`, on `(2, 33/16)`; `h(2) = 9`.
Part C: each run start `W(q) = 65/32 - value q - bit q₃` (`q` four ordered bits `≥ 6`) is a limit,
`hmax W = q₃`, and `W = 2` iff `q = [6,7,8,9]`. So the Theorem-6 cut of `[1..5] ++ ξ` at level 3
always has the nine-bit prefix `[1..5] ++ take 4 ξ` (Part D). Part E/F: the level-3 phase as an
odometer with three potentials; Part G: Dom and the Def gap; Part H: `LowRowsResidual`. -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords
noncomputable section
namespace LemmaT

/-! ## Part A: window zero over base 1 -/

theorem one_S : S (1 : ℚ) = 9/8 := by
  show (1:ℚ) + gapOf 1 = 9/8; rw [R2.gapOf_one]; norm_num

theorem edge_one_zero : edge (1 : ℚ) 0 = 2 := by
  unfold edge; rw [one_S, R2.gapOf_one]; norm_num

theorem edge_one_one : edge (1 : ℚ) 1 = 33/16 := by
  unfold edge; rw [one_S, R2.gapOf_one]; norm_num

theorem win0 {x : ℚ} (h2 : 2 < x) (h33 : x < 33/16) : Interior x (2*x - 17/8) := by
  have h := Interior.step (v := 1) (q := x) (n := 0) R2.one_fus one_pos
    (by rw [edge_one_zero]; exact h2) (by rw [edge_one_one]; exact h33)
  have e : partner 1 (S 1) x 0 = 2*x - 17/8 := by
    rw [partner_eq]; unfold Z; rw [R2.gapOf_one, R2.hmax_one_eq]; norm_num [bit]; ring
  rwa [e] at h

theorem win0_fus {x : ℚ} (h2 : 2 < x) (h33 : x < 33/16) :
    (IsFusible x ↔ IsFusible (2*x - 17/8)) ∧ (Limit x ↔ Limit (2*x - 17/8)) ∧
    (IsFusible x → hmax x = hmax (2*x - 17/8) + 1) := by
  have st := win0 h2 h33
  have lt : x < 21/8 := by linarith
  refine ⟨⟨fun hf => (st.forward WDL.ih_21_8 lt hf).1, st.inverse⟩,
    ⟨BandT.step_limit_forward_ih WDL.ih_21_8 st lt, st.inverse_limit⟩,
    fun hf => (st.forward WDL.ih_21_8 lt hf).2⟩

/-- Level-one point of a word, in the form `2 - value`. -/
theorem point_one (w : Word) : Point 1 w = 2 - value w := by unfold Point; norm_num

/-- An ordered word with bits `≥ a` (`a ≥ 1`) has value at most `bit (a-1) - bit (a-1+|w|)`. -/
theorem value_le_full : ∀ (w : Word) (a : ℕ), 1 ≤ a → Ordered w → (∀ i ∈ w, a ≤ i) →
    value w ≤ bit (a-1) - bit (a-1+w.length)
  | [], a, _, _, _ => by simp [value]
  | i :: w, a, ha, ho, hi => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ho
    have ia : a ≤ i := hi i (by simp)
    have ih0 := value_le_full w (a+1) (by omega) h2 (fun j hj => by have := h1 j hj; omega)
    have ih : value w ≤ bit a - bit (a + w.length) := ih0
    have e1 : bit i ≤ bit a := bit_le ia
    have e2 : bit (a-1) = 2 * bit a := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a-1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [bit_succ]; ring
    have e4 : bit (a + w.length) = bit (a - 1 + (i :: w).length) := by
      congr 1; simp only [List.length_cons]; omega
    rw [value_cons, e2]
    linarith

theorem value_map_succ (w : Word) : value (w.map (· + 1)) = value w / 2 := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    simp only [List.map_cons, value_cons, ih, bit_succ]; ring

/-! ## Part B: `h(2) = 9` -/

theorem BandT_two_limit : Limit (2 : ℚ) := by
  convert add_one_limit (integer_fusible 1) using 1 <;> norm_num

theorem fus_2049 : IsFusible (2049/1024 : ℚ) := by
  have d : Digits [4,5,6,7,8,9] := by
    refine ⟨?_, ?_⟩ <;> simp [Ordered]
  have f := (level_one d).1.mpr (by simp)
  have h := (win0_fus (x := 2049/1024) (by norm_num) (by norm_num)).1.mpr
  apply h
  convert f using 1
  rw [point_one]; simp [value, bit]; norm_num

/-- No fusible lies in `(15/8, 15/8 + 1/512)`: its level-one word would start at bit 4 and have
at most six bits, so its deficit `2 - y` would be at most `1/8 - 1/512`. -/
theorem no_fus_near_15_8 {y : ℚ} (hy : IsFusible y) (h1 : 15/8 < y) (h2 : y < 15/8 + 1/512) : False := by
  have g : Grid (2 - y) (0 + hmax y) := by
    rw [zero_add]
    exact gSub (⟨2 * 2^(hmax y), by push_cast; field_simp⟩ : Grid (2:ℚ) (hmax y)) (gridF hy le_rfl)
  obtain ⟨w, ow, wv, wm⟩ := digits_of_grid (hmax y) 0 (2 - y) g (by linarith)
    (by rw [show bit 0 = (1:ℚ) by norm_num [bit]]; linarith)
  have wne : w ≠ [] := by intro h; rw [h] at wv; simp [value] at wv; linarith
  obtain ⟨a, r, rfl⟩ : ∃ a r, w = a :: r := by
    cases w with
    | nil => exact (wne rfl).elim
    | cons a r => exact ⟨a, r, rfl⟩
  have dg : Digits (a :: r) := ⟨ow, fun i hi => (wm i hi).1⟩
  have pf : Point 1 (a :: r) = y := by rw [point_one, wv]; ring
  have len := (level_one dg).1.mp (by rw [pf]; exact hy)
  have hb := head_bounds ow
  rw [wv] at hb
  -- head a ≥ 4 since value < 1/8
  have a4 : 4 ≤ a := by
    by_contra! h
    have e3 : bit 3 = 1/8 := by norm_num [bit]
    have : (1:ℚ)/8 ≤ bit a := by have h := bit_le (show a ≤ 3 by omega); rwa [e3] at h
    linarith [hb.1]
  have full := value_le_full (a :: r) a (by omega) ow (fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp ow).1 i hi))
  rw [wv] at full
  rcases (show a = 4 ∨ 5 ≤ a by omega) with rfl | a5
  · have : bit (4 - 1 + (4 :: r).length) ≥ bit 9 := bit_le (by omega)
    have e3 : bit (4 - 1) = 1/8 := by norm_num [bit]
    have e9 : bit 9 = 1/512 := by norm_num [bit]
    rw [e3] at full; rw [e9] at this
    linarith
  · have : 2 * bit a ≤ bit 4 := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 5 := ⟨a - 5, by omega⟩
      have e : 2 * bit (k + 5) = bit (k + 4) := by
        rw [show k + 5 = (k + 4) + 1 by omega, bit_succ]; ring
      rw [e]; exact bit_le (by omega)
    have e4 : bit 4 = 1/16 := by norm_num [bit]
    rw [e4] at this
    linarith [hb.2]

theorem S_two : S (2 : ℚ) = 2049/1024 := by
  have h2f : IsFusible (2:ℚ) := by simpa using integer_fusible 2
  have hs := succ_eq h2f
  have e : S (2 : ℚ) = 2 + 1 / 2 ^ (hmax (2:ℚ) + 1) := rfl
  have sf : IsFusible (S 2) := by rw [e]; exact hs.1
  have pp : (0:ℚ) < 1 / 2 ^ (hmax (2:ℚ) + 1) := by positivity
  have spos : (2 : ℚ) < S 2 := by rw [e]; linarith
  apply le_antisymm
  · by_contra! h
    exact hs.2 _ fus_2049 ⟨by norm_num, by rw [← e]; exact h⟩
  · by_contra! h
    have hT := (win0_fus spos (by linarith)).1.mp sf
    exact no_fus_near_15_8 hT (by linarith) (by linarith)

theorem hmax_two : hmax (2 : ℚ) = 9 := by
  have e : (2 : ℚ) + 1 / 2 ^ (hmax (2:ℚ) + 1) = 2049/1024 := S_two
  have e2 : (2 : ℚ) ^ (hmax (2:ℚ) + 1) = 2 ^ 10 := by
    have : (1 : ℚ) / 2 ^ (hmax (2:ℚ) + 1) = 1 / 2^10 := by norm_num at e ⊢; linarith
    have hp : (0:ℚ) < 2 ^ (hmax (2:ℚ) + 1) := by positivity
    field_simp at this; linarith
  have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e2 : 2 ^ (hmax (2:ℚ) + 1) = 2 ^ 10)
  omega


/-! ## Part C: run starts in `[2, 65/32)` -/

theorem bit_pred {q : ℕ} (h : 1 ≤ q) : bit (q-1) = 2 * bit q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
  rw [Nat.add_sub_cancel, bit_succ]; ring

theorem bit_pred2 {q : ℕ} (h : 2 ≤ q) : bit (q-2) = 4 * bit q := by
  have e : q - 2 = (q-1) - 1 := by omega
  rw [e, bit_pred (by omega), bit_pred (by omega)]; ring

/-- The run start with θ-prefix `q` (ξ coordinates). -/
def Wq (q0 q1 q2 q3 : ℕ) : ℚ := 65/32 - (bit q0 + bit q1 + bit q2 + bit q3) - bit q3

/-- Common finish: if `2 W - 17/8` is the level-one point of a word `4 :: r` of length `2..5`,
then `W` is a limit in `(2, 33/16)` with `hmax W = endBit + 7 - length`. -/
theorem finish {W : ℚ} {r : Word} (hd : Digits (4 :: r)) (l2 : 2 ≤ (4 :: r).length)
    (l5 : (4 :: r).length ≤ 5) (hT : 2*W - 17/8 = Point 1 (4 :: r)) :
    2 < W ∧ W < 33/16 ∧ Limit W ∧ hmax W = endBit (4 :: r) + 7 - (4 :: r).length := by
  have full := value_le_full (4 :: r) 4 (by omega) hd.1 (fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hd.1).1 i hi))
  have b8 : bit (4 - 1 + (4 :: r).length) ≥ bit 8 := bit_le (by omega)
  have vp := value_pos (show (4 :: r) ≠ [] by simp)
  rw [point_one] at hT
  have e3 : bit (4 - 1) = 1/8 := by norm_num [bit]
  have e8 : bit 8 = 1/256 := by norm_num [bit]
  rw [e3] at full; rw [e8] at b8
  have W₂ : 2 < W := by linarith
  have W₃₃ : W < 33/16 := by linarith
  obtain ⟨-, hl, hh⟩ := win0_fus W₂ W₃₃
  have lim : Limit (Point 1 (4 :: r)) := (level_one_height hd).2.1.mpr (by omega)
  rw [point_one, ← hT] at lim
  have LW := hl.mpr lim
  have h1 := (level_one_height hd).2.2 (by rw [point_one, ← hT]; exact lim.1)
  rw [if_neg (by omega), point_one, ← hT] at h1
  refine ⟨W₂, W₃₃, LW, ?_⟩
  rw [hh LW.1, h1]; omega

theorem runW {q0 q1 q2 q3 : ℕ} (h0 : 6 ≤ q0) (h1 : q0 < q1) (h2 : q1 < q2) (h3 : q2 < q3) :
    Limit (Wq q0 q1 q2 q3) ∧ hmax (Wq q0 q1 q2 q3) = q3 ∧ 2 ≤ Wq q0 q1 q2 q3 ∧
      (Wq q0 q1 q2 q3 = 2 ↔ (q0 = 6 ∧ q1 = 7 ∧ q2 = 8 ∧ q3 = 9)) := by
  have p0 := bit_pred (q := q0) (by omega)
  have p1 := bit_pred (q := q1) (by omega)
  have p2 := bit_pred (q := q2) (by omega)
  have p3 := bit_pred (q := q3) (by omega)
  have p02 := bit_pred2 (q := q0) (by omega)
  have p12 := bit_pred2 (q := q1) (by omega)
  have p22 := bit_pred2 (q := q2) (by omega)
  have p32 := bit_pred2 (q := q3) (by omega)
  have b4 : bit 4 = 1/16 := by norm_num [bit]
  by_cases hA : q2 + 2 ≤ q3
  · have hd : Digits [4, q0-1, q1-1, q2-1, q3-2] := ⟨by simp [Ordered]; omega, by simp; omega⟩
    obtain ⟨W₂, -, LW, hW⟩ := finish (W := Wq q0 q1 q2 q3) hd (by simp) (by simp) (by
      unfold Wq; rw [point_one]; simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [b4]
      linarith)
    simp at hW
    exact ⟨LW, by rw [hW]; omega, W₂.le, ⟨fun h => by linarith,
      fun h => by obtain ⟨_, _, _, _⟩ := h; exfalso; omega⟩⟩
  have e3 : q3 = q2 + 1 := by omega
  subst e3
  by_cases hB : q1 + 2 ≤ q2
  · have hd : Digits [4, q0-1, q1-1, q2-2] := ⟨by simp [Ordered]; omega, by simp; omega⟩
    obtain ⟨W₂, -, LW, hW⟩ := finish (W := Wq q0 q1 q2 (q2+1)) hd (by simp) (by simp) (by
      unfold Wq; rw [point_one]; simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [b4]
      linarith [bit_succ q2])
    simp at hW
    exact ⟨LW, by rw [hW]; omega, W₂.le, ⟨fun h => by linarith,
      fun h => by obtain ⟨_, _, _, _⟩ := h; exfalso; omega⟩⟩
  have e2 : q2 = q1 + 1 := by omega
  subst e2
  by_cases hC : q0 + 2 ≤ q1
  · have hd : Digits [4, q0-1, q1-2] := ⟨by simp [Ordered]; omega, by simp; omega⟩
    obtain ⟨W₂, -, LW, hW⟩ := finish (W := Wq q0 q1 (q1+1) (q1+1+1)) hd (by simp) (by simp) (by
      unfold Wq; rw [point_one]; simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [b4]
      linarith [bit_succ q1, bit_succ (q1+1)])
    simp at hW
    exact ⟨LW, by rw [hW]; omega, W₂.le, ⟨fun h => by linarith,
      fun h => by obtain ⟨_, _, _, _⟩ := h; exfalso; omega⟩⟩
  have e1 : q1 = q0 + 1 := by omega
  subst e1
  by_cases hD : 7 ≤ q0
  · have hd : Digits [4, q0-2] := ⟨by simp [Ordered]; omega, by simp; omega⟩
    obtain ⟨W₂, -, LW, hW⟩ := finish (W := Wq q0 (q0+1) (q0+1+1) (q0+1+1+1)) hd (by simp) (by simp) (by
      unfold Wq; rw [point_one]; simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [b4]
      linarith [bit_succ q0, bit_succ (q0+1), bit_succ (q0+1+1)])
    simp at hW
    exact ⟨LW, by rw [hW]; omega, W₂.le, ⟨fun h => by linarith,
      fun h => by obtain ⟨_, _, _, _⟩ := h; exfalso; omega⟩⟩
  have e0 : q0 = 6 := by omega
  subst e0
  have hW2 : Wq 6 (6+1) (6+1+1) (6+1+1+1) = 2 := by unfold Wq; norm_num [bit]
  rw [hW2]
  exact ⟨BandT_two_limit, hmax_two, le_rfl, ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩⟩

/-! ## Part D: the level-3 cut has the nine-bit prefix -/

def P15 : Word := [1,2,3,4,5]

theorem value_P15 : value P15 = 31/32 := by simp [P15, value, bit]; norm_num

theorem ordered_P15_append {ξ : Word} (ho : Ordered ξ) (h6 : ∀ i ∈ ξ, 6 ≤ i) : Ordered (P15 ++ ξ) := by
  refine List.pairwise_append.mpr ⟨by simp [P15, Ordered], ho, ?_⟩
  intro i hi j hj; have := h6 j hj; simp [P15] at hi; omega

theorem valid_P15_append {ξ : Word} (ho : Ordered ξ) (h6 : ∀ i ∈ ξ, 6 ≤ i) : Valid (P15 ++ ξ) :=
  ⟨⟨ordered_P15_append ho h6, fun i hi => by
    rcases List.mem_append.mp hi with h | h
    · simp [P15] at h; omega
    · have := h6 i h; omega⟩, by simp [P15]⟩

theorem point_P15 (ξ : Word) : Point 3 (P15 ++ ξ) = 65/32 + 1 - value ξ := by
  unfold Point; rw [value_append, value_P15]; norm_num; ring

theorem two_gap_bit (x : ℚ) : 2 * gapOf x = bit (hmax x) := Splits.two_gap x

theorem value_pre (q0 q1 q2 q3 : ℕ) :
    value [1,2,3,4,5,q0,q1,q2,q3] = 31/32 + bit q0 + bit q1 + bit q2 + bit q3 := by
  simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show bit 1 = 1/2 by norm_num [bit], show bit 2 = 1/4 by norm_num [bit],
    show bit 3 = 1/8 by norm_num [bit], show bit 4 = 1/16 by norm_num [bit], show bit 5 = 1/32 by norm_num [bit]]
  ring

def cut3 {q0 q1 q2 q3 t : ℕ} {rest : Word} (h0 : 6 ≤ q0) (h1 : q0 < q1) (h2 : q1 < q2) (h3 : q2 < q3)
    (ht : q3 < t) (hr : ∀ i ∈ rest, t < i) :
    Cut 3 (P15 ++ q0 :: q1 :: q2 :: q3 :: t :: rest) where
  W := Wq q0 q1 q2 q3
  pre := [1,2,3,4,5,q0,q1,q2,q3]
  tail := t :: rest
  runStart := (runW h0 h1 h2 h3).1
  lower := by have := (runW h0 h1 h2 h3).2.2.1; norm_num; linarith
  upper := by
    show Wq q0 q1 q2 q3 + 2 * gapOf (Wq q0 q1 q2 q3) < ((3:ℕ):ℚ)
    rw [two_gap_bit, (runW h0 h1 h2 h3).2.1]; unfold Wq
    have := bit_pos q0; have := bit_pos q1; have := bit_pos q2; have := bit_pos q3
    push_cast; linarith
  split := by simp [P15]
  prefixValue := by
    show value [1,2,3,4,5,q0,q1,q2,q3] = ((3:ℕ):ℚ) - (Wq q0 q1 q2 q3 + 2 * gapOf (Wq q0 q1 q2 q3))
    rw [two_gap_bit, (runW h0 h1 h2 h3).2.1, value_pre]; unfold Wq; push_cast; ring
  prefixGrid := by
    intro i hi; rw [(runW h0 h1 h2 h3).2.1]; simp at hi; omega
  last := by rw [(runW h0 h1 h2 h3).2.1]; simp [endBit]
  tailFine := by
    intro i hi; rw [(runW h0 h1 h2 h3).2.1]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht
    · have := hr i hi; omega
  tailNonempty := by simp

theorem ordered_map_sub {w : Word} (ho : Ordered w) {s : ℕ} (hs : ∀ i ∈ w, s ≤ i) :
    Ordered (w.map (· - s)) := by
  unfold Ordered
  rw [List.pairwise_map]
  exact ho.imp_of_mem (fun {a b} ha hb hab => by have := hs a ha; have := hs b hb; omega)

/-- If `|ξ| ≤ 5` then `Point 3 ([1..5] ++ ξ) - 1` is fusible (its window image has a short level-one word). -/
theorem short_fus {ξ : Word} (ho : Ordered ξ) (h6 : ∀ i ∈ ξ, 6 ≤ i) (hl : ξ.length ≤ 5) :
    IsFusible (Point 3 (P15 ++ ξ) - 1) := by
  rw [point_P15]
  have vl := value_lt ho (k := 5) (fun i hi => by have := h6 i hi; omega)
  have vn := value_nonneg ξ
  norm_num [bit] at vl
  have hd : Digits (4 :: ξ.map (· - 1)) := by
    refine ⟨List.pairwise_cons.mpr ⟨fun j hj => ?_, ordered_map_sub ho (fun i hi => by have := h6 i hi; omega)⟩, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj; have := h6 i hi; omega
    · intro i hi; rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; have := h6 j hj; omega
  have f := (level_one hd).1.mpr (by simp; omega)
  have vs := value_shift (s := 1) (w := ξ) (fun i hi => by have := h6 i hi; omega)
  apply (win0_fus (x := 65/32 + 1 - value ξ - 1) (by linarith) (by linarith)).1.mpr
  convert f using 1
  rw [point_one, value_cons, vs]; norm_num [bit]; ring

/-! ## Part E: one block of the level-3 phase -/

/-- One block. Either the prefix is `[6,7,8,9]` and the transcript drops to level 2 with the
survivors, or a carried prefix `e` (one to four bits, all in `[6, q₃]`) replaces the four bits. -/
theorem step3 {ξ l : Word} (ho : Ordered ξ) (h6 : ∀ i ∈ ξ, 6 ≤ i) (hR : WDL.Reach 3 (P15 ++ ξ) l) :
    ∃ q0 q1 q2 q3 t rest, ξ = q0 :: q1 :: q2 :: q3 :: t :: rest ∧ t - q3 < rest.length ∧
    ((q0 = 6 ∧ q1 = 7 ∧ q2 = 8 ∧ q3 = 9 ∧ WDL.Reach 2 (survivor (t - q3) rest) l ∧
        Valid (survivor (t - q3) rest)) ∨
     (¬ (q0 = 6 ∧ q1 = 7 ∧ q2 = 8 ∧ q3 = 9) ∧ ∃ e : Word, Ordered e ∧ (∀ i ∈ e, 6 ≤ i ∧ i ≤ q3) ∧
        e ≠ [] ∧ e.length ≤ 4 ∧ value e = bit q0 + bit q1 + bit q2 + 2 * bit q3 ∧
        WDL.Reach 3 (P15 ++ (e ++ survivor (t - q3) rest)) l ∧
        Ordered (e ++ survivor (t - q3) rest))) := by
  have hn := WDL.reach_nonfus hR (by norm_num)
  have l6 : 6 ≤ ξ.length := by
    by_contra! h; exact hn (short_fus ho h6 (by omega))
  obtain ⟨q0, q1, q2, q3, t, rest, rfl⟩ : ∃ q0 q1 q2 q3 t rest, ξ = q0 :: q1 :: q2 :: q3 :: t :: rest := by
    match ξ, l6 with
    | q0 :: q1 :: q2 :: q3 :: t :: rest, _ => exact ⟨q0, q1, q2, q3, t, rest, rfl⟩
  have o := ho
  simp only [Ordered, List.pairwise_cons, List.mem_cons] at o
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := o
  have h0 : 6 ≤ q0 := h6 q0 (by simp)
  have a1 : q0 < q1 := o0 q1 (by simp)
  have a2 : q1 < q2 := o1 q2 (by simp)
  have a3 : q2 < q3 := o2 q3 (by simp)
  have a4 : q3 < t := o3 t (by simp)
  have hr : ∀ i ∈ rest, t < i := o4
  have R := runW h0 a1 a2 a3
  let c := cut3 h0 a1 a2 a3 a4 hr
  have hX := valid_P15_append ho h6
  have hW : hmax c.W = q3 := R.2.1
  obtain ⟨-, hs, M, u, hO, hRu⟩ := WDL.reach_step hR hX (by norm_num) c (rfl : c.tail = t :: rest)
  obtain ⟨M', u', -, -, hu', -, hO', -⟩ := exact_exit (by norm_num) hX.1 c (rfl : c.tail = t :: rest) hs
  obtain ⟨rfl, rfl⟩ := hO.unique hO'
  rw [hW] at hs hO
  refine ⟨q0, q1, q2, q3, t, rest, rfl, hs, ?_⟩
  rcases hO with ⟨hW2, hM, hu⟩ | ⟨hW2, hM, e, he, hv, hg, hu⟩
  · -- the lower branch: W = 2
    have w₂ : Wq q0 q1 q2 q3 = 2 := by have : c.W = ((3:ℕ):ℚ) - 1 := hW2; norm_num at this; exact this
    obtain ⟨b0, b1, b2, b3⟩ := R.2.2.2.mp w₂
    subst hM hu
    exact Or.inl ⟨b0, b1, b2, b3, hRu, hu'⟩
  · have w₂ : 2 < Wq q0 q1 q2 q3 := by have : ((3:ℕ):ℚ) - 1 < c.W := hW2; norm_num at this; exact this
    have nb : ¬ (q0 = 6 ∧ q1 = 7 ∧ q2 = 8 ∧ q3 = 9) := fun h => by
      have := R.2.2.2.mpr h; linarith
    subst hM hu
    rw [hW] at hv hg
    -- the carried prefix is [1..5] ++ e'
    obtain ⟨d, hd⟩ : ∃ d : ℚ, d = bit q0 + bit q1 + bit q2 + 2 * bit q3 := ⟨_, rfl⟩
    have b5 : bit 5 = 1/32 := by norm_num [bit]
    have dlt : d < bit 5 := by
      have : Wq q0 q1 q2 q3 = 65/32 - d := by unfold Wq; rw [hd]; ring
      rw [b5]; linarith
    have dpos : 0 < d := by
      have := bit_pos q0; have := bit_pos q1; have := bit_pos q2; have := bit_pos q3
      rw [hd]; linarith
    have gd : Grid d (5 + (q3 - 5)) := by
      rw [show 5 + (q3 - 5) = q3 by omega]
      have g := fun i (h : i ≤ q3) => gPow i q3 h
      have e2 : 2 * bit q3 = bit (q3 - 1) := (bit_pred (by omega)).symm
      rw [hd, e2]
      exact gAdd (gAdd (gAdd (g q0 (by omega)) (g q1 (by omega))) (g q2 (by omega))) (g (q3-1) (by omega))
    obtain ⟨e', oe', ve', me'⟩ := digits_of_grid (q3 - 5) 5 d gd dpos.le dlt
    have hvpre : value c.pre = 31/32 + bit q0 + bit q1 + bit q2 + bit q3 := by
      exact value_pre q0 q1 q2 q3
    have he_eq : e = P15 ++ e' := by
      apply value_injective he.1 (ordered_P15_append oe' (fun i hi => by have := (me' i hi).1; omega))
      rw [hv, value_append, value_P15, ve', hvpre, hd]; ring
    -- length bound from the carried-prefix lemma
    have hOpre : Ordered c.pre := (List.pairwise_append.mp (c.split ▸ hX.1.1)).1
    obtain ⟨e2, he2, hv2, -, hle⟩ := carried_prefix c hOpre hW2
    have e2eq : e2 = e := by
      apply value_injective he2.1 he.1
      rw [hv2, hv, hvpre]
      show ((3:ℕ):ℚ) - Wq q0 q1 q2 q3 = _
      unfold Wq; push_cast; ring
    have plen : c.pre.length = 9 := rfl
    rw [e2eq, he_eq, plen] at hle
    simp [P15] at hle
    refine Or.inr ⟨nb, e', oe', fun i hi => ⟨by have := (me' i hi).1; omega, by have := (me' i hi).2; omega⟩,
      ?_, by omega, by rw [ve', hd], ?_, ?_⟩
    · intro h; rw [h] at ve'; simp [value] at ve'; linarith
    · rw [he_eq, List.append_assoc] at hRu; exact hRu
    · rw [he_eq, List.append_assoc] at hu'
      exact (List.pairwise_append.mp hu'.1.1).2.1

/-! ## Part F: the level-3 phase, with three potentials -/

/-- The head of a carried prefix: it is `q₀` (then any length) or `q₀ - 1` (then one bit). -/
theorem carry_head {q0 q1 q2 q3 x : ℕ} {e2 : Word} (h0 : 6 ≤ q0) (h1 : q0 < q1) (h2 : q1 < q2) (h3 : q2 < q3)
    (oe : Ordered (x :: e2)) (ve : value (x :: e2) = bit q0 + bit q1 + bit q2 + 2 * bit q3) :
    x ≤ q0 ∧ q0 ≤ x + 1 ∧ (x + 1 = q0 → e2 = []) := by
  have hb := head_bounds oe
  rw [ve] at hb
  have pq := bit_pred (q := q0) (by omega)
  have b1 := bit_pos q1; have b2 := bit_pos q2; have b3 := bit_pos q3
  have full := value_le_full [q0, q1, q2, q3] q0 (by omega) (by simp [Ordered]; omega)
    (by intro i hi; simp at hi; omega)
  have hv4 : value [q0, q1, q2, q3] = bit q0 + bit q1 + bit q2 + bit q3 := by simp [value]; ring
  have b03 : bit q3 ≤ bit (q0 - 1 + [q0, q1, q2, q3].length) := bit_le (by simp; omega)
  have top : bit q0 + bit q1 + bit q2 + 2 * bit q3 ≤ bit (q0 - 1) := by linarith
  have xle : x ≤ q0 := by
    by_contra! hx
    have : 2 * bit x ≤ bit q0 := by
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
      rw [bit_succ]; have := bit_le (show q0 ≤ k by omega); linarith
    linarith
  have xge : q0 ≤ x + 1 := by
    by_contra! hx
    have : bit (q0 - 1) < bit x := bit_lt (by omega)
    linarith
  refine ⟨xle, xge, fun hx => ?_⟩
  have ex : x = q0 - 1 := by omega
  subst ex
  have v1 : value [q0 - 1] = bit (q0 - 1) := by
    simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have eqv : value ((q0 - 1) :: e2) = value [q0 - 1] := by
    rw [ve, v1]; exact le_antisymm top hb.1
  have := value_injective oe (by simp [Ordered]) eqv
  simpa using this

theorem drop_map_comm (f : ℕ → ℕ) : ∀ (n : ℕ) (l : Word), (l.map f).drop n = (l.drop n).map f
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, _ :: l => drop_map_comm f n l

theorem drop_drop' : ∀ (m n : ℕ) (l : Word), (l.drop m).drop n = l.drop (m + n)
  | 0, n, l => by simp
  | _+1, n, [] => by simp
  | m+1, n, _ :: l => by rw [show m + 1 + n = (m + n) + 1 by omega]; exact drop_drop' m n l

theorem surv_eq {ξ0 rest : Word} {C S s t : ℕ} (h : t :: rest = (ξ0.drop C).map (· - S)) :
    survivor s rest = (ξ0.drop (C + 1 + s)).map (· - (S + s)) := by
  have hr : rest = (ξ0.drop (C + 1)).map (· - S) := by
    have := congrArg (List.drop 1) h
    rw [drop_map_comm, drop_drop'] at this
    exact this
  rw [hr]; unfold survivor
  rw [drop_map_comm, drop_drop', List.map_map]
  congr 1
  funext x; simp [Function.comp_def, Nat.sub_sub]

theorem drop_append_le : ∀ (n : ℕ) (e L : Word), e.length ≤ n → (e ++ L).drop n = L.drop (n - e.length)
  | n, [], L, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | n+1, _ :: e, L, h => by
    simp only [List.cons_append, List.drop_succ_cons, List.length_cons]
    rw [drop_append_le n e L (by simp at h; omega)]
    congr 1; omega

theorem drop_four {e L : Word} (he : e.length ≤ 4) : (e ++ L).drop 4 = L.drop (4 - e.length) :=
  drop_append_le 4 e L he

/-- **The phase.** From a state of the level-3 transcript with the potentials, the transcript drops
to level 2 at `σ = map (· - S') (drop C' ξ₀)` with `2L ≤ 2C' - S'` and `L ≤ C' - S' + 1`. -/
theorem phase (ξ0 : Word) (L : ℕ) (h6L : 6 ≤ L)
    (hfirst : ∀ rest, ξ0 ≠ 6 :: 7 :: 8 :: 9 :: 10 :: rest) :
    ∀ (N : ℕ) (ξ : Word) (C S : ℕ) (l : Word), ξ.length ≤ N → Ordered ξ → (∀ i ∈ ξ, 6 ≤ i) →
      ξ.drop 4 = (ξ0.drop C).map (· - S) → (C = 4 → S = 0 ∧ ξ = ξ0) → 4 ≤ C →
      startBit ξ ≤ L →
      (8 : ℤ) + 9 * L ≤ 2 * C - S + 9 * startBit ξ →
      (4 : ℤ) + 3 * L ≤ C - S + 3 * startBit ξ →
      (C = 4 ∨ (11 : ℤ) + 9 * L ≤ 2 * C - S + 9 * startBit ξ ∨ startBit ξ < L) →
      WDL.Reach 3 (P15 ++ ξ) l →
      ∃ (C' S' : ℕ) (σ : Word), WDL.Reach 2 σ l ∧ Valid σ ∧ σ = (ξ0.drop C').map (· - S') ∧ 1 ≤ S' ∧
        (2 * L : ℤ) ≤ 2 * C' - S' ∧ (L : ℤ) ≤ C' - S' + 1 := by
  intro N
  induction N with
  | zero =>
    intro ξ C S l hl ho h6 _ _ _ _ _ _ _ hR
    obtain ⟨q0, q1, q2, q3, t, rest, rfl, -⟩ := step3 ho h6 hR
    simp at hl
  | succ N ih =>
    intro ξ C S l hl ho h6 hd hC4 hC hlead I1 I2 I3 hR
    obtain ⟨q0, q1, q2, q3, t, rest, rfl, hs, hcase⟩ := step3 ho h6 hR
    have o := ho
    simp only [Ordered, List.pairwise_cons, List.mem_cons] at o
    obtain ⟨o0, o1, o2, o3, o4, -⟩ := o
    have a1 : q0 < q1 := o0 q1 (by simp)
    have a2 : q1 < q2 := o1 q2 (by simp)
    have a3 : q2 < q3 := o2 q3 (by simp)
    have a4 : q3 < t := o3 t (by simp)
    have h0 : 6 ≤ q0 := h6 q0 (by simp)
    have sb : startBit (q0 :: q1 :: q2 :: q3 :: t :: rest) = q0 := rfl
    rw [sb] at hlead I1 I2 I3
    have hd' : t :: rest = (ξ0.drop C).map (· - S) := hd
    have hsv := surv_eq (s := t - q3) hd'
    have os := ordered_survivor (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp ho).2).2).2).2 (Nat.sub_le t q3)
    rw [Nat.sub_sub_self a4.le] at os
    rcases hcase with ⟨b0, b1, b2, b3, hR2, hV⟩ | ⟨nb, e, oe, me, ene, elen, ve, hR3, oξ'⟩
    · -- drop to level 2
      subst b0 b1 b2 b3
      refine ⟨C + 1 + (t - 9), S + (t - 9), _, hR2, hV, hsv, by omega, ?_, by omega⟩
      rcases I3 with h4 | h11 | hlt
      · obtain ⟨hS0, hξ⟩ := hC4 h4
        have t10 : t ≠ 10 := fun h => hfirst rest (by rw [← hξ, h])
        subst hS0; subst h4
        omega
      · omega
      · omega
    · -- a same-level block
      obtain ⟨x, e2, rfl⟩ : ∃ x e2, e = x :: e2 := by
        cases e with
        | nil => exact (ene rfl).elim
        | cons x e2 => exact ⟨x, e2, rfl⟩
      obtain ⟨xle, xge, x1⟩ := carry_head h0 a1 a2 a3 oe ve
      have m4 := elen
      have m4' := elen
      have slen : (survivor (t - q3) rest).length = rest.length - (t - q3) := by simp [survivor]
      have lenlt : (x :: e2 ++ survivor (t - q3) rest).length ≤ N := by
        simp only [List.length_append, List.length_cons] at hl m4' ⊢; rw [slen]; omega
      have h6' : ∀ i ∈ x :: e2 ++ survivor (t - q3) rest, 6 ≤ i := by
        intro i hi; rcases List.mem_append.mp hi with h | h
        · exact (me i h).1
        · have := os.2 i h; omega
      have hd'' : (x :: e2 ++ survivor (t - q3) rest).drop 4 =
          (ξ0.drop (C + 1 + (t - q3) + (4 - (x :: e2).length))).map (· - (S + (t - q3))) := by
        rw [drop_four m4, hsv, drop_map_comm, drop_drop']
      have sb' : startBit (x :: e2 ++ survivor (t - q3) rest) = x := rfl
      have hm : (x :: e2).length = e2.length + 1 := rfl
      have key := ih (x :: e2 ++ survivor (t - q3) rest) (C + 1 + (t - q3) + (4 - (x :: e2).length))
        (S + (t - q3)) l lenlt oξ' h6' hd'' (fun h => absurd h (by omega)) (by omega) (by rw [sb']; omega)
      rw [sb', hm] at key
      by_cases hx : x + 1 = q0
      · have e2n := x1 hx
        subst e2n
        simp only [List.length_nil] at key
        exact key (by push_cast; omega) (by push_cast; omega) (Or.inr (Or.inr (by omega))) hR3
      · have xq : x = q0 := by omega
        subst xq
        refine key (by push_cast; omega) (by push_cast; omega) ?_ hR3
        rcases I3 with h4 | h11 | hlt
        · right; left; push_cast; omega
        · right; left; push_cast; omega
        · right; right; omega


/-! ## Part G: counting gives Dom and the Def gap -/

theorem pc_le_self_of_le_one {c : ℕ} (h : c ≤ 1) : pc c ≤ c := by
  interval_cases c
  · simp [pc_zero]
  · simp [pc_one]

/-- Step (a): `value ξ = value α + value (Y + 1)` (all ordered) puts the `(n+m)`-th bit of `ξ`
at or after `Y m + 1`, and `|ξ| ≤ |Y| + n`, `n = |α|`. -/
theorem shift_dom {ξ α Y : Word} (hξ : Ordered ξ) (hα : Ordered α) (hY : Ordered Y)
    (hv : value ξ = value α + value (Y.map (· + 1))) :
    ξ.length ≤ Y.length + α.length ∧ ∀ m j (hj : j < ξ.length), m + α.length = j →
      ∃ hmY : m < Y.length, Y[m] + 1 ≤ ξ[j] := by
  have hβ : Ordered (Y.map (· + 1)) := by
    unfold Ordered; rw [List.pairwise_map]; exact hY.imp (fun h => by omega)
  have hc : ∀ T, 0 ≤ T → cnt ξ T ≤ cnt (Y.map (· + 1)) T + α.length := by
    intro T _
    obtain ⟨e, c1, c2⟩ := carry_spec hξ hα hβ hv T
    have p := pc_add (num α T + num (Y.map (· + 1)) T) (carry ξ α (Y.map (· + 1)) T)
    have p2 := pc_add (num α T) (num (Y.map (· + 1)) T)
    rw [← e, pc_num hξ T] at p
    rw [pc_num hα T, pc_num hβ T] at p2
    have p3 := pc_le_self_of_le_one c1
    have la := cnt_le_length α T
    by_cases h1 : carry ξ α (Y.map (· + 1)) T = 1
    · have := (c2 h1).1; omega
    · omega
  obtain ⟨hlen, hidx⟩ := cnt_to_idx hβ hξ hc
  simp only [List.length_map] at hlen
  refine ⟨hlen, fun m j hj hmj => ?_⟩
  subst hmj
  obtain ⟨hmβ, h⟩ := hidx m hj
  have hmY : m < Y.length := by simpa using hmβ
  refine ⟨hmY, ?_⟩
  have h' := h (by rw [List.getElem?_eq_getElem hmβ, Option.getD_some, List.getElem_map]; omega)
  rw [List.getElem?_eq_getElem hmβ, List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some,
    List.getElem_map] at h'
  exact h'

theorem startBit_eq {w : Word} (h : 0 < w.length) : startBit w = w[0] := by
  cases w with
  | nil => simp at h
  | cons z zs => rfl

/-- Dom and a Def gap of at least one from the phase inequalities. -/
theorem dom_gap {ξ Y σ : Word} {n C S : ℕ} (hY : Ordered Y)
    (hlen : ξ.length ≤ Y.length + n)
    (hidx : ∀ m j (hj : j < ξ.length), m + n = j → ∃ hmY : m < Y.length, Y[m] + 1 ≤ ξ[j])
    (hσ : σ = (ξ.drop C).map (· - S)) (hne : σ ≠ [])
    (h1 : (n : ℤ) ≤ C - S + 1) (h2 : (2 * n : ℤ) ≤ 2 * C - S) :
    Dom Y σ ∧ Def σ + 1 ≤ Def Y := by
  subst hσ
  have hlσ : ((ξ.drop C).map (· - S)).length = ξ.length - C := by simp
  have hCξ : C < ξ.length := by
    have := List.length_pos_iff.mpr hne; omega
  have hnC : n ≤ C := by omega
  have bitσ : ∀ k (hk : k < ((ξ.drop C).map (· - S)).length) (hkY : k < Y.length),
      Y[k] + (C - n) + 1 ≤ ((ξ.drop C).map (· - S))[k] + S := by
    intro k hk hkY
    have hCk : C + k < ξ.length := by omega
    obtain ⟨hmY, hle⟩ := hidx (C - n + k) (C + k) hCk (by omega)
    have gap := ordered_gap hY (C - n) k (C - n + k) hkY hmY (by omega)
    have e : ((ξ.drop C).map (· - S))[k] = ξ[C + k] - S := by
      simp [List.getElem_map, List.getElem_drop]
    rw [e]; omega
  refine ⟨⟨?_, fun k hx hy => ?_⟩, ?_⟩
  · rw [hlσ]; omega
  · have := bitσ k hx hy; omega
  · have hx0 : 0 < ((ξ.drop C).map (· - S)).length := List.length_pos_iff.mpr hne
    have hY0 : 0 < Y.length := by
      obtain ⟨h, -⟩ := hidx (C - n) C hCξ (by omega); omega
    have b0 := bitσ 0 hx0 hY0
    unfold Def
    rw [startBit_eq hx0, startBit_eq hY0, hlσ]
    omega

/-! ## Part H helpers (word level) -/

theorem head_eq_of_bounds {x y : ℕ} {V : ℚ} (hx : bit x ≤ V ∧ V < 2 * bit x) (hy : bit y ≤ V ∧ V < 2 * bit y) :
    x = y := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : 2 * bit y ≤ bit x := by
      have := bit_le (show x + 1 ≤ y by omega); rw [bit_succ] at this; linarith
    linarith [hx.1, hy.2]
  · have : 2 * bit x ≤ bit y := by
      have := bit_le (show y + 1 ≤ x by omega); rw [bit_succ] at this; linarith
    linarith [hy.1, hx.2]

theorem grid_half {x : ℚ} {n : ℕ} (h : Grid x n) : Grid (x / 2) (n + 1) := by
  obtain ⟨X, rfl⟩ := h; exact ⟨X, by rw [pow_succ]; field_simp⟩

theorem limit_65_32 : Limit (65/32 : ℚ) := by
  have hd : Digits [4] := ⟨by simp [Ordered], by simp⟩
  have l := (level_one hd).2.mpr (by simp)
  apply (win0_fus (x := 65/32) (by norm_num) (by norm_num)).2.1.mpr
  convert l using 1; rw [point_one]; simp [value, bit]; norm_num

end LemmaT
end
end FusibleNumber.Theorem6

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value Dom Def startBit level_one_all bit Ordered Digits
  digits_of_grid head_bounds bit_le bit_lt bit_pos value_shift value_pos value_lt)
noncomputable section
namespace LowT

/-- ScreenLow. In a residual low row the small operand is in
window zero over base 1 (`a < 33/16`) and the right deficit is below the window slack:
`3 - b < λ = s(v) + 1 - u`. -/
def ScreenLow : Prop := ∀ P v a b n, PairedHigh P v a b n → 2 < v → v < 33/16 → a < 17/8 → b < 3 →
  HeightIHFromOne P → a < 33/16 ∧ 3 - b < (v + gapOf v) + 1 - (P + gapOf P)

theorem grid_two (n : ℕ) : EnxLimit.Grid (2 : ℚ) n := ⟨2 * 2^n, by push_cast; field_simp⟩

/-- **Lemma T + its use: `LowRowsResidual` from the screen.** -/
theorem lowRowsResidual_of_screen (scr : ScreenLow) : MD.LowRowsResidual := by
  intro P v a b n row v2 v33 a17 b3 ih
  obtain ⟨a33, hBl⟩ := scr P v a b n row v2 v33 a17 b3 ih
  have gP : IH P := fun t ht lt => (ih t ht lt).1
  have iv := row.window
  have hv : IsFusible v := iv.1
  have sval : (a + b + 1) / 2 = P + gapOf P := row.split.value
  have hfa := row.split.left
  have hfb := row.split.right
  have za : v + 2 * gapOf v ≤ a := row.high
  have ab := row.ordered
  have g0 := gapOf_pos v
  have a2 : 2 < a := by linarith
  have v1 : v + 1 ≤ P + gapOf P := Band.base_add_one_le iv
  have bb := Band.band_bounds row (by linarith)
  have bP : b < P := by linarith [bb.2.1]
  have sn : IsSucc (P + gapOf P) := ⟨P, row.pred.1, rfl⟩
  have bs : IsSucc b := by
    by_contra ns
    exact (R2.limit_fuse_ns hfb (by linarith) ns hfa row.split.swap.valid) (row.split.swap.value.symm ▸ sn)
  -- the three words
  let A := 33/16 - a
  let B := 3 - b
  let θ := A + B
  have Apos : 0 < A := by dsimp only [A]; linarith
  have Alt : A < 1/16 := by dsimp only [A]; linarith
  have Bpos : 0 < B := by dsimp only [B]; linarith
  have Blt : B < 1 := by dsimp only [B]; linarith
  have θlt : θ < 1/16 := by dsimp only [θ, A, B]; linarith
  let K := hmax a + hmax b + 5
  have ga : EnxLimit.Grid a K := Splits.gridF hfa (by omega)
  have gb : EnxLimit.Grid b K := Splits.gridF hfb (by omega)
  have g3316 : EnxLimit.Grid (33/16 : ℚ) K := by
    have := gAdd (grid_two K) (gPow 4 K (by omega)); norm_num at this; exact this
  have g3 : EnxLimit.Grid (3 : ℚ) K := ⟨3 * 2^K, by push_cast; field_simp⟩
  have gA : EnxLimit.Grid A K := gSub g3316 ga
  have gB : EnxLimit.Grid B K := gSub g3 gb
  have gθ2 : EnxLimit.Grid (θ / 2) (5 + (K + 1 - 5)) := by
    rw [show 5 + (K + 1 - 5) = K + 1 by omega]; exact Theorem6.LemmaT.grid_half (gAdd gA gB)
  have gA2 : EnxLimit.Grid (A / 2) (5 + (K + 1 - 5)) := by
    rw [show 5 + (K + 1 - 5) = K + 1 by omega]; exact Theorem6.LemmaT.grid_half gA
  have b5 : bit 5 = 1/32 := by norm_num [bit]
  obtain ⟨ξ, oξ, vξ, mξ⟩ := digits_of_grid (K + 1 - 5) 5 (θ / 2) gθ2 (by linarith)
    (by rw [b5]; linarith)
  obtain ⟨α, oα, vα, mα⟩ := digits_of_grid (K + 1 - 5) 5 (A / 2) gA2 (by linarith) (by rw [b5]; linarith)
  obtain ⟨Y, oY, vY, mY⟩ := digits_of_grid K 0 B (by rw [zero_add]; exact gB) Bpos.le
    (by rw [show bit 0 = (1:ℚ) by norm_num [bit]]; exact Blt)
  have h6ξ : ∀ i ∈ ξ, 6 ≤ i := fun i hi => (mξ i hi).1
  have h6α : ∀ i ∈ α, 6 ≤ i := fun i hi => (mα i hi).1
  -- u's word
  have hX := Theorem6.LemmaT.valid_P15_append oξ h6ξ
  have eX : Point 3 (Theorem6.LemmaT.P15 ++ ξ) = P + gapOf P := by
    rw [Theorem6.LemmaT.point_P15, vξ]; dsimp only [θ, A, B]; linarith
  have nlu : ¬ Limit (P + gapOf P) := fun h => h.2.2 sn
  obtain ⟨X', hRX, dX⟩ := Band.leaf_of_nonlimit hX eX nlu
  -- a's level-one image bounds |α| by its lead
  have ξne : ξ ≠ [] := by intro h; rw [h] at vξ; simp [Theorem6.value] at vξ; dsimp only [θ] at vξ; linarith
  have αne : α ≠ [] := by intro h; rw [h] at vα; simp [Theorem6.value] at vα; linarith
  obtain ⟨L, ξr, hξeq⟩ : ∃ L ξr, ξ = L :: ξr := by
    cases ξ with
    | nil => exact (ξne rfl).elim
    | cons L ξr => exact ⟨L, ξr, rfl⟩
  obtain ⟨α0, αr, hαeq⟩ : ∃ α0 αr, α = α0 :: αr := by
    cases α with
    | nil => exact (αne rfl).elim
    | cons α0 αr => exact ⟨α0, αr, rfl⟩
  have L6 : 6 ≤ L := h6ξ L (by rw [hξeq]; simp)
  have α6 : 6 ≤ α0 := h6α α0 (by rw [hαeq]; simp)
  have nα : α.length ≤ α0 := by
    have hTa := (Theorem6.LemmaT.win0_fus a2 a33).1.mp hfa
    have hd : Digits (α.map (· - 2)) := by
      refine ⟨Theorem6.LemmaT.ordered_map_sub oα (fun i hi => by have := h6α i hi; omega), ?_⟩
      intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; have := h6α j hj; omega
    have vs := value_shift (s := 2) (w := α) (fun i hi => by have := h6α i hi; omega)
    have pt : Point 1 (α.map (· - 2)) = 2 * a - 17/8 := by
      rw [Theorem6.LemmaT.point_one, vs, vα]; dsimp only [A]; norm_num; ring
    rw [← pt] at hTa
    rw [hαeq] at hd hTa
    simp only [List.map_cons] at hd hTa
    have := (Theorem6.level_one hd).1.mp hTa
    rw [hαeq]; simp only [List.length_cons, List.length_map] at this ⊢; omega
  -- the lead condition from the screen: head α = head ξ
  have lead : α0 = L := by
    let lam := (v + gapOf v) + 1 - (P + gapOf P)
    have hiv := iv.2.2.2.2
    simp only [Set.mem_Ico] at hiv
    have e1 : (v + gapOf v) - v = gapOf v := by ring
    rw [e1] at hiv
    have dl := Splits.div_pow_le (A := gapOf v) g0.le (Nat.zero_le n)
    simp at dl
    have pn : 0 < gapOf v / 2^(n+1) := by positivity
    have lam_pos : 0 < lam := by dsimp only [lam]; linarith
    have lam_lt : lam < gapOf v := by
      have le : lam ≤ gapOf v := by dsimp only [lam]; linarith
      rcases le.lt_or_eq with h | h
      · exact h
      · exfalso
        have e : P + gapOf P = v + 1 := by dsimp only [lam] at h; linarith
        exact (Theorem6.add_one_limit hv).2.2 (e ▸ sn)
    -- hmax v ≥ 5
    have h5 : 5 ≤ hmax v := by
      by_contra! h
      have g4 := gUp (Splits.gridF hv le_rfl) (show hmax v ≤ 4 by omega)
      have := gStep (grid_two 4) g4 v2
      norm_num at this; linarith
    let θt := 1/16 - 2 * ((v + gapOf v) - 2)
    have θeq : θ = θt + 2 * lam := by dsimp only [θ, A, B, θt, lam]; linarith
    have tg : 2 * gapOf v = bit (hmax v) := Splits.two_gap v
    have gθt : EnxLimit.Grid θt (hmax v) := by
      have gv := Splits.gridF hv (le_refl (hmax v))
      have e : θt = 1/16 - (v + v + bit (hmax v)) + 4 := by dsimp only [θt]; rw [← tg]; ring
      rw [e]
      exact gAdd (gSub (gPow 4 _ (by omega)) (gAdd (gAdd gv gv) (gPow _ _ le_rfl))) ⟨4 * 2^(hmax v), by push_cast; field_simp⟩
    -- θt > 0: s(v) < 65/32
    have vlt : v < 65/32 := by linarith
    have f6532 := Theorem6.LemmaT.limit_65_32
    have svle : v + gapOf v ≤ 65/32 := by
      by_contra! h
      exact (FusibleNumber.succ_eq hv).2 _ f6532.1 ⟨vlt, by unfold gapOf at h; exact h⟩
    have svne : v + gapOf v ≠ 65/32 := fun h => f6532.2.2 (h ▸ ⟨v, hv, rfl⟩)
    have θtpos : 0 < θt := by dsimp only [θt]; have := lt_of_le_of_ne svle svne; linarith
    have θtge : bit (hmax v) ≤ θt := by
      have := gStep ⟨0, by simp⟩ gθt θtpos; simpa using this
    -- bounds on ξ's head
    have hbξ := head_bounds (hξeq ▸ oξ)
    rw [← hξeq, vξ] at hbξ
    have hbα := head_bounds (hαeq ▸ oα)
    rw [← hαeq, vα] at hbα
    have bhalf : bit (hmax v + 1) = bit (hmax v) / 2 := Theorem6.bit_succ _
    have Lle : L ≤ hmax v + 1 := by
      by_contra! h
      have : bit (L - 1) ≤ bit (hmax v + 1) := bit_le (by omega)
      have e2 := Theorem6.LemmaT.bit_pred (q := L) (by omega)
      linarith
    have gl : gapOf v = 1 / 2 ^ (hmax v + 1) := rfl
    have bLt : bit L ≤ θt / 2 := by
      by_contra! h
      have g1 : EnxLimit.Grid (θt / 2) (hmax v + 1) := Theorem6.LemmaT.grid_half gθt
      have g2 : EnxLimit.Grid (bit L) (hmax v + 1) := gPow L _ Lle
      have := gStep g1 g2 h
      linarith [hbξ.1]
    have Bl : B < lam := hBl
    have hA : A = θ - B := by dsimp only [θ]; ring
    apply Theorem6.LemmaT.head_eq_of_bounds (V := A / 2) ⟨hbα.1, hbα.2⟩
    constructor
    · rw [hA]; linarith
    · rw [hA]; linarith [hbξ.2]
  -- not the base-2 start
  have uξ : P + gapOf P = 65/32 + 1 - value ξ := by rw [← eX, Theorem6.LemmaT.point_P15]
  have hfirst : ∀ rest, ξ ≠ 6 :: 7 :: 8 :: 9 :: 10 :: rest := by
    intro rest h
    have hn := FusibleNumber.Theorem6.WDL.reach_nonfus hRX (by norm_num)
    rw [eX] at hn
    have o := oξ
    rw [h] at o
    simp only [Ordered, List.pairwise_cons, List.mem_cons] at o
    obtain ⟨-, -, -, -, o4, o5⟩ := o
    have hv2 : value ξ = 31/1024 + value rest := by
      rw [h]; simp [Theorem6.value, bit]; norm_num; ring
    have S2 : (2:ℚ) + gapOf 2 = 2049/1024 := Theorem6.LemmaT.S_two
    have h2f : IsFusible (2:ℚ) := by simpa using Theorem6.integer_fusible 2
    have hiv := iv.2.2.2.2
    simp only [Set.mem_Ico] at hiv
    have e1 : (v + gapOf v) - v = gapOf v := by ring
    rw [e1] at hiv
    have dl := Splits.div_pow_le (A := gapOf v) g0.le (Nat.zero_le n)
    simp at dl
    by_cases hr0 : rest = []
    · -- rest = []: u - 1 = s(2) is fusible
      apply hn
      have e : P + gapOf P - 1 = 2 + gapOf 2 := by
        rw [S2, uξ, hv2, hr0]; simp [Theorem6.value]; norm_num
      rw [e]
      exact (succ_eq h2f).1
    · -- 2 < v ≤ u - 1 < s(2): no fusible there
      have vr := value_pos hr0
      have vle : v ≤ P + gapOf P - 1 := by linarith
      have ult : P + gapOf P - 1 < 2049/1024 := by rw [uξ, hv2]; linarith
      exact (succ_eq h2f).2 v hv ⟨v2, by unfold gapOf at S2; linarith⟩
  -- the phase
  have L4 : (startBit ξ) = L := by rw [hξeq]; rfl
  obtain ⟨C', S', σ, hR2, hVσ, hσ, hS1, i1, i2⟩ :=
    Theorem6.LemmaT.phase ξ L L6 hfirst ξ.length ξ 4 0 X' le_rfl oξ h6ξ (by simp)
      (fun _ => ⟨rfl, rfl⟩) le_rfl (by rw [L4]) (by rw [L4]; push_cast; omega)
      (by rw [L4]; push_cast; omega) (Or.inl rfl) hRX
  -- counting
  have hsum : value ξ = value α + value (Y.map (· + 1)) := by
    rw [Theorem6.LemmaT.value_map_succ, vξ, vα, vY]; dsimp only [θ]; ring
  obtain ⟨hlen, hidx⟩ := Theorem6.LemmaT.shift_dom oξ oα oY hsum
  have nL : α.length ≤ L := by rw [← lead]; exact nα
  obtain ⟨d, gapd⟩ := Theorem6.LemmaT.dom_gap oY hlen hidx hσ hVσ.2 (by omega) (by omega)
  -- b's transcript
  have hVY : Valid Y := ⟨⟨oY, fun i hi => (mY i hi).1⟩, by
    intro h; rw [h] at vY; simp [Theorem6.value] at vY; linarith⟩
  have eY : Point 2 Y = b := by unfold Point; rw [vY]; dsimp only [B]; norm_num
  rcases FusibleNumber.Theorem6.WDL.transcript (N := 2) (by norm_num) hVY with ⟨q, k, w, lq⟩ | ⟨Y', hRY⟩
  · exact (eY ▸ w.inverse_limit lq).2.2 bs
  obtain ⟨-, gw⟩ := FusibleNumber.Theorem6.WDL.wdl_two hVσ hVY d hRY hR2
  obtain ⟨hl, k, w⟩ := hRY.trace hVY
  have hf1 := (w.forward gP (eY ▸ bP) (eY ▸ hfb)).1
  have hb := (level_one_all Y' hl).1.mp hf1
  have : Def Y' ≤ 2 := by unfold Def; omega
  omega

/-- **7.1 below 13/4** from the strict-star leaf premise, the screen and the special bases. -/
theorem conj_below_13_4_T (leaf : Band.StarLeafBand) (scr : ScreenLow) (base : Band.BaseBand)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  MD.conj_below_13_4_md leaf (lowRowsResidual_of_screen scr) base iv hq hlt

end LowT
end

#print axioms LowT.lowRowsResidual_of_screen
#print axioms LowT.conj_below_13_4_T
#print axioms Theorem6.LemmaT.hmax_two
#print axioms Theorem6.LemmaT.runW
#print axioms Theorem6.LemmaT.step3
#print axioms Theorem6.LemmaT.phase
#print axioms Theorem6.LemmaT.shift_dom
#print axioms Theorem6.LemmaT.dom_gap
end FusibleNumber.TheoremC.HeightBridge
