module
public import OneSixteenth.CertNear
public import OneSixteenth.CertSec

@[expose] public section


/-! One cell of data per pair `(n,t)`, covering every alternative, and tables of cells. -/
namespace FangHuang
open Finset

/-- Gaps of `split.h4` for the largest bias `b ≥ 3/4`: an entry `(l, r, G)` gives the gap
`G/1000` for `l/1000 ≤ b ≤ r/1000`. Entries with right end at most `977` are proved in
`split_h4_le977` (LargeCoord.lean), the other nine in `split_h4_high` (Completion.lean). -/
def g4tab : List (ℕ × ℕ × ℕ) := [(750, 752, 128), (752, 753, 129), (753, 755, 130), (755, 756, 131), (756, 758, 132), (758, 759, 133), (759, 761, 134), (761, 762, 135), (762, 764, 136), (764, 766, 137), (766, 767, 138), (767, 769, 139), (769, 771, 140), (771, 773, 141), (773, 775, 142), (775, 777, 143), (777, 779, 144), (779, 781, 145), (781, 783, 146), (783, 786, 147), (786, 788, 148), (788, 791, 149), (791, 794, 150), (794, 797, 151), (797, 800, 152), (800, 804, 153), (804, 809, 154), (809, 815, 155), (815, 841, 156), (841, 848, 155), (848, 852, 154), (852, 856, 153), (856, 860, 152), (860, 863, 151), (863, 865, 150), (865, 868, 149), (868, 870, 148), (870, 873, 147), (873, 875, 146), (875, 877, 145), (877, 879, 144), (879, 881, 143), (881, 883, 142), (883, 885, 141), (885, 886, 140), (886, 888, 139), (888, 890, 138), (890, 891, 137), (891, 893, 136), (893, 894, 135), (894, 896, 134), (896, 897, 133), (897, 899, 132), (899, 900, 131), (900, 901, 130), (901, 903, 129), (903, 904, 128), (904, 905, 127), (905, 906, 126), (906, 908, 125), (908, 909, 124), (909, 910, 123), (910, 911, 122), (911, 912, 121), (912, 914, 120), (914, 915, 119), (915, 916, 118), (916, 917, 117), (917, 918, 116), (918, 919, 115), (919, 920, 114), (920, 921, 113), (921, 922, 112), (922, 923, 111), (923, 924, 110), (924, 925, 109), (925, 926, 108), (926, 927, 107), (927, 928, 106), (928, 929, 105), (929, 930, 104), (930, 931, 103), (931, 932, 102), (932, 933, 101), (933, 934, 100), (934, 935, 99), (935, 936, 98), (936, 937, 96), (937, 938, 95), (938, 939, 94), (939, 940, 93), (940, 941, 92), (941, 942, 91), (942, 943, 89), (943, 944, 88), (944, 945, 87), (945, 946, 86), (946, 947, 84), (947, 948, 83), (948, 949, 82), (949, 950, 81), (950, 951, 79), (951, 952, 78), (952, 953, 77), (953, 954, 75), (954, 955, 74), (955, 956, 73), (956, 957, 71), (957, 958, 70), (958, 959, 68), (959, 960, 67), (960, 961, 66), (961, 962, 64), (962, 963, 63), (963, 964, 61), (964, 965, 60), (965, 966, 58), (966, 967, 57), (967, 968, 55), (968, 969, 54), (969, 970, 52), (970, 971, 51), (971, 972, 49), (972, 973, 48), (973, 974, 46), (974, 975, 44), (975, 976, 43), (976, 977, 41), (977, 979, 40), (979, 981, 41), (981, 983, 42), (983, 986, 43), (986, 988, 44), (988, 991, 45), (991, 994, 46), (994, 998, 47), (998, 1000, 48)]

/-- The two-level alternatives for the level masses `w` of a down-closed family of density one
sixteenth: all biases at most `3/8`, or largest bias `b ≥ 37/100`. -/
inductive FarAlt (n : ℕ) (w : ℕ → ℝ) : Prop
  | small (h1 : w 1 ≤ 398/100) (h2 : 64 * w 1 ≤ 3 * ∑ j ∈ range (n+1), (j : ℝ) * w j)
      (h3 : w 1 + w 2 ≤ 10 - 9/250 + (∑ j ∈ range (n+1), (-1)^j * w j)/4)
  | split (b : ℝ) (X Y Z : ℕ → ℝ) (hs : Sect n b w X Y Z) (b0 : 37/100 ≤ b) (b1 : b ≤ 1)
      (h1 : w 1 ≤ 398/100) (h1' : n ≤ 12 → 3/4 ≤ b → w 1 ≤ 397/100)
      (h2 : 8 * w 1 ≤ b * ∑ j ∈ range (n+1), (j : ℝ) * w j)
      (h3 : b ≤ 3/4 → w 1 + w 2 ≤ 10 - min (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2) +
        (∑ j ∈ range (n+1), (-1)^j * w j)/4)
      (h4 : ∀ e ∈ g4tab, (e.1 : ℝ)/1000 ≤ b → b ≤ (e.2.1 : ℝ)/1000 →
        w 1 + w 2 ≤ 10 - (e.2.2 : ℝ)/1000 + (∑ j ∈ range (n+1), (-1)^j * w j)/4)

/-- All alternatives. -/
inductive LevelAlt (n : ℕ) (w : ℕ → ℝ) : Prop
  | low (h1 : w 1 ≤ 3) (h2 : 8 * w 1 ≤ ∑ j ∈ range (n+1), (j : ℝ) * w j)
      (h3 : w 1 + w 2 ≤ 41/4 + (∑ j ∈ range (n+1), (-1)^j * w j)/4)
  | far (h : FarAlt n w)
  | near (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ) (h : Near n w η1 η2 η3 η4 V)

inductive Piece where
  | far (A B G : ℕ) (c : FarCert)
  | sec (A G : ℕ) (c : SecCert)

/-- `G/1000` is at most both gaps of `split.h3` at the bias `x/1000`. -/
def g3OK (x G : ℕ) : Bool :=
  decide (4000*G + 4000000 + 13*(x*x) ≤ 16000*x) && decide (8000*G + 83*(x*x) ≤ 6000000 + 56000*x)

/-- Every point of `[lo, r]` lies in an entry of the table with gap at least `G`. -/
def tabOK (lo r G : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | e :: es => if e.1 ≤ lo ∧ lo ≤ e.2.1 ∧ G ≤ e.2.2 then decide (r ≤ e.2.1) || tabOK e.2.1 r G es
      else tabOK lo r G es

/-- `G/1000` is at most the two-level gap for all biases between `l/1000` and `r/1000`. -/
def gapOK (l r G : ℕ) : Bool :=
  g3OK (min l 750) G && g3OK (min r 750) G && (decide (r ≤ 750) || tabOK (max l 750) r G g4tab)

def cover (n t : ℕ) : ℕ → List Piece → Bool
  | cur, [] => decide (1000 ≤ cur)
  | cur, .far A B G c :: ps =>
    (gapOK cur B G && decide (0 < c.d) &&
      decide (3980 ≤ A ∨ (3970 ≤ A ∧ n ≤ 12 ∧ 750 ≤ cur)) && farCheck n t A B G c) && cover n t B ps
  | cur, .sec A G c :: ps =>
    (gapOK cur c.b1 G && decide (c.b0 ≤ cur) &&
      decide (3980 ≤ A ∨ (3970 ≤ A ∧ n ≤ 12 ∧ 750 ≤ cur)) && secCheck n t A G c) && cover n t c.b1 ps

structure Cell where
  near : NearCert
  low : FarCert
  small : FarCert
  hi : List Piece

def cellCheck (n t : ℕ) (c : Cell) : Bool :=
  nearCheck n t c.near &&
  (decide (0 < c.low.d) && farCheck n t 3000 1000 (-250) c.low) &&
  (decide (0 < c.small.d) && farCheck n t 3980 425 33 c.small) &&
  cover n t 425 c.hi

/-- Cells for consecutive `t`, up to `n-4`. -/
def rowCheck (n : ℕ) : ℕ → List Cell → Bool
  | t, [] => decide (n ≤ t+3)
  | t, c :: cs => cellCheck n t c && rowCheck n (t+1) cs

/-- Rows are assembled from cells checked one by one, which keeps each kernel check small. -/
theorem rowCheck_cons {n t : ℕ} {c : Cell} {cs : List Cell} (h1 : cellCheck n t c = true)
    (h2 : rowCheck n (t+1) cs = true) : rowCheck n t (c :: cs) = true := by
  rw [rowCheck, h1, h2]; rfl

theorem rowCheck_nil {n t : ℕ} (h : n ≤ t+3) : rowCheck n t [] = true := by
  rw [rowCheck]; exact decide_eq_true h

theorem rowCheck_get (n t : ℕ) (cs : List Cell) (h : rowCheck n t cs = true) (s : ℕ) (h1 : t ≤ s)
    (h2 : s + 4 ≤ n) : ∃ c, cellCheck n s c = true := by
  induction cs generalizing t with
  | nil => rw [rowCheck, decide_eq_true_eq] at h; omega
  | cons c cs ih =>
    rw [rowCheck, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨c, h.1⟩
    · exact ih (t+1) h.2 h1

/-- A concave quadratic that is nonnegative at both ends of an interval is nonnegative on it. -/
theorem concave_quad {c0 c1 c2 x y B : ℝ} (hc : 0 ≤ c2) (hx : 0 ≤ c0 + c1*x - c2*x^2)
    (hy : 0 ≤ c0 + c1*y - c2*y^2) (h1 : x ≤ B) (h2 : B ≤ y) : 0 ≤ c0 + c1*B - c2*B^2 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact hx
  have hyx : 0 < y - x := by linarith
  refine nonneg_of_mul_nonneg_right ?_ hyx
  have e : (c0 + c1*B - c2*B^2) * (y - x) = (y - B) * (c0 + c1*x - c2*x^2) +
      (B - x) * (c0 + c1*y - c2*y^2) + c2 * ((y - x) * (B - x) * (y - B)) := by ring
  rw [mul_comm, e]
  have a1 := mul_nonneg (sub_nonneg.mpr h2) hx
  have a2 := mul_nonneg (sub_nonneg.mpr h1.le) hy
  have a3 := mul_nonneg hc (mul_nonneg (mul_nonneg hyx.le (sub_nonneg.mpr h1.le)) (sub_nonneg.mpr h2))
  linarith

theorem tabOK_sound (G : ℕ) (tab : List (ℕ × ℕ × ℕ)) (lo r : ℕ) (h : tabOK lo r G tab = true)
    (x : ℝ) (h0 : (lo:ℝ) ≤ x) (h1 : x ≤ r) : ∃ e ∈ tab, (e.1:ℝ) ≤ x ∧ x ≤ e.2.1 ∧ G ≤ e.2.2 := by
  induction tab generalizing lo with
  | nil => simp [tabOK] at h
  | cons e es ih =>
    rw [tabOK] at h
    split at h
    · next hc =>
      obtain ⟨c1, -, c3⟩ := hc
      rcases le_or_gt x e.2.1 with hx | hx
      · refine ⟨e, List.mem_cons_self .., le_trans ?_ h0, hx, c3⟩
        exact_mod_cast c1
      · rw [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · have : (r:ℝ) ≤ e.2.1 := by exact_mod_cast h
          linarith
        obtain ⟨e', he', h'⟩ := ih e.2.1 h hx.le
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · obtain ⟨e', he', h'⟩ := ih lo h h0
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem gapOK_sound {l r G : ℕ} (h : gapOK l r G = true) {b u τ : ℝ} (h0 : (l:ℝ) ≤ 1000*b)
    (h1 : 1000*b ≤ r)
    (h3 : b ≤ 3/4 → u ≤ 10 - min (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2) + τ)
    (h4 : ∀ e ∈ g4tab, (e.1 : ℝ)/1000 ≤ b → b ≤ (e.2.1 : ℝ)/1000 → u ≤ 10 - (e.2.2 : ℝ)/1000 + τ) :
    u ≤ 10 - ((G:ℤ):ℝ)/1000 + τ := by
  unfold gapOK g3OK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5⟩ := h
  rw [Int.cast_natCast]
  rcases le_or_gt b (3/4) with hb | hb
  · refine (h3 hb).trans ?_
    have k0 : ((min l 750 : ℕ):ℝ) ≤ 1000*b := (Nat.cast_le.mpr (min_le_left _ _)).trans h0
    have k1 : 1000*b ≤ ((min r 750 : ℕ):ℝ) := by
      rw [Nat.cast_min]; refine le_min h1 ?_; norm_num; linarith
    generalize min l 750 = x at *
    generalize min r 750 = y at *
    have q1 := concave_quad (c0 := -(4000*G + 4000000 : ℝ)) (c1 := 16000) (c2 := 13)
      (by norm_num) (by
        have : (4000*G + 4000000 + 13*(x*x) : ℝ) ≤ 16000*x := by exact_mod_cast g1
        rw [sq]; linarith) (by
        have : (4000*G + 4000000 + 13*(y*y) : ℝ) ≤ 16000*y := by exact_mod_cast g3
        rw [sq]; linarith) k0 k1
    have q2 := concave_quad (c0 := (6000000 - 8000*G : ℝ)) (c1 := 56000) (c2 := 83)
      (by norm_num) (by
        have : (8000*G + 83*(x*x) : ℝ) ≤ 6000000 + 56000*x := by exact_mod_cast g2
        rw [sq]; linarith) (by
        have : (8000*G + 83*(y*y) : ℝ) ≤ 6000000 + 56000*y := by exact_mod_cast g4
        rw [sq]; linarith) k0 k1
    have m1 : (G:ℝ)/1000 ≤ 4*b - 1 - 13/4*b^2 := by nlinarith
    have m2 : (G:ℝ)/1000 ≤ 3/4 + 7*b - 83/8*b^2 := by nlinarith
    have := le_min m1 m2
    linarith
  · rcases g5 with g5 | g5
    · have : (r:ℝ) ≤ 750 := by exact_mod_cast g5
      linarith
    have k0 : ((max l 750 : ℕ):ℝ) ≤ 1000*b := by
      rw [Nat.cast_max]; refine max_le h0 ?_; norm_num; linarith
    obtain ⟨e, he, e1, e2, e3⟩ := tabOK_sound G g4tab _ r g5 (1000*b) k0 h1
    have := h4 e he (by linarith) (by linarith)
    have : (G:ℝ) ≤ e.2.2 := by exact_mod_cast e3
    linarith

theorem cover_sound (n t : ℕ) (hn : 6 ≤ n) (ht : 1 ≤ t) (w X Y Z : ℕ → ℝ) (b : ℝ)
    (hw : Base n w) (hs : Sect n b w X Y Z) (b1 : b ≤ 1)
    (h1 : w 1 ≤ 398/100) (h1' : n ≤ 12 → 3/4 ≤ b → w 1 ≤ 397/100)
    (h2 : 8 * w 1 ≤ b * ∑ j ∈ range (n+1), (j : ℝ) * w j)
    (h3 : b ≤ 3/4 → w 1 + w 2 ≤ 10 - min (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2) +
      (∑ j ∈ range (n+1), (-1)^j * w j)/4)
    (h4 : ∀ e ∈ g4tab, (e.1 : ℝ)/1000 ≤ b → b ≤ (e.2.1 : ℝ)/1000 →
      w 1 + w 2 ≤ 10 - (e.2.2 : ℝ)/1000 + (∑ j ∈ range (n+1), (-1)^j * w j)/4)
    (ps : List Piece) (cur : ℕ) (hc : (cur:ℝ) < 1000*b) (h : cover n t cur ps = true) :
    Good n t w := by
  have hJ : 0 ≤ ∑ j ∈ range (n+1), (j : ℝ) * w j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw.nonneg j)
  induction ps generalizing cur with
  | nil =>
    rw [cover, decide_eq_true_eq] at h
    have : (1000:ℝ) ≤ cur := by exact_mod_cast h
    linarith
  | cons p ps ih =>
    rcases p with ⟨A, B, G, c⟩ | ⟨A, G, c⟩
    · simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨g, hd⟩, hA⟩, hf⟩, hr⟩ := h
      rcases lt_or_ge (B:ℝ) (1000*b) with hB | hB
      · exact ih B hB hr
      · refine farCheck_sound n t A B G c hn ht hd hf w hw ⟨?_, ?_, gapOK_sound g hc.le hB h3 h4⟩
        · rcases hA with hA | ⟨hA, hn12, h750⟩
          · have : (3980:ℝ) ≤ A := by exact_mod_cast hA
            linarith
          · have : (3970:ℝ) ≤ A := by exact_mod_cast hA
            have h7 : (750:ℝ) ≤ cur := by exact_mod_cast h750
            linarith [h1' hn12 (by linarith)]
        · have := mul_le_mul_of_nonneg_right hB hJ
          linarith
    · simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨g, h0⟩, hA⟩, hf⟩, hr⟩ := h
      rcases lt_or_ge (c.b1:ℝ) (1000*b) with hB | hB
      · exact ih c.b1 hB hr
      · have h0' : (c.b0:ℝ) ≤ cur := by exact_mod_cast h0
        refine secCheck_sound n t A G c hn ht hf w X Y Z b hw hs (h0'.trans hc.le) hB ?_
          (gapOK_sound g hc.le hB h3 h4)
        rcases hA with hA | ⟨hA, hn12, h750⟩
        · have : (3980:ℝ) ≤ A := by exact_mod_cast hA
          linarith
        · have : (3970:ℝ) ≤ A := by exact_mod_cast hA
          have h7 : (750:ℝ) ≤ cur := by exact_mod_cast h750
          linarith [h1' hn12 (by linarith)]

theorem cellCheck_sound (n t : ℕ) (hn : 6 ≤ n) (ht : 1 ≤ t) (c : Cell) (h : cellCheck n t c = true)
    (w : ℕ → ℝ) (hw : Base n w) (ha : LevelAlt n w) : Good n t w := by
  simp only [cellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨c1, c2, c2'⟩, c3, c3'⟩, c4⟩ := h
  have hJ : 0 ≤ ∑ j ∈ range (n+1), (j : ℝ) * w j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw.nonneg j)
  rcases ha with ⟨h1, h2, h3⟩ | (⟨h1, h2, h3⟩ | ⟨b, X, Y, Z, hs, b0, b1, h1, h1', h2, h3, h4⟩) | ⟨η1, η2, η3, η4, V, h⟩
  · refine farCheck_sound n t 3000 1000 (-250) c.low hn ht c2 c2' w hw ⟨by norm_num; linarith, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · refine farCheck_sound n t 3980 425 33 c.small hn ht c3 c3' w hw ⟨by norm_num; linarith, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · rcases lt_or_ge ((425:ℕ):ℝ) (1000*b) with hB | hB
    · exact cover_sound n t hn ht w X Y Z b hw hs b1 h1 h1' h2 h3 h4 c.hi 425 hB c4
    · refine farCheck_sound n t 3980 425 33 c.small hn ht c3 c3' w hw ⟨by norm_num; linarith, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hB hJ
        push_cast at this ⊢; linarith
      · exact gapOK_sound (l := 370) (r := 425) (G := 33) (by decide) (by norm_num; linarith) hB h3 h4
  · exact nearCheck_sound n t c.near hn ht c1 w hw η1 η2 η3 η4 V h

/-- A checked row settles its dimension for `3 ≤ t ≤ n-4`. -/
theorem row_sound (n : ℕ) (hn : 6 ≤ n) (cs : List Cell) (h : rowCheck n 3 cs = true) (t : ℕ)
    (h1 : 3 ≤ t) (h2 : t + 4 ≤ n) (w : ℕ → ℝ) (hw : Base n w) (ha : LevelAlt n w) : Good n t w := by
  obtain ⟨c, hc⟩ := rowCheck_get n 3 cs h t h1 h2
  exact cellCheck_sound n t hn (by omega) c hc w hw ha

/-! ### Isolated pairs in larger dimensions, two-level alternatives only -/

/-- The first piece also covers biases at most `3/8`. -/
def firstOK : List Piece → Bool
  | .far A B G _ :: _ => decide (3980 ≤ A) && decide (375 ≤ B) && decide (G ≤ 36)
  | _ => false

def lateCheck (n t : ℕ) (ps : List Piece) : Bool :=
  firstOK ps && cover n t 369 ps

theorem lateCheck_sound (n t : ℕ) (hn : 6 ≤ n) (ht : 1 ≤ t) (ps : List Piece)
    (h : lateCheck n t ps = true) (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w) : Good n t w := by
  rw [lateCheck, Bool.and_eq_true] at h
  obtain ⟨h0, hc⟩ := h
  have hJ : 0 ≤ ∑ j ∈ range (n+1), (j : ℝ) * w j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw.nonneg j)
  rcases ha with ⟨h1, h2, h3⟩ | ⟨b, X, Y, Z, hs, b0, b1, h1, h1', h2, h3, h4⟩
  · rcases ps with _ | ⟨p, ps⟩
    · exact absurd h0 (by simp [firstOK])
    rcases p with ⟨A, B, G, c⟩ | ⟨A, G, c⟩
    swap
    · exact absurd h0 (by simp [firstOK])
    simp only [firstOK, Bool.and_eq_true, decide_eq_true_eq] at h0
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨_, hd⟩, _⟩, hf⟩, _⟩ := hc
    have hA : (3980:ℝ) ≤ A := by exact_mod_cast h0.1.1
    have hB : (375:ℝ) ≤ B := by exact_mod_cast h0.1.2
    have hG : (G:ℝ) ≤ 36 := by exact_mod_cast h0.2
    refine farCheck_sound n t A B G c hn ht hd hf w hw ⟨by linarith, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hB hJ
      linarith
    · rw [Int.cast_natCast]; linarith
  · exact cover_sound n t hn ht w X Y Z b hw hs b1 h1 h1' h2 h3 h4 ps 369 (by norm_num; linarith) hc

/-- One dimension with its pairs `(t, pieces)`. -/
def lateRow (r : ℕ × List (ℕ × List Piece)) : Bool :=
  decide (6 ≤ r.1) && r.2.all fun c => decide (1 ≤ c.1) && lateCheck r.1 c.1 c.2

theorem lateRow_cons {n t : ℕ} {ps : List Piece} {cs : List (ℕ × List Piece)} (h1 : 1 ≤ t)
    (h2 : lateCheck n t ps = true) (h3 : lateRow (n, cs) = true) : lateRow (n, (t, ps) :: cs) = true := by
  simp only [lateRow, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h3 ⊢
  exact ⟨h3.1, ⟨h1, h2⟩, h3.2⟩

theorem lateRow_nil {n : ℕ} (h : 6 ≤ n) : lateRow (n, []) = true := by
  simp [lateRow, h]

/-- The pairs listed by a row. -/
def rowPairs (r : ℕ × List (ℕ × List Piece)) : ℕ × List ℕ := (r.1, r.2.map Prod.fst)

theorem late_sound (r) (h : lateRow r = true) (n : ℕ) (ts : List ℕ) (hr : (n, ts) = rowPairs r)
    (t : ℕ) (ht : t ∈ ts) (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w) : Good n t w := by
  simp only [rowPairs, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨⟨t', ps⟩, h2, rfl⟩ := List.mem_map.mp ht
  simp only [lateRow, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h5, h6⟩ := h.2 _ h2
  exact lateCheck_sound _ _ h.1 h5 ps h6 w hw ha

end FangHuang
