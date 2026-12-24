module

public import OddHulls.D.Grow
public import OddHulls.D.Lattice

/-! Soundness of the bound `ok` of `Search.lean`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Real
open EvenHulls (det)
open EvenHulls.Fan (turn)
open Search

/-! ### Lists -/

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

theorem all_iff {α : Type} (f : α → Bool) (l : List α) : all f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [all]
  | cons a l ih =>
    change cond (f a) (all f l) false = true ↔ _
    cases h : f a <;> simp [h, ih]

theorem mem_iff (x : ℕ) (l : List ℕ) : Search.mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [Search.mem]
  | cons a l ih =>
    change cond (Nat.beq x a) true (Search.mem x l) = true ↔ _
    cases h : Nat.beq x a
    · have : x ≠ a := Nat.ne_of_beq_eq_false h
      simp [ih, this]
    · simp [Nat.eq_of_beq_eq_true h]

theorem allLe_iff (f : ℕ → Bool) (n : ℕ) : allLe f n = true ↔ ∀ i ≤ n, f i = true := by
  induction n with
  | zero => simp [allLe]
  | succ n ih =>
    change cond (f (n + 1)) (allLe f n) false = true ↔ _
    cases h : f (n + 1)
    · simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_forall]; exact ⟨n + 1, le_rfl, by simp [h]⟩
    · rw [Bool.cond_true, ih]
      exact ⟨fun H i hi => (Nat.le_succ_iff.1 hi).elim (H i) (fun e => e ▸ h), fun H i hi => H i (by omega)⟩

theorem app_eq {α : Type} (l r : List ℕ) (k : List ℕ → α) : app l r k = k (l ++ r) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact ih _

theorem len_eq (H : List ℕ) : Search.len H = H.length := by
  induction H with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

/-! ### The hull -/

/-- The points of a list of cells. -/
def pts (h : ℤ) (K : List Cell) : Set Point := pt h '' {c | c ∈ K}

variable {h : ℤ} {K H : List Cell}

theorem sides_sound (hK : ∀ c ∈ K, Small 31 c) (hH : ∀ c ∈ H, Small 31 c) {q a : Cell} (hq : Small 31 q) (ha : Small 31 a)
    (S : sides (K.map code) (code q) (H.map code) (code a) = true) :
    Sides (pts h K) (pt h q) (H.map (pt h)) (pt h a) ∧ ∃ u v : ℤ,
      (fan (code q) (H.map code) (code a) : ℤ) = 102334155 * u + 165580141 * v ∧ |v| ≤ 23064 * H.length ∧
      fanSum (pt h q) (H.map (pt h)) (pt h a) = (u + v * φ) * s1 := by
  have key : ∀ {a b : Cell}, Small 31 a → Small 31 b → all (left (code a) (code b)) (K.map code) = true →
      ∀ x ∈ pts h K, 0 ≤ turn (pt h a) (pt h b) x := by
    rintro a b ha hb S _ ⟨c, hc, rfl⟩
    exact left_turn ha hb (hK c hc) h ((all_iff _ _).1 S _ (List.mem_map_of_mem hc))
  induction H generalizing a with
  | nil => exact ⟨key ha hq S, 0, 0, rfl, by simp, by simp [fanSum]⟩
  | cons b H ih =>
    change cond (Nat.ble 1 (tri (code q) (code a) (code b))) (cond (all (left (code a) (code b)) (K.map code))
      (sides (K.map code) (code q) (H.map code) (code b)) false) false = true at S
    simp only [Bool.cond_false_right, Bool.and_eq_true] at S
    have hb := hH b (by simp)
    obtain ⟨S1, S2, S3⟩ := S
    obtain ⟨t1, t2⟩ := tri_turn hq ha hb h S1
    obtain ⟨i1, u, v, i2, i3, i4⟩ := ih (fun c hc => hH c (by simp [hc])) hb S3
    refine ⟨⟨t1, key ha hb S2, i1⟩, tA q a b + u, tB q a b + v, ?_, ?_, ?_⟩
    · change ((tri (code q) (code a) (code b) + fan (code q) (H.map code) (code b) : ℕ) : ℤ) = _
      rw [Nat.cast_add, t2, i2]; ring
    · have := tB_bound hq ha hb
      have := abs_add_le (tB q a b) v
      rw [List.length_cons]; push_cast; linarith
    · change turn _ _ _ + fanSum _ _ _ = _
      rw [i4, turn_pt]; simp only [tA, tB]; push_cast; ring

theorem hull_sound (hK : ∀ c ∈ K, Small 31 c) (hH : ∀ c ∈ H, Small 31 c) {q a : Cell} (hq : Small 31 q) (ha : Small 31 a)
    (S : Search.hull (K.map code) (code q) (H.map code) (code a) = true) : ∃ u v : ℤ,
      (fan (code q) (H.map code) (code a) : ℤ) = 102334155 * u + 165580141 * v ∧ |v| ≤ 922560 ∧
      2 * volume.real (convexHull ℝ (pts h K)) ≤ (u + v * φ) * s1 := by
  simp only [Search.hull, force_eq, len_eq, List.length_map, Bool.cond_false_right, Bool.and_eq_true] at S
  obtain ⟨S1, S2, S3, S4⟩ := S
  have l1 := Nat.le_of_ble_eq_true S1
  have l2 := Nat.le_of_ble_eq_true S2
  obtain ⟨i1, u, v, i2, i3, i4⟩ := sides_sound (h := h) hK hH hq ha S4
  refine ⟨u, v, i2, i3.trans (by norm_cast; omega), i4 ▸ hull_area ?_ ?_ i1⟩
  · intro e; rw [List.map_eq_nil_iff] at e; simp [e] at l1
  · rintro _ ⟨c, hc, rfl⟩
    exact left_turn hq ha (hK c hc) h ((all_iff _ _).1 S3 _ (List.mem_map_of_mem hc))

/-! ### Widths and steps -/

theorem le_top (g : ℕ → ℕ) (K : List ℕ) : ∀ k ∈ K, g k ≤ top g K := by
  induction K with
  | nil => simp
  | cons a K ih =>
    have e : top g (a :: K) = cond (Nat.ble (top g K) (g a)) (g a) (top g K) := rfl
    intro k hk
    rw [e]
    cases hb : Nat.ble (top g K) (g a)
    · have : ¬ top g K ≤ g a := fun h => by simp [Nat.ble_eq_true_of_le h] at hb
      rcases List.mem_cons.1 hk with rfl | hk
      · simp only [Bool.cond_false]; omega
      · exact ih k hk
    · have := Nat.le_of_ble_eq_true hb
      rcases List.mem_cons.1 hk with rfl | hk
      · exact le_rfl
      · exact (ih k hk).trans this

theorem bot_le' (g : ℕ → ℕ) (K : List ℕ) : ∀ k ∈ K, bot g K ≤ g k := by
  induction K with
  | nil => simp
  | cons a K ih =>
    have e : bot g (a :: K) = cond (Nat.ble (g a) (bot g K)) (g a) (bot g K) := rfl
    intro k hk
    rw [e]
    cases hb : Nat.ble (g a) (bot g K)
    · have : ¬ g a ≤ bot g K := fun h => by simp [Nat.ble_eq_true_of_le h] at hb
      rcases List.mem_cons.1 hk with rfl | hk
      · simp only [Bool.cond_false]; omega
      · exact ih k hk
    · have := Nat.le_of_ble_eq_true hb
      rcases List.mem_cons.1 hk with rfl | hk
      · exact le_rfl
      · exact this.trans (ih k hk)

theorem pt_dir (h : ℤ) (a : Fin 5) : pt h (dir a) = E h a.val := by
  fin_cases a <;> simp [pt, dir]
  have h2 := E_rec h 0
  have h3 := E_rec h 1
  have h4 := E_rec h 2
  have hφ := φ_sq
  norm_num at h2 h3 h4
  rw [h4, h3, h2]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination ((E h 0).1 - φ * (E h 1).1) * hφ
  · linear_combination ((E h 0).2 - φ * (E h 1).2) * hφ

theorem dir_small (a : Fin 5) : Small 62 (dir a) := by fin_cases a <;> simp [Small, dir]

theorem Small.mono {m m' : ℤ} {z : Cell} (h : Small m z) (hm : m ≤ m') : Small m' z := by
  simp only [Small] at *; omega

/-- Width of the strip, with a small loss. -/
def wv (g : ℕ → ℕ) (K : List Cell) : ℝ := (width g (K.map code) + 1 / 100) / 102334155 * s1

theorem strip (hK : ∀ c ∈ K, Small 31 c) (hn : K ≠ []) (a : Fin 5) : Strip h a.val (pts h K) (wv (gg a) K) := by
  set T := top (gg a) (K.map code)
  set B := bot (gg a) (K.map code)
  have hp := s1_pos
  have bd : ∀ c ∈ K, B ≤ gg a (code c) ∧ gg a (code c) ≤ T := fun c hc =>
    ⟨bot_le' _ _ _ (List.mem_map_of_mem hc), le_top _ _ _ (List.mem_map_of_mem hc)⟩
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil K hn
  have hBT : B ≤ T := (bd c0 hc0).1.trans (bd c0 hc0).2
  have hBT' : (B : ℝ) ≤ T := by exact_mod_cast hBT
  have hw : ((width (gg a) (K.map code) : ℕ) : ℝ) = T - B := by
    change ((T - B : ℕ) : ℝ) = _; rw [Nat.cast_sub hBT]
  refine ⟨(B - gc a - 1 / 200) / 102334155 * s1, (T - gc a + 1 / 200) / 102334155 * s1, ?_, ?_, ?_⟩
  · gcongr; linarith
  · rintro _ ⟨c, hc, rfl⟩
    have e := gg_code (hK c hc) a
    have ap := abs_le.1 (approx (u := dA (dir a) c) ((dB_bound (dir_small a) ((hK c hc).mono (by norm_num))).trans (by norm_num)))
    have e' : ((102334155 * dA (dir a) c + 165580141 * dB (dir a) c : ℤ) : ℝ) = gg a (code c) - gc a := by
      have : (102334155 * dA (dir a) c + 165580141 * dB (dir a) c : ℤ) = gg a (code c) - gc a := by rw [e]; ring
      rw [this]; push_cast; ring
    rw [e'] at ap
    have b1 : (B : ℝ) ≤ gg a (code c) := by exact_mod_cast (bd c hc).1
    have b2 : (gg a (code c) : ℝ) ≤ T := by exact_mod_cast (bd c hc).2
    rw [← pt_dir, det_pt]
    constructor <;> refine mul_le_mul_of_nonneg_right ?_ hp.le
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [wv, hw]; apply le_of_eq; ring

theorem steps_sound {j R w0 w1 w2 w3 w4 : ℕ} (S : steps j R w0 w1 w2 w3 w4 = true) (a b c d e : ℕ)
    (hj : a + b + c + d + e = j) : a * w0 + b * w1 + c * w2 + d * w3 + e * w4 +
      102334155 * (a * b + b * c + c * d + d * e + e * a) + 165580141 * (a * c + b * d + c * e + d * a + e * b) ≤ R := by
  simp only [steps, allLe_iff, force_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at S
  have := Nat.le_of_ble_eq_true (S a (by omega) b (by omega) c (by omega) d (by omega))
  rw [show j - a - b - c - d = e by omega] at this
  refine le_trans (le_of_eq ?_) this
  ring

/-! ### The bound -/

/-- The numbers in `ok_sound`: `F = 102334155`, `Y a` the integer widths, `x a` the numbers of steps. -/
theorem numbers {u v T1 T2 j f p B B0 V w : ℝ} {Y x : Fin 5 → ℝ} (hY : ∀ a, 0 ≤ Y a) (hx : ∀ a, 0 ≤ x a)
    (n1 : 1000000000 * (f + 390881700 + 409336620 * j) + 763932023 * (Y 0 + Y 1 + (Y 2 + Y 3 + Y 4)) +
        1000000000 * (x 0 * Y 0 + x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3 + x 4 * Y 4 +
          102334155 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) +
          165580141 * (x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1)) ≤
        1000000000 * (102334155 * T1 + 165580141 * T2))
    (n4 : 102334155 * (u + v * φ) - f ≤ 1 / 200)
    (n5 : x 0 + x 1 + x 2 + x 3 + x 4 = j) (n6 : j ≤ 14) (n7 : T2 ≤ 1000)
    (hp : p = ∑ a, (x a * x (a + 1) + φ * (x a * x (a + 2)))) (hV : V ≤ (u + v * φ) * s1)
    (hw : w ≤ ∑ a, (Y a + 1 / 100) / 102334155 * s1) (h0 : B0 = V + 2 * (2 - φ) * w + (20 - 10 * φ) * s1)
    (hB : B ≤ B0 + (4 * j + p) * s1 + ∑ a, x a * ((Y a + 1 / 100) / 102334155 * s1)) : B ≤ (T1 + T2 * φ) * s1 := by
  have fb := fib_pos
  have hφ := φ_bd
  have hs := s1_pos
  simp only [Fin.sum_univ_five] at hp hw hB
  norm_num at hp
  set q := x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1
  have hq : 0 ≤ q := by have := mul_nonneg (hx 0) (hx 2); have := mul_nonneg (hx 1) (hx 3); have := mul_nonneg (hx 2) (hx 4)
                        have := mul_nonneg (hx 3) (hx 0); have := mul_nonneg (hx 4) (hx 1); positivity
  set r := x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0
  have hp' : p = r + φ * q := by rw [hp]; simp only [q, r]; ring
  set y := Y 0 + Y 1 + (Y 2 + Y 3 + Y 4)
  have hy : 0 ≤ y := by have := hY 0; have := hY 1; have := hY 2; have := hY 3; have := hY 4; positivity
  set o := x 0 * Y 0 + x 1 * Y 1 + x 2 * Y 2 + x 3 * Y 3 + x 4 * Y 4
  have m1 : w ≤ (y + 1 / 20) / 102334155 * s1 := hw.trans_eq (by simp only [y]; ring)
  have m2 := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ 2 * (2 - φ))
  have m3 : B ≤ ((u + v * φ) + 2 * (2 - φ) * ((y + 1 / 20) / 102334155) + (20 - 10 * φ) + (4 * j + p) +
      (o + j / 100) / 102334155) * s1 := by
    have : x 0 * ((Y 0 + 1 / 100) / 102334155 * s1) + x 1 * ((Y 1 + 1 / 100) / 102334155 * s1) +
        x 2 * ((Y 2 + 1 / 100) / 102334155 * s1) + x 3 * ((Y 3 + 1 / 100) / 102334155 * s1) +
        x 4 * ((Y 4 + 1 / 100) / 102334155 * s1) = (o + j / 100) / 102334155 * s1 := by
      rw [← n5]; simp only [o]; ring
    rw [this, h0] at hB
    calc B ≤ _ := hB
      _ ≤ (u + v * φ) * s1 + 2 * (2 - φ) * ((y + 1 / 20) / 102334155 * s1) + (20 - 10 * φ) * s1 + (4 * j + p) * s1 +
          (o + j / 100) / 102334155 * s1 := by linarith
      _ = _ := by ring
  refine m3.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
  have m4 := mul_nonneg (by linarith : 0 ≤ 763932023 / 1000000000 - 2 * (2 - φ)) hy
  have m5 := mul_nonneg fb.1.le hq
  have m6 : T2 * (165580141 - 102334155 * φ) ≤ 1000 * (1 / 200000000) :=
    (mul_le_mul_of_nonneg_right n7 fb.1.le).trans (mul_le_mul_of_nonneg_left fb.2 (by norm_num))
  rw [hp']
  have e : 102334155 * ((u + v * φ) + 2 * (2 - φ) * ((y + 1 / 20) / 102334155) + (20 - 10 * φ) + (4 * j + (r + φ * q)) +
      (o + j / 100) / 102334155) ≤ 102334155 * (T1 + T2 * φ) := by
    have e1 : 102334155 * ((u + v * φ) + 2 * (2 - φ) * ((y + 1 / 20) / 102334155) + (20 - 10 * φ) + (4 * j + (r + φ * q)) +
      (o + j / 100) / 102334155) = 102334155 * (u + v * φ) + 2 * (2 - φ) * (y + 1 / 20) + 102334155 * (20 - 10 * φ) +
        102334155 * (4 * j + r + φ * q) + o + j / 100 := by ring
    rw [e1]
    linarith
  linarith

/-- `T` in units of `sin t`. -/
def val (T : ℕ × ℕ) : ℝ := (T.1 + T.2 * φ) * s1

theorem ok_sound {T : ℕ × ℕ} (hT : T.2 ≤ 1000) {j : ℕ} (hj : j ≤ 14) (hK : ∀ c ∈ K, Small 31 c)
    (hH : ∀ c ∈ H, Small 31 c) (hn : K ≠ []) (S : ok (L T.1 T.2) j (K.map code) (H.map code) = true) {N : Set Point}
    (G : Grow h (pts h K) j N) : big h N ≤ val T := by
  match H, S with
  | [], S => exact absurd S (by simp [ok])
  | [_], S => exact absurd S (by simp [ok])
  | q :: a :: H, S =>
    change cond (Search.hull (K.map code) (code q) (H.map code) (code a)) _ false = true at S
    simp only [Bool.cond_false_right, Bool.and_eq_true, force_eq] at S
    obtain ⟨S1, S2, S3⟩ := S
    obtain ⟨u, v, f1, f2, f3⟩ := hull_sound (h := h) hK (fun c hc => hH c (by simp [hc])) (hH q (by simp)) (hH a (by simp)) S1
    have fin : (pts h K).Finite := (List.finite_toSet K).image _
    have ne : (pts h K).Nonempty := by
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil K hn
      exact ⟨_, c, hc, rfl⟩
    have st := strip (h := h) hK hn
    obtain ⟨-, x, x1, x2, -⟩ := G.bound fin st
    have b0 := big_formula h fin ne
    have sm := steps_sound S3 (x 0) (x 1) (x 2) (x 3) (x 4) (by simpa [Fin.sum_univ_five, add_assoc] using x1)
    have S2 := Nat.le_of_ble_eq_true S2
    have hφ := φ_bd
    have hp := s1_pos
    have fb := fib_pos
    have w3 : ∑ i ∈ Finset.range 5, wid (E h (i + 3)) (convexHull ℝ (pts h K)) ≤ ∑ a : Fin 5, wv (gg a) K := by
      have e : ∀ a : Fin 5, wid (E h a.val) (convexHull ℝ (pts h K)) ≤ wv (gg a) K := fun a => (st a).wid
      have e5 : ∀ i : ℤ, wid (E h (i + 5)) (convexHull ℝ (pts h K)) = wid (E h i) (convexHull ℝ (pts h K)) := fun i => by
        rw [E_opp, wid_neg]
      have a0 := e 0; have a1 := e 1; have a2 := e 2; have a3 := e 3; have a4 := e 4
      have z0 := e5 0; have z1 := e5 1; have z2 := e5 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five]
      norm_num at *
      linarith
    -- from here on: numbers
    have n1 : 1000000000 * (fan (code q) (H.map code) (code a) + 390881700 + 409336620 * j) + 763932023 *
        (width g0 (K.map code) + width g1 (K.map code) + (width g2 (K.map code) + width g3 (K.map code) + width g4 (K.map code))) +
        1000000000 * (x 0 * width g0 (K.map code) + x 1 * width g1 (K.map code) + x 2 * width g2 (K.map code) +
          x 3 * width g3 (K.map code) + x 4 * width g4 (K.map code) +
          102334155 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) +
          165580141 * (x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1)) ≤ 1000000000 * L T.1 T.2 := by
      have := (Nat.mul_le_mul_left 1000000000 sm).trans (Nat.mul_div_le _ _)
      have := (Nat.add_le_add_left this _).trans_eq (Nat.add_sub_cancel' S2)
      simpa only [Nat.add_eq, Nat.mul_eq] using this
    have n2 : (L T.1 T.2 : ℝ) = 102334155 * T.1 + 165580141 * T.2 := by exact_mod_cast L_int T.1 T.2
    have n3 : (fan (code q) (H.map code) (code a) : ℝ) = 102334155 * u + 165580141 * v := by exact_mod_cast f1
    have n4 := (abs_le.1 (approx (u := u) (f2.trans (by norm_num)))).2
    push_cast at n4
    have n5 : (x 0 : ℝ) + x 1 + x 2 + x 3 + x 4 = j := by
      rw [← x1, Fin.sum_univ_five]; push_cast; ring
    have n6 : (j : ℝ) ≤ 14 := by exact_mod_cast hj
    have n7 : (T.2 : ℝ) ≤ 1000 := by exact_mod_cast hT
    have n1' : ((1000000000 * (fan (code q) (H.map code) (code a) + 390881700 + 409336620 * j) + 763932023 *
        (width g0 (K.map code) + width g1 (K.map code) + (width g2 (K.map code) + width g3 (K.map code) + width g4 (K.map code))) +
        1000000000 * (x 0 * width g0 (K.map code) + x 1 * width g1 (K.map code) + x 2 * width g2 (K.map code) +
          x 3 * width g3 (K.map code) + x 4 * width g4 (K.map code) +
          102334155 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) +
          165580141 * (x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1)) : ℕ) : ℝ) ≤ (1000000000 * L T.1 T.2 : ℕ) :=
      Nat.cast_le.2 n1
    push_cast at n1'
    rw [n2, n3] at n1'
    exact numbers (Y := fun a => (width (gg a) (K.map code) : ℝ)) (x := fun a => (x a : ℝ)) (fun a => Nat.cast_nonneg _)
      (fun a => Nat.cast_nonneg _) n1' n4 n5 n6 n7 rfl f3 w3 b0 x2

end OddHulls.D
