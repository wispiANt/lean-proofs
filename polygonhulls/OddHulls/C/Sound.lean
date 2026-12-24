module

public import OddHulls.C.Check
public import OddHulls.C.TriArea

/-! Meaning of the checker, first part: loops, rows and triangles. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang)
open EvenHulls (det dot)

/-! ### Loops -/

theorem force_eq {β : Type} (n : ℕ) (f : ℕ → β) : force n f = f n := by cases n <;> rfl
theorem forceList_eq {α β : Type} {fa : α → (α → β) → β} (h : ∀ x f, fa x f = f x) (l : List α) (f : List α → β) :
    forceList fa l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => exact (h x _).trans (ih _)
theorem nmax_eq (x y : ℕ) : nmax x y = max x y := by
  unfold nmax; cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by simp [Nat.ble_eq_true_of_le h'] at h
    exact (max_eq_left (show y ≤ x by omega)).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
theorem nmin_eq (x y : ℕ) : nmin x y = min x y := by
  unfold nmin; cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by simp [Nat.ble_eq_true_of_le h'] at h
    exact (min_eq_right (show y ≤ x by omega)).symm
  · exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm

theorem cond_and {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all

theorem upto_true {n : ℕ} {p : ℕ → Bool} (h : upto n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' := cond_and (show cond (p n) (upto n p) false = true from h)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact ih h'.2 i h1
    · exact h1 ▸ h'.1

theorem scan_acc (a b : ℕ) (us vs : List ℕ) (w w' acc : ℕ) : acc ≤ scan a b us vs w w' acc := by
  induction us generalizing vs w w' acc with
  | nil => exact le_rfl
  | cons u us ih =>
    cases vs with
    | nil => exact le_rfl
    | cons v vs =>
      change acc ≤ force _ (scan a b us vs w' w)
      rw [force_eq, nmax_eq]; exact (le_max_left _ _).trans (ih _ _ _ _)

theorem scan_le (a b : ℕ) (us vs : List ℕ) (w w' acc : ℕ) (y : ℕ) (h1 : y < us.length) (h2 : y < vs.length) :
    (if y % 2 = 1 then w' else w) * (a * us.getD y 0 + b * vs.getD y 0) ≤ scan a b us vs w w' acc := by
  induction us generalizing vs w w' acc y with
  | nil => simp at h1
  | cons u us ih =>
    cases vs with
    | nil => simp at h2
    | cons v vs =>
      change _ ≤ force _ (scan a b us vs w' w)
      rw [force_eq, nmax_eq]
      cases y with
      | zero => exact (le_max_right _ _).trans (scan_acc _ _ _ _ _ _ _)
      | succ y =>
        have := ih vs w' w (max acc (w * (a * u + b * v))) y (by simpa using h1) (by simpa using h2)
        simp only [List.getD_cons_succ]
        convert this using 2
        rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h, Nat.add_mod]

theorem rowsGo_length (c : Cst) (a b : ℕ) (ss L : List ℕ) : (rowsGo c a b ss L).length = ss.length := by
  induction ss generalizing L with
  | nil => rfl
  | cons s ss ih => exact congrArg (· + 1) (ih _)

theorem rowsGo_get (c : Cst) (a b : ℕ) (ss L : List ℕ) (d : ℕ) (hd : d < ss.length) :
    (rowsGo c a b ss L).getD d 0 = a * b * ss.getD d 0 * D + scan a b c.C (L.drop (2 * d)) c.B c.A 0 := by
  induction ss generalizing L d with
  | nil => simp at hd
  | cons s ss ih =>
    cases d with
    | zero => rfl
    | succ d =>
      have := ih L.tail.tail d (by simpa using hd)
      change ((_ :: rowsGo c a b ss L.tail.tail) : List ℕ).getD (d + 1) 0 = _
      rw [List.getD_cons_succ, this, List.getD_cons_succ]
      congr 2
      rw [← List.drop_one, ← List.drop_one, List.drop_drop, List.drop_drop]; congr 1; ring

theorem inner_true {X r : ℕ} {Q L : List ℕ} (h : inner X r Q L = true) (j : ℕ) (h1 : j < Q.length) (h2 : j < L.length) :
    r + (Q.getD j 0 + L.getD j 0) ≤ X := by
  induction Q generalizing L j with
  | nil => simp at h1
  | cons q Q ih =>
    cases L with
    | nil => simp at h2
    | cons l L =>
      have h' := cond_and (show cond (Nat.ble (r + (q + l)) X) (inner X r Q L) false = true from h)
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h'.1
      | succ j => exact ih h'.2 j (by simpa using h1) (by simpa using h2)

theorem outer_true {X : ℕ} {Q R L : List ℕ} (h : outer X Q R L = true) (i j : ℕ) (hi : i < R.length) (hj : j < Q.length)
    (h2 : i + j < L.length) : R.getD i 0 + (Q.getD j 0 + L.getD (i + j) 0) ≤ X := by
  induction R generalizing L i with
  | nil => simp at hi
  | cons r R ih =>
    have h' := cond_and (show cond (inner X r Q L) (outer X Q R L.tail) false = true from h)
    cases i with
    | zero => rw [zero_add] at h2 ⊢; exact inner_true h'.1 j hj h2
    | succ i =>
      have := ih h'.2 i (by simpa using hi) (by simp; omega)
      rw [List.getD_cons_succ, show i + 1 + j = i + j + 1 by ring]
      cases L with
      | nil => simpa using this
      | cons l L => simpa using this

theorem double_get {l : List ℕ} {n : ℕ} (hn : n < 2 * l.length) : (l ++ l).getD n 0 = l.getD (n % l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_or_ge n l.length with h | h
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
  · rw [List.getElem?_append_right h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-! ### Constants -/

structure Cst.Ok (c : Cst) (A B : ℝ) : Prop where
  hk : 5 ≤ c.k
  ho : Odd c.k
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  hAB : A * co c.k ≤ B
  hBA : B ≤ A
  hA : A * D ≤ c.A
  hB : B * D ≤ c.B
  hBl : c.Bl ≤ B * D
  hb0 : B / (c.k * si c.k) * D ≤ c.b0
  hal : alpha c.k * D ≤ c.al
  hkt : c.k * tan (ang c.k / 2) * D ≤ c.kt
  st0 : 0 < c.st
  hst : c.st ≤ sin (ang c.k) * D
  hct : cos (ang c.k) / sin (ang c.k) * D ≤ c.ct
  hcu : co c.k * D ≤ c.cu
  lS : c.S.length = c.k
  lC : c.C.length = 2 * c.k
  hS : ∀ d < c.k, |sin (d * ang c.k)| * D ≤ c.S.getD d 0
  hC : ∀ y < 2 * c.k, |cos (y * (ang c.k / 2))| * D ≤ c.C.getD y 0

variable {c : Cst} {A B : ℝ}

theorem D_pos : (0 : ℝ) < D := by norm_num

theorem Cst.Ok.cos_mod (ok : c.Ok A B) (n : ℕ) : |cos (n * (ang c.k / 2))| * D ≤ c.C.getD (n % (2 * c.k)) 0 := by
  have hk := ok.hk
  have h := ok.hC (n % (2 * c.k)) (Nat.mod_lt _ (by omega))
  have e : (n : ℝ) * (ang c.k / 2) = (n % (2 * c.k) : ℕ) * (ang c.k / 2) + (n / (2 * c.k) : ℕ) * π := by
    have : (n : ℝ) = (n % (2 * c.k) : ℕ) + (2 * c.k) * (n / (2 * c.k) : ℕ) := by exact_mod_cast (Nat.mod_add_div n (2 * c.k)).symm
    nth_rw 1 [this]; rw [← mul_ang hk]; ring
  rw [e]
  have := abs_cos_int_mul_pi ((n % (2 * c.k) : ℕ) * (ang c.k / 2)) (n / (2 * c.k) : ℕ)
  rw [Int.cast_natCast] at this; rw [this]; exact h

theorem wt_mul_le (ok : c.Ok A B) (y : ℕ) : wt A B y * D ≤ (if y % 2 = 1 then c.A else c.B : ℕ) := by
  unfold wt; simp only [show ((y : ℤ) % 2 = 1) ↔ y % 2 = 1 by omega]
  split_ifs
  · exact ok.hA
  · exact ok.hB

theorem rows_length (ok : c.Ok A B) (a b : ℕ) : (rows c a b).length = c.k := (rowsGo_length _ _ _ _ _).trans ok.lS

/-- One representative direction out of `2k`. -/
theorem reduce_dir (hk : 5 ≤ c.k) (y : ℤ) : ∃ y' < 2 * c.k, ∀ d : ℝ, wt A B y = wt A B (y' : ℕ) ∧
    |cos (d + y * (ang c.k / 2))| = |cos (d + (y' : ℕ) * (ang c.k / 2))| := by
  have h0 := Int.emod_nonneg y (show ((2 * c.k : ℕ) : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos y (show 0 < ((2 * c.k : ℕ) : ℤ) by omega)
  have h2 := Int.emod_add_mul_ediv y (2 * c.k : ℕ)
  refine ⟨(y % (2 * c.k : ℕ)).toNat, by omega, fun d => ⟨wt_congr ?_, ?_⟩⟩
  · have : (y % (2 * c.k : ℕ)) % 2 = y % 2 := Int.emod_emod_of_dvd y ⟨(c.k : ℤ), by push_cast; ring⟩
    omega
  · have h3 : (y : ℝ) = ((y % (2 * c.k : ℕ)).toNat : ℝ) + (2 * c.k) * (y / (2 * c.k : ℕ) : ℤ) := by
      have h4 : (((y % (2 * c.k : ℕ)).toNat : ℕ) : ℤ) = y % (2 * c.k : ℕ) := Int.toNat_of_nonneg h0
      have h5 : y = (((y % (2 * c.k : ℕ)).toNat : ℕ) : ℤ) + (2 * c.k : ℕ) * (y / (2 * c.k : ℕ)) := by rw [h4]; exact h2.symm
      exact_mod_cast h5
    rw [h3, show d + (((y % (2 * c.k : ℕ)).toNat : ℝ) + (2 * c.k) * (y / (2 * c.k : ℕ) : ℤ)) * (ang c.k / 2) =
      d + (y % (2 * c.k : ℕ)).toNat * (ang c.k / 2) + (y / (2 * c.k : ℕ) : ℤ) * (c.k * ang c.k) by ring, mul_ang hk,
      abs_cos_int_mul_pi]

theorem rows_le (ok : c.Ok A B) (a b : ℕ) {d : ℕ} (hd : d < c.k) : RowLe c.k A B a b d ((rows c a b).getD d 0 / D ^ 2) := by
  have hk := ok.hk
  intro y
  obtain ⟨y', hy', h⟩ := reduce_dir (A := A) (B := B) hk y
  rw [(h 0).1, (h _).2]
  have h0 := (h 0).2; rw [zero_add, zero_add] at h0; rw [h0]
  rw [le_div_iff₀ (by norm_num)]
  have hg := rowsGo_get c a b c.S (c.C ++ c.C) d (by rw [ok.lS]; exact hd)
  have hs := scan_le a b c.C ((c.C ++ c.C).drop (2 * d)) c.B c.A 0 y' (by rw [ok.lC]; exact hy')
    (by rw [List.length_drop, List.length_append, ok.lC]; omega)
  rw [show rows c a b = rowsGo c a b c.S (c.C ++ c.C) from rfl, hg]
  have e1 : ((c.C ++ c.C).drop (2 * d)).getD y' 0 = c.C.getD ((2 * d + y') % (2 * c.k)) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, double_get (by rw [ok.lC]; omega), ok.lC]
  rw [e1] at hs
  have s1 := ok.hS d hd
  have c1 := ok.hC y' hy'
  have c2 := ok.cos_mod (2 * d + y')
  rw [show ((2 * d + y' : ℕ) : ℝ) * (ang c.k / 2) = (d : ℝ) * ang c.k + y' * (ang c.k / 2) by push_cast; ring] at c2
  have w1 := wt_mul_le ok y'
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (if y' % 2 = 1 then c.A else c.B) = w := ⟨_, rfl⟩
  rw [hw] at hs w1
  have hs' : (w : ℝ) * (a * (c.C.getD y' 0 : ℕ) + b * (c.C.getD ((2 * d + y') % (2 * c.k)) 0 : ℕ)) ≤
      (scan a b c.C ((c.C ++ c.C).drop (2 * d)) c.B c.A 0 : ℕ) := by exact_mod_cast hs
  have h1 : wt A B y' * (a * |cos (y' * (ang c.k / 2))| + b * |cos (d * ang c.k + y' * (ang c.k / 2))|) * (D : ℝ) ^ 2 ≤
      (w : ℝ) * (a * (c.C.getD y' 0 : ℕ) + b * (c.C.getD ((2 * d + y') % (2 * c.k)) 0 : ℕ)) := by
    calc _ = (wt A B y' * D) * (a * (|cos (y' * (ang c.k / 2))| * D) + b * (|cos (d * ang c.k + y' * (ang c.k / 2))| * D)) := by ring
      _ ≤ _ := mul_le_mul w1 (add_le_add (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg a))
          (mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg b))) (by positivity) (Nat.cast_nonneg _)
  have h2 : (a : ℝ) * b * |sin (d * ang c.k)| * (D : ℝ) ^ 2 ≤ a * b * (c.S.getD d 0 : ℕ) * D := by
    calc _ = (a : ℝ) * b * D * (|sin (d * ang c.k)| * D) := by ring
      _ ≤ (a : ℝ) * b * D * (c.S.getD d 0 : ℕ) := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = _ := by ring
  simp only [Int.cast_natCast]
  rw [add_mul]
  exact (add_le_add h2 (h1.trans hs')).trans (le_of_eq (by push_cast; ring))

/-- Index of a line. -/
def idx (k : ℕ) (d : ℤ) : ℕ := (d % k).toNat
theorem idx_lt {k : ℕ} (hk : 5 ≤ k) (d : ℤ) : idx k d < k := by
  have := Int.emod_nonneg d (show (k : ℤ) ≠ 0 by omega); have := Int.emod_lt_of_pos d (show 0 < (k : ℤ) by omega)
  unfold idx; omega
theorem idx_cast {k : ℕ} (hk : 5 ≤ k) (d : ℤ) : ((idx k d : ℕ) : ℤ) = d % k :=
  Int.toNat_of_nonneg (Int.emod_nonneg d (by omega))

theorem rows_int (ok : c.Ok A B) (a b : ℕ) (d : ℤ) : RowLe c.k A B a b d ((rows c a b).getD (idx c.k d) 0 / D ^ 2) := by
  have hk := ok.hk
  refine (rows_le ok a b (idx_lt hk d)).mod hk ?_
  rw [idx_cast hk]; simp

/-! ### Table -/

theorem tab_row (c : Cst) {M a b : ℕ} (h : a + b ≤ M) : (tab c M).row a b = rows c a b := by
  have h1 : a < M + 1 := by omega
  have h2 : b < M + 1 - a := by omega
  simp [Tab.row, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1, List.getElem?_range h2]

/-- Any three lines with masses of sum `m`. -/
theorem triAll_le (ok : c.Ok A B) {M m X : ℕ} (hm : m ≤ M) (h : triAll (tab c M) m X = true) {a b e : ℕ} (hs : a + b + e = m)
    (i j l : ℤ) : ∃ u₁ u₂ u₃ : ℝ, RowLe c.k A B a b (j - i) u₁ ∧ RowLe c.k A B b e (l - j) u₂ ∧ RowLe c.k A B e a (i - l) u₃ ∧
      (u₁ + u₂ + u₃) * D ≤ X := by
  have hk := ok.hk
  have h1 := upto_true (upto_true h a (by omega)) b (by omega)
  rw [show m - a - b = e by omega, tab_row c (by omega), tab_row c (by omega), tab_row c (by omega)] at h1
  -- `i' = l - i`, `j' = j - l`
  set i' := idx c.k (l - i); set j' := idx c.k (j - l)
  have hi := idx_lt hk (l - i); have hj := idx_lt hk (j - l)
  have h2 := outer_true h1 i' j' (by rw [rows_length ok]; exact hi) (by rw [rows_length ok]; exact hj)
    (by rw [List.length_append, rows_length ok]; omega)
  rw [double_get (by rw [rows_length ok]; omega), rows_length ok] at h2
  have e1 : (i' + j') % c.k = idx c.k (j - i) := by
    have a1 := idx_cast hk (l - i); have a2 := idx_cast hk (j - l); have a3 := idx_cast hk (j - i)
    zify; rw [a3, a1, a2, ← Int.add_emod]; congr 1; ring
  rw [e1] at h2
  refine ⟨_, (rows c b e).getD j' 0 / D ^ 2, (rows c e a).getD i' 0 / D ^ 2, rows_int ok a b (j - i), ?_, ?_, ?_⟩
  · rw [show l - j = -(j - l) by ring]; exact (rows_int ok b e (j - l)).neg
  · rw [show i - l = -(l - i) by ring]; exact (rows_int ok e a (l - i)).neg
  · have h3 : (((rows c e a).getD i' 0 : ℕ) : ℝ) + ((rows c b e).getD j' 0 + (rows c a b).getD (idx c.k (j - i)) 0) ≤ X * D := by
      exact_mod_cast h2
    rw [← add_div, ← add_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    calc _ = ((((rows c e a).getD i' 0 : ℕ) : ℝ) + ((rows c b e).getD j' 0 + (rows c a b).getD (idx c.k (j - i)) 0)) * D := by ring
      _ ≤ X * D * D := mul_le_mul_of_nonneg_right h3 D_pos.le
      _ = _ := by ring

end OddHulls.C.Check
