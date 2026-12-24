module

public import OddHulls.B.FiveWords

/-! The best word can be taken with first letter 0 and all letters in `[-1, k]`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

/-! ### Moving all letters -/

theorem Top.shift (T : Top k m h a b) (z : ℤ) (hz : z % 2 = 0) : Top k m (fun i => h i - z) (a - z) (b - z) := by
  have A := T.adm
  have e : pathValue k m (fun i => h i - z) (a - z) (b - z) = pathValue k m h a b := by
    have := pathValue_shift k (m := m) (h := h) (g := fun i => h i - z) z (a - z) (b - z) fun i _ => by ring
    rw [← this]; simp
  refine ⟨⟨fun i hi => ?_, fun i j hij hj => ?_, ?_, ?_, ?_, fun i hi => ?_⟩, fun i hi => ?_, fun i j hi hj => ?_,
    fun h' a' b' A' => (T.max h' a' b' A').trans e.ge, fun h' L hL => (T.best h' L hL).trans e.ge⟩
  · have := A.word i hi; omega
  · have := A.sorted i j hij hj; omega
  · have := A.first; omega
  · have := A.last; omega
  · have := A.base; rwa [sub_sub_sub_cancel_right]
  · have := A.legal i hi; omega
  · have := T.window i hi; omega
  · have := T.width i j hi hj; omega

/-! ### Reversal -/

theorem descents_sum (m : ℕ) (h : ℕ → ℤ) : descents m h = ∑ i ∈ range (m - 1), if h (i + 1) = h i - 1 then 1 else 0 := by
  rw [descents, card_filter]

theorem pairs_square (k m : ℕ) (h : ℕ → ℤ) :
    pairs k m h = ∑ j ∈ range m, ∑ i ∈ range m, if i < j then sin ((h j - h i) * ang k) else 0 := by
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; have := mem_range.mp hj; simp only [mem_filter, mem_range]; omega

theorem pathValue_reverse (hk : 5 ≤ k) (hm : 1 ≤ m) (h : ℕ → ℤ) (a b : ℤ) :
    pathValue k m (fun i => k - h (m - 1 - i)) (2 * k - b) (2 * k - a) = pathValue k m h a b := by
  obtain ⟨K, hK⟩ := pathValue_explicit k m
  have hkt := Chains.k_ang hk
  have e1 : pairs k m (fun i => k - h (m - 1 - i)) = pairs k m h := by
    rw [pairs_square, pairs_square, sum_comm, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hj
    have := mem_range.mp hi
    rw [show m - 1 - (m - 1 - j) = j by omega, show m - 1 - (m - 1 - i) = i by omega]
    by_cases c : i < j
    · rw [ite_eq_left (by omega), ite_eq_left c]; push_cast; congr 1; ring
    · rw [ite_eq_right (by omega), ite_eq_right c]
  have e2 : descents m (fun i => k - h (m - 1 - i)) = descents m h := by
    rw [descents_sum, descents_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show m - 1 - (m - 1 - 1 - i + 1) = i by omega, show m - 1 - (m - 1 - 1 - i) = i + 1 by omega]
    refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl <;> omega
  have e3 : ∀ a : ℤ, baseSum k m (fun i => k - h (m - 1 - i)) (2 * k - a) = baseSum k m h a := fun a => by
    rw [baseSum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show m - 1 - (m - 1 - i) = i by omega, ← sin_pi_sub, ← hkt]
    push_cast; congr 1; ring
  rw [hK, hK, e1, e2, e3, e3]
  push_cast
  rw [show (2 * k - b - (2 * k - a) : ℝ) = a - b by ring]; ring

/-! ### No letter `k + 1` at the end -/

theorem pairs_rotate (hk : 5 ≤ k) {n : ℕ} {g : ℕ → ℤ} (h0 : h 0 = 0) (g1 : ∀ i ≤ n, g i = h (i + 1) + k)
    (g2 : g (n + 1) = 2 * k) : pairs k (n + 2) g = pairs k (n + 2) h := by
  have hkt := Chains.k_ang hk
  have a1 : pairs k (n + 2) h = ∑ j ∈ range (n + 1), ∑ i ∈ range j, sin ((h (j + 1) - h (i + 1)) * ang k) +
      ∑ j ∈ range (n + 1), sin ((h (j + 1) - h 0) * ang k) := by
    rw [pairs, sum_range_succ']; simp only [sum_range_succ', range_zero, sum_empty, add_zero, sum_add_distrib]
  have a2 : pairs k (n + 2) g = ∑ j ∈ range (n + 1), ∑ i ∈ range j, sin ((h (j + 1) - h (i + 1)) * ang k) +
      ∑ j ∈ range (n + 1), sin ((h (j + 1) - h 0) * ang k) := by
    rw [pairs, sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
      have := mem_range.mp hj; have := mem_range.mp hi
      rw [g1 j (by omega), g1 i (by omega)]; push_cast; congr 1; ring
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [g1 j (by omega), g2, h0, ← sin_pi_sub, ← hkt]; push_cast; congr 1; ring
  rw [a1, a2]

/-- Moving the first letter 0 to the end as `k` and turning by `k` raises the value if the last letter is `k + 1`. -/
theorem rotate_gain (hk : 5 ≤ k) (ho : Odd k) {n : ℕ} (h0 : h 0 = 0) (h1 : h 1 ≠ -1) (hn : h (n + 1) = k + 1) :
    pathValue k (n + 2) h k (k + 1) <
      pathValue k (n + 2) (fun i => if i ≤ n then h (i + 1) + k else 2 * k) (2 * k + 1) (2 * k) := by
  obtain ⟨K, hK⟩ := pathValue_explicit k (n + 2)
  have hkt := Chains.k_ang hk
  obtain ⟨t0, h5, hsi, hs1, hc2, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  have hxi := (xi_pos hk ho).1
  have hS : 0 < sin (ang k) := by rw [e2]; positivity
  have hct : cos (ang k) < 1 := by rw [e1]; nlinarith
  set g : ℕ → ℤ := fun i => if i ≤ n then h (i + 1) + k else 2 * k with hg
  have g1 : ∀ i ≤ n, g i = h (i + 1) + k := fun i hi => ite_eq_left hi
  have g2 : g (n + 1) = 2 * k := ite_eq_right (by omega)
  have p1 := pairs_rotate hk h0 g1 g2
  have p2 : descents (n + 2) h + 1 = descents (n + 2) g := by
    rw [descents_sum, descents_sum, show n + 2 - 1 = n + 1 from rfl, sum_range_succ', sum_range_succ,
      ite_eq_right (by rw [zero_add, h0]; omega), ite_eq_left (by rw [g2, g1 n le_rfl, hn]; ring), add_zero]
    refine congrArg (· + 1) ?_
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [g1 i (by omega), g1 (i + 1) (by omega)]
    refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl <;> omega
  have p3 : baseSum k (n + 2) g (2 * k + 1) = baseSum k (n + 2) h (k + 1) + 2 * sin (ang k) := by
    have q1 : sin (((k + 1 : ℤ) - (0 : ℤ) : ℝ) * ang k) = -sin (ang k) := by
      rw [← sin_add_pi, ← hkt]; push_cast; congr 1; ring
    have q2 : ∀ i ∈ range (n + 1), sin (((2 * k + 1 : ℤ) - g i : ℝ) * ang k) = sin (((k + 1 : ℤ) - h (i + 1) : ℝ) * ang k) :=
      fun i hi => by
        rw [g1 i (by have := mem_range.mp hi; omega)]; push_cast; congr 1; ring
    have q3 : sin (((2 * k + 1 : ℤ) - (2 * k : ℤ) : ℝ) * ang k) = sin (ang k) := by push_cast; congr 1; ring
    rw [baseSum, baseSum, sum_range_succ, g2, sum_congr rfl q2, q3]
    conv_rhs => rw [sum_range_succ', h0, q1]
    ring
  have p4 : baseSum k (n + 2) g (2 * k) = baseSum k (n + 2) h k := by
    have q1 : sin (((k : ℤ) - (0 : ℤ) : ℝ) * ang k) = 0 := by
      rw [← sin_pi, ← hkt]; push_cast; congr 1; ring
    have q2 : ∀ i ∈ range (n + 1), sin (((2 * k : ℤ) - g i : ℝ) * ang k) = sin (((k : ℤ) - h (i + 1) : ℝ) * ang k) :=
      fun i hi => by
        rw [g1 i (by have := mem_range.mp hi; omega)]; push_cast; congr 1; ring
    rw [baseSum, baseSum, sum_range_succ, g2, sum_congr rfl q2]
    conv_rhs => rw [sum_range_succ', h0, q1]
    simp
  rw [hK, hK, p1, ← p2, p3, p4]
  push_cast
  have s1 : sin (((k : ℝ) - (k + 1)) * ang k) = -sin (ang k) := by rw [← sin_neg]; congr 1; ring
  have s2 : sin (((2 * k + 1 : ℝ) - 2 * k) * ang k) = sin (ang k) := by congr 1; ring
  rw [s1, s2, sin_two_mul]
  have q1 : 0 < rad k ^ 2 * (sin (ang k) * (1 - cos (ang k))) := by
    have : 0 < 1 - cos (ang k) := by linarith
    positivity
  have q2 : 0 < rad k * sin (ang k) := by positivity
  nlinarith

/-- A best word with first letter 0, all letters in `[-1, k]`, jumps at most `(k-1)/2` and width at most `k+1`. -/
theorem exists_ordered (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) : ∃ h a b, Adm k m h a b ∧ Ordered k m h ∧
    (∀ i, i + 1 < m → 2 * (h (i + 1) - h i) + 1 ≤ k) ∧ (∀ i j, i < m → j < m → h i ≤ h j + k + 1) ∧
    ∀ h' L, Chains.Polygon k m h' L → Chains.value k h' L ≤ pathValue k m h a b := by
  obtain ⟨h, a, b, T⟩ := exists_top hk ho hm
  have T := T.shift (h 0) (by simpa using T.adm.word 0 hm)
  have h0 : (fun i => h i - h 0) 0 = 0 := by simp
  generalize (fun i => h i - h 0) = h at T h0
  generalize a - _ = a at T
  generalize b - _ = b at T
  obtain ⟨p, hp⟩ := ho
  have A := T.adm
  have J : ∀ i, i + 1 < m → 2 * (h (i + 1) - h i) + 1 ≤ k := fun i hi => T.jump hk ⟨p, hp⟩ hi
  have lo : ∀ i < m, -1 ≤ h i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · omega
    · have := A.sorted 0 i hi0 hi; omega
  by_cases hall : ∀ i < m, h i ≤ k
  · exact ⟨h, a, b, A, ⟨fun _ => h0, fun i hi => ⟨A.word i hi, lo i hi, hall i hi⟩, A.sorted⟩, J, T.width, T.best⟩
  push Not at hall
  obtain ⟨i, hi, hik⟩ := hall
  have top : h i = k + 1 := by have := T.width i 0 hi (by omega); omega
  have lo' : ∀ j < m, 0 ≤ h j := fun j hj => by have := T.width i j hi hj; omega
  have hi' : ∀ j < m, h j ≤ k + 1 := fun j hj => by have := T.width j 0 hj (by omega); omega
  have last : k ≤ h (m - 1) := by
    rcases (show i = m - 1 ∨ i < m - 1 by omega) with e | e
    · rw [← e]; omega
    · have := A.sorted i (m - 1) e (by omega); omega
  have wl := A.word (m - 1) (by omega)
  rcases (show h (m - 1) = k ∨ h (m - 1) = k + 1 by have := hi' (m - 1) (by omega); omega) with hl | hl
  · -- read the word backwards
    refine ⟨fun i => k - h (m - 1 - i), 2 * k - b, 2 * k - a, ⟨fun i hi => ?_, fun i j hij hj => ?_, ?_, ?_, ?_, fun i hi => ?_⟩,
      ⟨fun _ => ?_, fun i hi => ⟨?_, ?_, ?_⟩, fun i j hij hj => ?_⟩, fun i hi => ?_, fun i j hi hj => ?_, fun h' L hL => ?_⟩
    · have := A.word (m - 1 - i) (by omega); push_cast [Nat.cast_sub (show 1 ≤ m from hm),
        Nat.cast_sub (show i ≤ m - 1 by omega)] at *; omega
    · have := A.sorted (m - 1 - j) (m - 1 - i) (by omega) (by omega); omega
    · have := A.last; simp only [Nat.sub_zero]; omega
    · have := A.first; simp only [Nat.sub_self]; rw [h0] at *; omega
    · have := A.base; rw [abs_le] at *; omega
    · have := T.window (m - 1 - i) (by omega); omega
    · simp only [Nat.sub_zero, hl, sub_self]
    · have := A.word (m - 1 - i) (by omega); push_cast [Nat.cast_sub (show 1 ≤ m from hm),
        Nat.cast_sub (show i ≤ m - 1 by omega)] at *; omega
    · have := hi' (m - 1 - i) (by omega); dsimp only; omega
    · have := lo' (m - 1 - i) (by omega); dsimp only; omega
    · have := A.sorted (m - 1 - j) (m - 1 - i) (by omega) (by omega); dsimp only; omega
    · have := J (m - 1 - (i + 1)) (by omega)
      rw [show m - 1 - (i + 1) + 1 = m - 1 - i by omega] at this
      dsimp only; omega
    · have := T.width (m - 1 - j) (m - 1 - i) (by omega) (by omega); dsimp only; omega
    · rw [pathValue_reverse hk hm]; exact T.best h' L hL
  · -- impossible
    exfalso
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by
      have : m ≠ 1 := by rintro rfl; simp [h0] at hl; omega
      omega⟩
    simp only [show n + 2 - 1 = n + 1 from rfl] at *
    have w1 := T.window 0 (by omega)
    have w2 := T.window (n + 1) (by omega)
    have f1 := A.first
    have f2 := A.last
    simp only [show n + 2 - 1 = n + 1 from rfl] at f2
    rw [h0] at w1 f1
    rw [hl] at w2 f2
    obtain rfl : a = k := by omega
    obtain rfl : b = k + 1 := by omega
    have x1 := A.word 1 (by omega)
    refine (rotate_gain hk ⟨p, hp⟩ h0 (by have := lo' 1 (by omega); omega) hl).not_ge
      (T.max _ _ _ ⟨fun i hi => ?_, fun i j hij hj => ?_, ?_, ?_, ?_, fun i hi => ?_⟩)
    · split_ifs with c
      · have := A.word (i + 1) (by omega); push_cast at this; omega
      · obtain rfl : i = n + 1 := by omega
        push_cast at wl ⊢; omega
    · rw [ite_eq_left (show i ≤ n by omega)]; split_ifs with c
      · have := A.sorted (i + 1) (j + 1) (by omega) (by omega); omega
      · have := hi' (i + 1) (by omega); omega
    · simp only [Nat.zero_le, ite_true, zero_add]; push_cast at x1; omega
    · simp only [show n + 2 - 1 = n + 1 from rfl]; rw [ite_eq_right (by omega)]; omega
    · rw [abs_le]; omega
    · split_ifs with c
      · have := lo' (i + 1) (by omega); have := hi' (i + 1) (by omega); omega
      · omega

end OddHulls.B
