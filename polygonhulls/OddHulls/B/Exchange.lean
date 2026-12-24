module

public import OddHulls.B.BestSum

/-! The word formula `V(h; a, b)`, its maximum, and the exchange of one letter by two units. The two inequalities are called (E1) and (E2). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad Best)

variable {k m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

/-- Sorted words with a legal base, the hypotheses of `path_value`. -/
structure Adm (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : Prop where
  word : ∀ i < m, (h i - i) % 2 = 0
  sorted : ∀ i j, i < j → j < m → h i ≤ h j + 1
  first : (a - h 0) % 2 = 1
  last : (b - h (m - 1)) % 2 = 0
  base : |a - b| ≤ 2
  legal : ∀ i < m, a ≤ h i + k + 1 ∧ h i - 1 ≤ b

/-- A word and base with the greatest value of the formula, and the window for its letters. -/
structure Top (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : Prop where
  adm : Adm k m h a b
  window : ∀ i < m, (h i - 1 ≤ a ∧ a ≤ h i + k + 1) ∧ h i - 1 ≤ b ∧ b ≤ h i + k + 1
  width : ∀ i j, i < m → j < m → h i ≤ h j + k + 1
  max : ∀ h' a' b', Adm k m h' a' b' → pathValue k m h' a' b' ≤ pathValue k m h a b
  best : ∀ h' L, Chains.Polygon k m h' L → Chains.value k h' L ≤ pathValue k m h a b

theorem exists_top (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) : ∃ h a b, Top k m h a b := by
  obtain ⟨h, L, B⟩ := Chains.existence k m hk
  obtain ⟨g, a, b, q1, q2, q3, q4, q5, q6, q7, q8⟩ := best_value hk ho hm B
  refine ⟨g, a, b, ⟨q1, q2, q3, q4, q5, fun i hi => ⟨(q6 i hi).1.2, (q6 i hi).2.1⟩⟩, q6, q7, fun h' a' b' A => ?_,
    fun h' L' hL => (B.max h' L' hL).trans q8⟩
  obtain ⟨L', hL', hv⟩ := path_polygon hk ho hm A.word A.sorted A.first A.last A.base A.legal
  exact hv.trans ((B.max h' L' hL').trans q8)

/-! ### The formula in parts -/

/-- Number of descents. -/
def descents (m : ℕ) (h : ℕ → ℤ) : ℕ := ((range (m - 1)).filter fun i => h (i + 1) = h i - 1).card

def xi (k : ℕ) : ℝ := if k % 4 = 1 then sin (ang k) - 2 * (rad k ^ 2 * sin (ang k) * (1 - cos (ang k)))
    else sin (ang k) * (1 - 2 * si k / cos (ang k)) + 2 * (rad k ^ 2 * sin (ang k) * (1 - cos (ang k)))

theorem xi_pos (hk : 5 ≤ k) (ho : Odd k) : 0 < xi k ∧ xi k < sin (ang k) := by
  obtain ⟨A, E, ε, h1, hA, hE, hE2, hA3, h2, h3⟩ := halves hk ho
  have := extra_pos hk h1 h2 h3
  rwa [extra_eq hk h1 h2 h3] at this

def pairs (k m : ℕ) (h : ℕ → ℤ) : ℝ := ∑ j ∈ range m, ∑ i ∈ range j, sin ((h j - h i) * ang k)

def baseSum (k m : ℕ) (h : ℕ → ℤ) (a : ℤ) : ℝ := ∑ i ∈ range m, sin ((a - h i) * ang k)

theorem pathValue_parts (k m : ℕ) : ∃ c : ℤ → ℤ → ℝ, ∀ h a b, pathValue k m h a b = c a b + pairs k m h +
    descents m h * xi k + rad k * (baseSum k m h a + baseSum k m h b) := by
  refine ⟨fun a b => pathValue k m (fun _ => 0) a b - pairs k m (fun _ => 0) -
    descents m (fun _ => 0) * xi k - rad k * (baseSum k m (fun _ => 0) a + baseSum k m (fun _ => 0) b), fun h a b => ?_⟩
  simp only [pathValue, xi, pairs, descents, baseSum, sum_add_distrib]
  ring

/-- Doubled area added by a step. -/
def stepC (k : ℕ) : ℝ := if k % 4 = 1 then 2 * rad k * co k + rad k ^ 2 * sin (ang k) * (1 - cos (ang k))
    else 2 * rad k * co k - rad k ^ 2 * sin (ang k) * (1 - cos (ang k))

theorem pathValue_form (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : pathValue k m h a b = cell2 k + m * stepC k + pairs k m h +
    descents m h * xi k + rad k * (baseSum k m h a + baseSum k m h b) +
    rad k ^ 2 * (sin ((a - b) * ang k) - (a - b) / 2 * sin (2 * ang k)) := by
  simp only [pathValue, xi, pairs, descents, baseSum, stepC, sum_add_distrib]
  ring

theorem pathValue_explicit (k m : ℕ) : ∃ K : ℝ, ∀ h a b, pathValue k m h a b = K + pairs k m h +
    descents m h * xi k + rad k * (baseSum k m h a + baseSum k m h b) +
    rad k ^ 2 * (sin ((a - b) * ang k) - (a - b) / 2 * sin (2 * ang k)) := ⟨_, pathValue_form k m⟩

/-- The formula does not change if all letters and both base points move by `z`. -/
theorem pathValue_shift (k : ℕ) {m : ℕ} {h g : ℕ → ℤ} (z a b : ℤ) (e : ∀ i < m, h i = g i + z) :
    pathValue k m h (a + z) (b + z) = pathValue k m g a b := by
  obtain ⟨K, hK⟩ := pathValue_explicit k m
  have e1 : pairs k m h = pairs k m g := sum_congr rfl fun j hj => sum_congr rfl fun i hi => by
    have := mem_range.mp hj; have := mem_range.mp hi
    rw [e j (by omega), e i (by omega)]; push_cast; congr 1; ring
  have e2 : descents m h = descents m g := congrArg card (filter_congr fun i hi => by
    have := mem_range.mp hi
    rw [e i (by omega), e (i + 1) (by omega)]; constructor <;> intro <;> omega)
  have e3 : ∀ a, baseSum k m h (a + z) = baseSum k m g a := fun a => sum_congr rfl fun i hi => by
    rw [e i (mem_range.mp hi)]; push_cast; congr 1; ring
  rw [hK, hK, e1, e2, e3, e3]
  push_cast
  rw [show (a : ℝ) + z - (b + z) = a - b by ring]

theorem baseSum_update (k : ℕ) (h : ℕ → ℤ) (a x : ℤ) {i m : ℕ} (hi : i < m) : baseSum k m (Function.update h i x) a =
    baseSum k m h a + (sin ((a - x) * ang k) - sin ((a - h i) * ang k)) := by
  rw [baseSum, baseSum, ← add_sum_erase _ _ (mem_range.mpr hi), ← add_sum_erase _ _ (mem_range.mpr hi),
    Function.update_self, sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  ring

theorem pairs_update (k : ℕ) (h : ℕ → ℤ) (x : ℤ) (i n : ℕ) : pairs k (i + 1 + n) (Function.update h i x) =
    pairs k (i + 1 + n) h + ∑ j ∈ range i, (sin ((x - h j) * ang k) - sin ((h i - h j) * ang k)) +
      ∑ j ∈ Ico (i + 1) (i + 1 + n), (sin ((h j - x) * ang k) - sin ((h j - h i) * ang k)) := by
  have low : ∀ j ≤ i, ∀ y : ℤ, ∑ l ∈ range j, sin ((y - (Function.update h i x l : ℤ)) * ang k) =
      ∑ l ∈ range j, sin ((y - h l) * ang k) := fun j hj y => sum_congr rfl fun l hl => by
    rw [Function.update_of_ne (by have := mem_range.mp hl; omega)]
  induction n with
  | zero =>
    simp only [add_zero, Ico_self, sum_empty, pairs]
    rw [sum_range_succ, sum_range_succ, Function.update_self, low i le_rfl x, sum_sub_distrib,
      sum_congr rfl fun j hj => by
        have := mem_range.mp hj
        rw [Function.update_of_ne (by omega), low j (by omega)]]
    ring
  | succ n ih =>
    have e1 : ∀ h, pairs k (i + 1 + (n + 1)) h = pairs k (i + 1 + n) h + baseSum k (i + 1 + n) h (h (i + 1 + n)) :=
      fun h => by rw [← add_assoc, pairs, sum_range_succ]; rfl
    rw [e1, e1, ih, Function.update_of_ne (by omega), baseSum_update k h _ x (by omega),
      show i + 1 + (n + 1) = i + 1 + n + 1 from rfl, sum_Ico_succ_top (by omega)]
    ring

/-- Moving letter `i` by two units, `s = ±1`, never raises the greatest value. -/
theorem Top.exchange (T : Top k m h a b) {i p : ℕ} (hi : i < m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (A : Adm k m (Function.update h i (h i + 2 * s)) a b)
    (hp : descents m h ≤ descents m (Function.update h i (h i + 2 * s)) + p) (hx : 0 ≤ xi k) :
    2 * sin (ang k) * (s * (∑ j ∈ range i, cos ((h i + s - h j) * ang k) - ∑ j ∈ Ico (i + 1) m, cos ((h j - h i - s) * ang k) -
      rad k * (cos ((a - h i - s) * ang k) + cos ((b - h i - s) * ang k)))) ≤ xi k * p := by
  obtain ⟨c, hc⟩ := pathValue_parts k m
  obtain ⟨n, rfl⟩ : ∃ n, m = i + 1 + n := ⟨m - (i + 1), by omega⟩
  have h1 := T.max _ _ _ A
  rw [hc, hc, pairs_update, baseSum_update k h a _ hi, baseSum_update k h b _ hi] at h1
  have hp' : (descents (i + 1 + n) h : ℝ) ≤ descents (i + 1 + n) (Function.update h i (h i + 2 * s)) + p := by
    exact_mod_cast hp
  have h2 := mul_le_mul_of_nonneg_right hp' hx
  have sd : ∀ y : ℝ, sin (y * ang k + s * ang k) - sin (y * ang k - s * ang k) = 2 * sin (ang k) * (s * cos (y * ang k)) := by
    intro y
    rw [sin_add, sin_sub]
    rcases hs with rfl | rfl <;> simp <;> ring
  have e1 : ∀ j, sin (((h i + 2 * s : ℤ) - h j : ℝ) * ang k) - sin ((h i - h j) * ang k) =
      2 * sin (ang k) * (s * cos ((h i + s - h j) * ang k)) := fun j => by
    rw [← sd]; push_cast; congr 2 <;> ring
  have e2 : ∀ y : ℤ, sin ((y - (h i + 2 * s : ℤ) : ℝ) * ang k) - sin ((y - h i) * ang k) =
      -(2 * sin (ang k) * (s * cos ((y - h i - s) * ang k))) := fun y => by
    rw [← sd]; push_cast
    rw [neg_sub]; congr 2 <;> ring
  simp only [e1, e2, sum_neg_distrib, ← mul_sum] at h1
  linarith

/-- (E1): raise the letter `h i` before a jump of at least 3. -/
theorem Top.up (T : Top k m h a b) (hk : 5 ≤ k) (ho : Odd k) {i : ℕ} (hi : i + 1 < m) (hG : h i + 3 ≤ h (i + 1)) :
    2 * sin (ang k) * (∑ j ∈ range i, cos ((h i + 1 - h j) * ang k) - ∑ j ∈ Ico (i + 1) m, cos ((h j - h i - 1) * ang k) -
      rad k * (cos ((a - h i - 1) * ang k) + cos ((b - h i - 1) * ang k))) ≤
      xi k * (if 0 < i ∧ h i = h (i - 1) - 1 then 1 else 0 : ℕ) := by
  have A := T.adm
  have u : ∀ j, Function.update h i (h i + 2 * 1) j = if j = i then h i + 2 else h j := fun j => by
    simp [Function.update_apply]
  have hs := A.sorted
  have key := T.exchange (i := i) (p := if 0 < i ∧ h i = h (i - 1) - 1 then 1 else 0) (by omega) (Or.inl rfl) (s := 1)
    ⟨fun j hj => ?_, fun j l hjl hl => ?_, ?_, ?_, A.base, fun j hj => ?_⟩ ?_ (xi_pos hk ho).1.le
  · simpa using key
  · have := A.word j hj; rw [u]; split_ifs with c
    · subst c; omega
    · exact this
  · rw [u, u]
    split_ifs with c1 c2 c2
    · omega
    · subst c1
      rcases eq_or_ne l (j + 1) with rfl | hne
      · omega
      · have := hs (j + 1) l (by omega) hl; omega
    · subst c2; have := hs j l hjl hl; omega
    · exact hs j l hjl hl
  · have := A.first; rw [u]; split_ifs with c
    · subst c; omega
    · exact this
  · have := A.last; rw [u, ite_eq_right (by omega)]; exact this
  · have := A.legal j hj; rw [u]; split_ifs with c
    · subst c; have := A.legal (j + 1) (by omega); omega
    · exact this
  · simp only [descents]
    split_ifs with c
    · refine (card_le_card (t := insert (i - 1) (filter _ _)) fun y hy => ?_).trans (card_insert_le _ _)
      simp only [mem_insert, mem_filter, mem_range] at hy ⊢
      by_cases hyi : y = i - 1
      · exact Or.inl hyi
      · refine Or.inr ⟨hy.1, ?_⟩
        have : y ≠ i := by rintro rfl; omega
        rw [u, u, ite_eq_right (by omega), ite_eq_right this]; exact hy.2
    · rw [add_zero]
      refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_range] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have : y ≠ i := by rintro rfl; omega
      have : y + 1 ≠ i := by rintro rfl; exact c ⟨by omega, by simpa using hy.2⟩
      rw [u, u, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hy.2

/-- (E2): lower the letter `h (i+1)` after a jump of at least 3. -/
theorem Top.down (T : Top k m h a b) (hk : 5 ≤ k) (ho : Odd k) {i : ℕ} (hi : i + 1 < m) (hG : h i + 3 ≤ h (i + 1)) :
    2 * sin (ang k) * (∑ j ∈ Ico (i + 2) m, cos ((h j - h (i + 1) + 1) * ang k) -
      ∑ j ∈ range (i + 1), cos ((h (i + 1) - 1 - h j) * ang k) +
      rad k * (cos ((a - h (i + 1) + 1) * ang k) + cos ((b - h (i + 1) + 1) * ang k))) ≤
      xi k * (if i + 2 < m ∧ h (i + 2) = h (i + 1) - 1 then 1 else 0 : ℕ) := by
  have A := T.adm
  have u : ∀ j, Function.update h (i + 1) (h (i + 1) + 2 * (-1)) j = if j = i + 1 then h (i + 1) - 2 else h j := fun j => by
    simp [Function.update_apply]; rfl
  have hs := A.sorted
  have key := T.exchange (i := i + 1) (p := if i + 2 < m ∧ h (i + 2) = h (i + 1) - 1 then 1 else 0) hi (Or.inr rfl) (s := -1)
    ⟨fun j hj => ?_, fun j l hjl hl => ?_, ?_, ?_, A.base, fun j hj => ?_⟩ ?_ (xi_pos hk ho).1.le
  · refine le_trans (le_of_eq ?_) key
    push_cast
    simp only [sub_neg_eq_add, ← sub_eq_add_neg, show i + 1 + 1 = i + 2 from rfl]
    ring
  · have := A.word j hj; rw [u]; split_ifs with c
    · subst c; omega
    · exact this
  · rw [u, u]
    split_ifs with c1 c2 c2
    · omega
    · subst c1; have := hs (i + 1) l hjl hl; omega
    · subst c2
      rcases eq_or_ne j i with rfl | hne
      · omega
      · have := hs j i (by omega) (by omega); omega
    · exact hs j l hjl hl
  · have := A.first; rw [u, ite_eq_right (by omega)]; exact this
  · have := A.last; rw [u]; split_ifs with c
    · rw [c] at this; omega
    · exact this
  · have := A.legal j hj; rw [u]; split_ifs with c
    · subst c; have := A.legal i (by omega); omega
    · exact this
  · simp only [descents]
    split_ifs with c
    · refine (card_le_card (t := insert (i + 1) (filter _ _)) fun y hy => ?_).trans (card_insert_le _ _)
      simp only [mem_insert, mem_filter, mem_range] at hy ⊢
      by_cases hyi : y = i + 1
      · exact Or.inl hyi
      · refine Or.inr ⟨hy.1, ?_⟩
        have : y ≠ i := by rintro rfl; omega
        rw [u, u, ite_eq_right (by omega), ite_eq_right hyi]; exact hy.2
    · rw [add_zero]
      refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_range] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have : y ≠ i := by rintro rfl; omega
      have : y ≠ i + 1 := by rintro rfl; exact c ⟨by omega, hy.2⟩
      rw [u, u, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hy.2

end OddHulls.B
