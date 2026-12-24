module

public import OddHulls.B.Five

/-! Pentagons, continued: the four words left by the check are smaller than `0 1 2 …`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

/-- A word given by a list. -/
def word (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

theorem less_two : pathValue 5 2 (word [0, 3]) 3 5 < pathValue 5 2 (word [0, 1]) 3 3 ∧
    pathValue 5 2 (word [0, 3]) 5 3 < pathValue 5 2 (word [0, 1]) 3 3 := by
  obtain ⟨K, hK⟩ := pathValue_explicit 5 2
  obtain ⟨φ, hS, hp, l1, l2, c1, r1, _, _, _, _, s2, s3, s4, s5, s6⟩ := five_values
  have d1 : descents 2 (word [0, 3]) = 0 := by decide
  have d2 : descents 2 (word [0, 1]) = 0 := by decide
  simp only [hK, d1, d2, pairs, baseSum, sum_range_succ, range_zero, sum_empty, word, r1]
  norm_num [s2, s3, s4, s5, s6]
  generalize sin (ang 5) = S at *
  have q0 : S * φ ^ 2 = S * φ + S := by rw [hp]; ring
  have q1 := mul_lt_mul_of_pos_left l1 hS
  have q2 := mul_lt_mul_of_pos_left l2 hS
  nlinarith

theorem less_three : pathValue 5 3 (word [0, 3, 2]) 5 6 < pathValue 5 3 (word [0, 1, 2]) 3 4 ∧
    pathValue 5 3 (word [1, 0, 3]) 2 3 < pathValue 5 3 (word [1, 2, 3]) 4 5 := by
  obtain ⟨K, hK⟩ := pathValue_explicit 5 3
  obtain ⟨φ, hS, hp, l1, l2, c1, r1, _, _, _, _, s2, s3, s4, s5, s6⟩ := five_values
  have d1 : descents 3 (word [0, 3, 2]) = 1 := by decide
  have d2 : descents 3 (word [0, 1, 2]) = 0 := by decide
  have d3 : descents 3 (word [1, 0, 3]) = 1 := by decide
  have d4 : descents 3 (word [1, 2, 3]) = 0 := by decide
  have hx : xi 5 = sin (ang 5) - 2 * ((φ - 1) ^ 2 * sin (ang 5) * (1 - φ / 2)) := by
    rw [xi, ite_eq_left (by norm_num), c1, r1]
  simp only [hK, d1, d2, d3, d4, hx, pairs, baseSum, sum_range_succ, range_zero, sum_empty, word, r1]
  norm_num [s2, s3, s4, s5, s6]
  generalize sin (ang 5) = S at *
  have q0 : S * φ ^ 2 = S * φ + S := by rw [hp]; ring
  have q3 : S * φ ^ 3 = 2 * S * φ + S := by linear_combination (S * φ + S) * hp
  have q1 := mul_lt_mul_of_pos_left l1 hS
  have q2 := mul_lt_mul_of_pos_left l2 hS
  constructor <;> nlinarith

theorem less_four : pathValue 5 4 (word [1, 0, 3, 2]) 4 4 < pathValue 5 4 (word [1, 2, 3, 4]) 4 4 := by
  obtain ⟨K, hK⟩ := pathValue_explicit 5 4
  obtain ⟨φ, hS, hp, l1, l2, c1, r1, _, _, _, _, s2, s3, s4, s5, s6⟩ := five_values
  have d1 : descents 4 (word [1, 0, 3, 2]) = 2 := by decide
  have d2 : descents 4 (word [1, 2, 3, 4]) = 0 := by decide
  have hx : xi 5 = sin (ang 5) - 2 * ((φ - 1) ^ 2 * sin (ang 5) * (1 - φ / 2)) := by
    rw [xi, ite_eq_left (by norm_num), c1, r1]
  simp only [hK, d1, d2, hx, pairs, baseSum, sum_range_succ, range_zero, sum_empty, word, r1]
  norm_num [s2, s3, s4, s5, s6]
  generalize sin (ang 5) = S at *
  have q0 : S * φ ^ 2 = S * φ + S := by rw [hp]; ring
  have q3 : S * φ ^ 3 = 2 * S * φ + S := by linear_combination (S * φ + S) * hp
  have q1 := mul_lt_mul_of_pos_left l1 hS
  have q2 := mul_lt_mul_of_pos_left l2 hS
  nlinarith

theorem gain (a : ℤ) (h0 : 2 ≤ a) (h1 : a ≤ 6) : 118 ≤ lowR (a - 2) - highR (a - 1) := by
  interval_cases a <;> decide

/-- A best word is not beaten by `h₀, h₀ + 1, h₀ + 2, …` -/
theorem Top.beats (T : Top 5 m h a b) (hm : 2 ≤ m) (h4 : m ≤ 4) (l : ℤ) (g w : ℕ → ℤ) (a' b' A B : ℤ)
    (e1 : ∀ i < m, h i = g i + l) (e2 : ∀ i < m, w i = w 0 + i) (e3 : a = a' + l) (e4 : b = b' + l)
    (hA : A = w 0 + 3) (hB : w 0 + 3 ≤ B ∧ B ≤ w 0 + 4 ∧ (B - w 0 - (m - 1)) % 2 = 0)
    (hw : (w 0 + l) % 2 = 0) : pathValue 5 m w A B ≤ pathValue 5 m g a' b' := by
  rw [← pathValue_shift 5 l a' b' e1, ← pathValue_shift 5 (h := fun i => w i + l) l A B fun i _ => rfl, ← e3, ← e4]
  refine T.max _ _ _ ⟨fun i hi => ?_, fun i j hij hj => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [e2 i hi]; omega
  · rw [e2 i (by omega), e2 j hj]; omega
  · omega
  · rw [e2 (m - 1) (by omega)]; omega
  · rw [abs_le]; omega
  · rw [e2 i hi]; push_cast; omega

/-- The flag of a pair at the jump, in terms of the number of letters next to it. -/
theorem flag (P : Prop) [Decidable P] (u : ℕ → ℕ) (z : ℤ) (n : ℕ) (h1 : 0 < n → 0 < u z.toNat)
    (h2 : 0 < n → z % 2 = 0 ∧ 0 ≤ z ∧ z ≤ 4) (h3 : P ↔ 0 < n ∧ z = 0) : ∃ p : ℕ, (if P then 1 else 0 : ℕ) = p ∧ p < 2 ∧
      (p = 1 → 0 < u 0) ∧ (p = 0 → n = 0 ∨ 0 < u 2 + u 4) := by
  split_ifs with c
  · obtain ⟨c1, c2⟩ := h3.mp c
    exact ⟨1, rfl, by omega, fun _ => by simpa [c2] using h1 c1, by omega⟩
  · refine ⟨0, rfl, by omega, by omega, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos n with e | hn
    · exact Or.inl e
    · have q := h2 hn
      have r := h1 hn
      have : z ≠ 0 := fun e => c (h3.mpr ⟨hn, e⟩)
      rcases (by omega : z.toNat = 2 ∨ z.toNat = 4) with e | e <;> rw [e] at r <;> omega

/-- The numbers of letters around a jump of 3. -/
theorem Top.counts (T : Top 5 m h a b) {i : ℕ} (hi : i + 1 < m) (hG : h (i + 1) = h i + 3) : ∃ (u v : ℕ → ℕ) (p q A B : ℕ),
    a = h i + A ∧ b = h i + B ∧ p < 2 ∧ q < 2 ∧ A < 7 ∧ B < 7 ∧ Half (u 0) (u 1) (u 2) (u 3) (u 4) p ∧
    Half (v 0) (v 1) (v 2) (v 3) (v 4) q ∧
    Feet (u 0 + u 1 + u 2 + u 3 + u 4) (v 0 + v 1 + v 2 + v 3 + v 4) (u 4) (v 4) A B ∧
    Stay (u 0) (u 1) (u 2) (u 3) (u 4) p (v 0) (v 1) (v 2) (v 3) (v 4) q A B ∧ i = u 0 + u 1 + u 2 + u 3 + u 4 ∧
    m - (i + 2) = v 0 + v 1 + v 2 + v 3 + v 4 ∧ (∀ d : ℕ, 0 < u d → ∃ j < i, h i + 1 - h j = d) ∧
    (∀ d : ℕ, 0 < v d → ∃ j, i + 2 ≤ j ∧ j < m ∧ h j - h i - 2 = d) := by
  have s1 := T.adm.sorted
  have w1 := T.width
  have wd := T.adm.word
  have hb : ∀ j ∈ range i, 0 ≤ h i + 1 - h j ∧ h i + 1 - h j ≤ 4 := fun j hj => by
    have hj := mem_range.mp hj
    have := s1 j i hj (by omega); have := w1 (i + 1) j hi (by omega); push_cast at this; omega
  have ha : ∀ j ∈ Ico (i + 2) m, 0 ≤ h j - h i - 2 ∧ h j - h i - 2 ≤ 4 := fun j hj => by
    have hj := mem_Ico.mp hj
    have := s1 (i + 1) j (by omega) hj.2; have := w1 j i hj.2 (by omega); push_cast at this; omega
  obtain ⟨u, uF, uP, uM⟩ := tally (range i) (fun j => h i + 1 - h j) hb
  obtain ⟨v, vF, vP, vM⟩ := tally (Ico (i + 2) m) (fun j => h j - h i - 2) ha
  have hl := wd i (by omega)
  obtain ⟨p, hp, hp2, hp1, hp0⟩ := flag (0 < i ∧ h i = h (i - 1) - 1) u (h i + 1 - h (i - 1)) i
    (fun h => uM (i - 1) (mem_range.mpr (by omega)))
    (fun h => by have := wd (i - 1) (by omega); exact ⟨by omega, hb (i - 1) (mem_range.mpr (by omega))⟩)
    (and_congr_right fun _ => by omega)
  obtain ⟨q, hq, hq2, hq1, hq0⟩ := flag (i + 2 < m ∧ h (i + 2) = h (i + 1) - 1) v (h (i + 2) - h i - 2) (m - (i + 2))
    (fun h => vM (i + 2) (mem_Ico.mpr (by omega)))
    (fun h => by have := wd (i + 2) (by omega); exact ⟨by push_cast at this; omega, ha (i + 2) (mem_Ico.mpr (by omega))⟩)
    (and_congr (by omega) (by omega))
  have uc := uF fun _ => 1
  have vc := vF fun _ => 1
  simp only [sum_const, card_range, Nat.card_Ico, mul_one, nsmul_eq_mul] at uc vc
  have ui : i = u 0 + u 1 + u 2 + u 3 + u 4 := by omega
  have vi : m - (i + 2) = v 0 + v 1 + v 2 + v 3 + v 4 := by omega
  have ux := uF chi
  have vx := vF chi
  rw [chi_sum _ i (i + 1) fun j hj => by have := wd j (by omega); omega] at ux
  rw [sum_Ico_eq_sum_range, chi_sum _ _ 0 fun j hj => by
    have := wd (i + 2 + j) (by omega); push_cast at this ⊢; omega] at vx
  have hpar : (u 0 + u 2 + u 4 = u 1 + u 3 ∨ u 0 + u 2 + u 4 = u 1 + u 3 + 1) := by
    clear uF vF uP vP uM vM; simp [chi] at ux; split_ifs at ux <;> omega
  have hpar' : (v 0 + v 2 + v 4 = v 1 + v 3 ∨ v 0 + v 2 + v 4 = v 1 + v 3 + 1) := by
    clear uF vF uP vP uM vM; simp [chi] at vx; split_ifs at vx <;> omega
  have fu : 0 < u 4 → a ≤ h i + 3 ∧ b ≤ h i + 3 := fun h => by
    obtain ⟨j, hj, e⟩ := uP 4 h
    have := T.window j (by have := mem_range.mp hj; omega); push_cast at this e; omega
  have fv : 0 < v 4 → h i + 5 ≤ a ∧ h i + 5 ≤ b := fun h => by
    obtain ⟨j, hj, e⟩ := vP 4 h
    have := T.window j (mem_Ico.mp hj).2; push_cast at e; omega
  obtain ⟨E1, E2⟩ := T.integers hi hG
  rw [uF fun d => lowC (d + 0), vF fun d => highC (d + 1), hp] at E1
  rw [uF fun d => highC (d + 1), vF fun d => lowC (d + 0), hq] at E2
  have a1 := T.window (i + 1) hi
  have a2 := T.window i (by omega)
  have h0 := wd 0 (by omega)
  have hm1 := wd (m - 1) (by omega)
  have b1 := T.adm.first
  have b2 := T.adm.last
  have b3 := abs_le.mp T.adm.base
  push_cast at a2
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - h i by omega)
  obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - h i by omega)
  rw [hA, hB] at E1 E2
  clear uF vF uM vM T s1 w1 wd hb ha uc vc ux vx
  refine ⟨u, v, p, q, A, B, by omega, by omega, hp2, hq2, by omega, by omega, ⟨hpar, hp1, fun e => by have := hp0 e; omega⟩,
    ⟨hpar', hq1, fun e => by have := hq0 e; omega⟩, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩, ⟨E1, E2⟩, ui, vi, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨j, hj, e⟩ := uP d hd
    exact ⟨j, mem_range.mp hj, e⟩
  · obtain ⟨j, hj, e⟩ := vP d hd
    exact ⟨j, (mem_Ico.mp hj).1, (mem_Ico.mp hj).2, e⟩

theorem left_of_counts (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q A B : ℕ) (hp : p < 2) (hq : q < 2) (hA : A < 7) (hB : B < 7)
    (h1 : Half u0 u1 u2 u3 u4 p) (h2 : Half v0 v1 v2 v3 v4 q)
    (h3 : Feet (u0 + u1 + u2 + u3 + u4) (v0 + v1 + v2 + v3 + v4) u4 v4 A B)
    (h4 : Stay u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q A B) : Left (u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4) u0 v0 A B := by
  have g1 := gain A (by have := h3.1; omega) (by omega)
  have g2 := gain B (by have := h3.2.1; omega) (by omega)
  have cost : 190 * (u0 + u4 + v0 + v4) + 499 * (u1 + u3 + v1 + v3) + 618 * (u2 + v2) ≤ 1240 := by
    have := h4.1; have := h4.2; omega
  have p1 := h1.1
  have p2 := h2.1
  exact five_check p hp u0 (by omega) u1 (by omega) u2 (by omega) u3 (by omega) u4 (by omega) h1 q hq
    v0 (by omega) v1 (by omega) v2 (by omega) v3 (by omega) v4 (by omega) h2 cost A hA B hB h3 h4

theorem Top.no_three (T : Top 5 m h a b) {i : ℕ} (hi : i + 1 < m) (hG : h (i + 1) = h i + 3) : False := by
  obtain ⟨u, v, p, q, A, B, ha, hb, hp, hq, hA, hB, h1, h2, h3, h4, ui, vi, uP, vP⟩ := T.counts hi hG
  obtain ⟨w0, res⟩ := left_of_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hA hB h1 h2 h3 h4
  clear h1 h2 h3 h4
  have hl := T.adm.word i (by omega)
  simp only [Prod.mk.injEq] at res
  rcases res with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 2 := by omega
    norm_num at hG
    exact less_two.1.not_ge (T.beats (by omega) (by omega) (h 0) _ _ _ _ _ _ (fun j hj => by interval_cases j <;> simp [word] <;> omega)
      (fun j hj => by interval_cases j <;> simp [word]) (by push_cast at ha; omega) (by push_cast at hb; omega)
      (by simp [word]) (by simp [word]) (by simp [word]; omega))
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 2 := by omega
    norm_num at hG
    exact less_two.2.not_ge (T.beats (by omega) (by omega) (h 0) _ _ _ _ _ _ (fun j hj => by interval_cases j <;> simp [word] <;> omega)
      (fun j hj => by interval_cases j <;> simp [word]) (by push_cast at ha; omega) (by push_cast at hb; omega)
      (by simp [word]) (by simp [word]) (by simp [word]; omega))
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 3 := by omega
    norm_num at hG
    obtain ⟨l, l1, l2, f⟩ := vP 0 (by omega)
    obtain rfl : l = 2 := by omega
    norm_num at hG
    exact less_three.1.not_ge (T.beats (by omega) (by omega) (h 0) _ _ _ _ _ _ (fun j hj => by interval_cases j <;> simp [word] <;> omega)
      (fun j hj => by interval_cases j <;> simp [word]) (by push_cast at ha; omega) (by push_cast at hb; omega)
      (by simp [word]) (by simp [word]) (by simp [word]; omega))
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ m = 3 := by omega
    norm_num at hG
    obtain ⟨j, hj, e⟩ := uP 0 (by omega)
    obtain rfl : j = 0 := by omega
    norm_num at hG
    exact less_three.2.not_ge (T.beats (by omega) (by omega) (h 1) _ _ _ _ _ _ (fun j hj => by interval_cases j <;> simp [word] <;> omega)
      (fun j hj => by interval_cases j <;> simp [word]) (by push_cast at ha; omega) (by push_cast at hb; omega)
      (by simp [word]) (by simp [word]) (by simp [word]; omega))
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ m = 4 := by omega
    norm_num at hG
    obtain ⟨j, hj, e⟩ := uP 0 (by omega)
    obtain rfl : j = 0 := by omega
    obtain ⟨l, l1, l2, f⟩ := vP 0 (by omega)
    obtain rfl : l = 3 := by omega
    norm_num at hG
    exact less_four.not_ge (T.beats (by omega) (by omega) (h 1) _ _ _ _ _ _ (fun j hj => by interval_cases j <;> simp [word] <;> omega)
      (fun j hj => by interval_cases j <;> simp [word]) (by push_cast at ha; omega) (by push_cast at hb; omega)
      (by simp [word]) (by simp [word]) (by simp [word]; omega))

/-- Every up-jump of a best word is at most `(k-1)/2`. -/
theorem Top.jump {k : ℕ} (T : Top k m h a b) (hk : 5 ≤ k) (ho : Odd k) {i : ℕ} (hi : i + 1 < m) :
    2 * (h (i + 1) - h i) + 1 ≤ k := by
  rcases (by obtain ⟨n, hn⟩ := ho; omega : k = 5 ∨ 7 ≤ k) with rfl | h7
  · have w0 := T.adm.word i (by omega)
    have w1 := T.adm.word (i + 1) hi
    have wd := T.width (i + 1) i hi (by omega)
    have j3 : h (i + 1) ≠ h i + 3 := fun e => T.no_three hi e
    have j5 := T.jump_five hi
    push_cast at *
    omega
  · exact T.jump_seven h7 ho hi

end OddHulls.B
