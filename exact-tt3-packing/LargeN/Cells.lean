module

public import LargeN.Interfaces

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace LargeN

/-- Fractional matchings of prescribed weight in a triangle. -/
lemma cells_tri {a b c w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 2 * w ≤ a + b + c)
    (h1 : w ≤ a + b) (h2 : w ≤ b + c) (h3 : w ≤ a + c) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ a ∧ z + x ≤ b ∧ x + y ≤ c ∧ x + y + z = w := by
  rcases le_total a w with p | p <;> rcases le_total b w with q | q
  · exact ⟨w - a, w - b, a + b - w, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by ring⟩
  · exact ⟨w - a, 0, a, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by ring⟩
  · exact ⟨0, w - b, b, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by ring⟩
  · exact ⟨0, 0, w, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by ring⟩

/-- The weight of a best fractional matching in a triangle. -/
def cellsT (a b c : ℝ) : ℝ := min ((a + b + c) / 2) (min (a + b) (min (b + c) (a + c)))

/-- Weight reached with a transfer `t` along the rung `p0 m0` of the prism. -/
lemma cells_weight {p0 p1 p2 m0 m1 m2 N s e : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hN : p0 + p1 + p2 + m0 + m1 + m2 = N)
    (hs : 0 ≤ s) (hs' : s ≤ N / 100) (he : 0 ≤ e) (he' : e ≤ N / 10)
    (a1 : N / 3 - s ≤ p0 + m1) (a2 : p0 + m1 ≤ N / 3 + s)
    (b1 : N / 3 - s ≤ p1 + m2) (b2 : p1 + m2 ≤ N / 3 + s)
    (c1 : N / 3 - s ≤ p2 + m0) (c2 : p2 + m0 ≤ N / 3 + s)
    (e0 : e ≤ p0 + m0) (e1 : e ≤ p1 + m1) (e2 : e ≤ p2 + m2) (hf : p1 + p2 ≤ p0) :
    ∃ t, 0 ≤ t ∧ t ≤ p0 ∧ t ≤ m0 ∧
      N / 3 + e - s ≤ t + cellsT (p0 - t) p1 p2 + cellsT (m0 - t) m1 m2 := by
  have key : ∀ t, (∀ u ∈ [(p0 - t + p1 + p2) / 2, p0 - t + p1, p1 + p2, p0 - t + p2],
      ∀ v ∈ [(m0 - t + m1 + m2) / 2, m0 - t + m1, m1 + m2, m0 - t + m2],
      N / 3 + e - s ≤ t + u + v) →
      N / 3 + e - s ≤ t + cellsT (p0 - t) p1 p2 + cellsT (m0 - t) m1 m2 := by
    intro t h
    refine h _ ?_ _ ?_
    all_goals
      unfold cellsT
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases min_choice ((_ : ℝ) / 2) (min _ (min _ _)) with h | h <;> rw [h]
      · exact Or.inl rfl
      rcases min_choice (_ : ℝ) (min _ _) with h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      rcases min_choice (_ : ℝ) _ with h | h <;> rw [h]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rcases le_total m0 (p0 - p1 - p2) with h | h
  · refine ⟨m0, hm0, by linarith, le_rfl, key _ ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  rcases le_total (m0 - m1 - m2) (p0 - p1 - p2) with h' | h'
  · refine ⟨p0 - p1 - p2, by linarith, by linarith, h, key _ ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  rcases le_total (m0 - m1 - m2) p0 with h2 | h2
  · refine ⟨m0 - m1 - m2, by linarith, h2, by linarith, key _ ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨p0, hp0, le_rfl, by linarith, key _ ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma cells_T {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ a ∧ z + x ≤ b ∧ x + y ≤ c ∧
      x + y + z = cellsT a b c := by
  refine cells_tri ?_ ha hb hc ?_ ?_ ?_ ?_
  · unfold cellsT; positivity
  · have : cellsT a b c ≤ _ := min_le_left _ _
    linarith
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- A fractional matching of weight `W` in the prism with triangles `p`, `m` and rungs `p i, m i`. -/
def Prism (p0 p1 p2 m0 m1 m2 W : ℝ) : Prop :=
  ∃ a0 a1 a2 b0 b1 b2 r0 r1 r2 : ℝ, (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2) ∧ (0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2) ∧
    (0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ r2) ∧
    (a1 + a2 + r0 ≤ p0 ∧ a2 + a0 + r1 ≤ p1 ∧ a0 + a1 + r2 ≤ p2) ∧
    (b1 + b2 + r0 ≤ m0 ∧ b2 + b0 + r1 ≤ m1 ∧ b0 + b1 + r2 ≤ m2) ∧
    W ≤ a0 + a1 + a2 + (b0 + b1 + b2) + (r0 + r1 + r2)

lemma Prism.rot {p0 p1 p2 m0 m1 m2 W : ℝ} (h : Prism p0 p1 p2 m0 m1 m2 W) :
    Prism p2 p0 p1 m2 m0 m1 W := by
  obtain ⟨a0, a1, a2, b0, b1, b2, r0, r1, r2, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩,
    ⟨k1, k2, k3⟩, ⟨k4, k5, k6⟩, k⟩ := h
  exact ⟨a2, a0, a1, b2, b0, b1, r2, r0, r1, ⟨h3, h1, h2⟩, ⟨h6, h4, h5⟩, ⟨h9, h7, h8⟩,
    ⟨k3, k1, k2⟩, ⟨k6, k4, k5⟩, by linarith⟩

lemma Prism.swap {p0 p1 p2 m0 m1 m2 W : ℝ} (h : Prism m0 m2 m1 p0 p2 p1 W) :
    Prism p0 p1 p2 m0 m1 m2 W := by
  obtain ⟨a0, a1, a2, b0, b1, b2, r0, r1, r2, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩,
    ⟨k1, k2, k3⟩, ⟨k4, k5, k6⟩, k⟩ := h
  exact ⟨b0, b2, b1, a0, a2, a1, r0, r2, r1, ⟨h4, h6, h5⟩, ⟨h1, h3, h2⟩, ⟨h7, h9, h8⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, by linarith⟩

/-- The prism when `p0` is at least the sum of the other two. -/
lemma cells_fail {p0 p1 p2 m0 m1 m2 N s e : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hN : p0 + p1 + p2 + m0 + m1 + m2 = N)
    (hs : 0 ≤ s) (hs' : s ≤ N / 100) (he : 0 ≤ e) (he' : e ≤ N / 10)
    (a1 : N / 3 - s ≤ p0 + m1) (a2 : p0 + m1 ≤ N / 3 + s)
    (b1 : N / 3 - s ≤ p1 + m2) (b2 : p1 + m2 ≤ N / 3 + s)
    (c1 : N / 3 - s ≤ p2 + m0) (c2 : p2 + m0 ≤ N / 3 + s)
    (e0 : e ≤ p0 + m0) (e1 : e ≤ p1 + m1) (e2 : e ≤ p2 + m2) (hf : p1 + p2 ≤ p0) :
    Prism p0 p1 p2 m0 m1 m2 (N / 3 + e - s) := by
  obtain ⟨t, t0, t1, t2, ht⟩ := cells_weight hp0 hp1 hp2 hm0 hm1 hm2 hN hs hs' he he' a1 a2 b1 b2
    c1 c2 e0 e1 e2 hf
  obtain ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := cells_T (sub_nonneg.2 t1) hp1 hp2
  obtain ⟨x', y', z', k1, k2, k3, k4, k5, k6, k7⟩ := cells_T (sub_nonneg.2 t2) hm1 hm2
  exact ⟨x, y, z, x', y', z', t, 0, 0, ⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩, ⟨t0, le_rfl, le_rfl⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, by linarith⟩

lemma cells_prism {p0 p1 p2 m0 m1 m2 N s e : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hN : p0 + p1 + p2 + m0 + m1 + m2 = N)
    (hs : 0 ≤ s) (hs' : s ≤ N / 100) (he : 0 ≤ e) (he' : e ≤ N / 10)
    (a1 : N / 3 - s ≤ p0 + m1) (a2 : p0 + m1 ≤ N / 3 + s)
    (b1 : N / 3 - s ≤ p1 + m2) (b2 : p1 + m2 ≤ N / 3 + s)
    (c1 : N / 3 - s ≤ p2 + m0) (c2 : p2 + m0 ≤ N / 3 + s)
    (e0 : e ≤ p0 + m0) (e1 : e ≤ p1 + m1) (e2 : e ≤ p2 + m2) :
    Prism p0 p1 p2 m0 m1 m2 (N / 3 + e - s) := by
  by_cases f0 : p1 + p2 ≤ p0
  · apply cells_fail <;> linarith
  by_cases f1 : p2 + p0 ≤ p1
  · apply Prism.rot; apply cells_fail <;> linarith
  by_cases f2 : p0 + p1 ≤ p2
  · apply Prism.rot; apply Prism.rot; apply cells_fail <;> linarith
  by_cases g0 : m2 + m1 ≤ m0
  · apply Prism.swap; apply cells_fail <;> linarith
  by_cases g1 : m0 + m2 ≤ m1
  · apply Prism.rot; apply Prism.swap; apply cells_fail <;> linarith
  by_cases g2 : m1 + m0 ≤ m2
  · apply Prism.rot; apply Prism.rot; apply Prism.swap; apply cells_fail <;> linarith
  push Not at f0 f1 f2 g0 g1 g2
  exact ⟨(p1 + p2 - p0) / 2, (p2 + p0 - p1) / 2, (p0 + p1 - p2) / 2, (m1 + m2 - m0) / 2,
    (m2 + m0 - m1) / 2, (m0 + m1 - m2) / 2, 0, 0, 0,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨le_rfl, le_rfl, le_rfl⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, by linarith⟩

/-- The weights on pairs of cells; `r i` belongs to `(A_i⁺, A_{i-1}⁻)`. -/
def cellsF (a b r : Fin 3 → ℝ) : Fin 3 × Bool → Fin 3 × Bool → ℝ
  | (i, true), (j, true) => if i = j then 0 else a (-(i + j))
  | (i, false), (j, false) => if i = j then 0 else b (-(i + j))
  | (i, true), (j, false) => if i = j + 1 then r i else 0
  | (i, false), (j, true) => if j = i + 1 then r j else 0

lemma fin3 : (-1 : Fin 3) = 2 ∧ (-2 : Fin 3) = 1 ∧ (1 + 1 : Fin 3) = 2 ∧ (2 + 1 : Fin 3) = 0 ∧
    (1 + 2 : Fin 3) = 0 ∧ (2 + 2 : Fin 3) = 1 := by decide

/-- Lemma 7.1. -/
theorem cells : CellsStmt := by
  intro P M N s e hP hM hN hs hs' he he' hA hE
  simp only [Fin.sum_univ_three] at hN
  have A0 := abs_le.1 (hA 0)
  have A1 := abs_le.1 (hA 1)
  have A2 := abs_le.1 (hA 2)
  have E0 : e ≤ M 1 + P 2 := hE 0
  have E1 : e ≤ M 2 + P 0 := hE 1
  have E2 : e ≤ M 0 + P 1 := hE 2
  obtain ⟨a0, a1, a2, b0, b1, b2, r0, r1, r2, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩,
    ⟨k1, k2, k3⟩, ⟨k4, k5, k6⟩, k⟩ :=
    cells_prism (hP 0) (hP 1) (hP 2) (hM 2) (hM 0) (hM 1) (N := N) (s := s) (e := e)
      (by linarith) hs hs' he he' (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨cellsF ![a0, a1, a2] ![b1, b2, b0] ![r0, r1, r2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> fin_cases i <;> fin_cases j <;> simp [cellsF] <;> assumption
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp [cellsF, eq_comm, add_comm]
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> obtain rfl : i = j := h <;> simp [cellsF]
  · intro i; fin_cases i <;> simp [cellsF]
  · intro i; fin_cases i <;>
      simp [cellsF, Fintype.sum_prod_type, Fin.sum_univ_three, fin3] <;> linarith
  · intro i; fin_cases i <;>
      simp [cellsF, Fintype.sum_prod_type, Fin.sum_univ_three, fin3] <;> linarith
  · simp [cellsF, Fintype.sum_prod_type, Fin.sum_univ_three, fin3]
    linarith

end LargeN
