module

public import Joined.FiniteHistoryAverage

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

theorem finite_history_average_mono {Ω H : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (x : Ω) (f g : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hfg : ∀ x, f x ≤ g x) :
    finiteHistoryAverage w f h x ≤ finiteHistoryAverage w g h x := by
  classical
  unfold finiteHistoryAverage
  dsimp only
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg y) (hw y))
    (sum_nonneg fun y _ => hw y)

private theorem history_average_nonneg {Ω H : Type*} [Fintype Ω]
    (a f : Ω → ℝ) (P : Ω → H) (x : Ω)
    (ha : ∀ x, 0 ≤ a x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ finiteHistoryAverage a f P x := by
  classical
  unfold finiteHistoryAverage
  exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (ha x) (hf x)) (sum_nonneg fun x _ => ha x)

private theorem history_const_upper {Ω H : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (x : Ω) (B : ℝ) (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B) :
    finiteHistoryAverage w (fun _ => B) h x ≤ B := by
  classical
  unfold finiteHistoryAverage
  dsimp only
  rw [← sum_mul]
  let a := ∑ y ∈ univ.filter (fun y => h y = h x), w y
  change a*B/a ≤ B
  by_cases he : a = 0
  · simp [he,hB]
  · rw [mul_div_cancel_left₀ B he]

/-- Taking conditional means over the rectangle of two independent finite
histories has square-maximal cost at most sixteen, giving the factor four
for the L² norm in §24.4(2). -/
theorem finite_history_rectangle_maximal {Ω Ξ H J : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype H] [Fintype J]
    (N M : ℕ) (w : Ω → ℝ) (v : Ξ → ℝ)
    (h : ℕ → Ω → H) (g : ℕ → Ξ → J) (F : Ω → Ξ → ℝ)
    (Z₁ Z₂ : Ω → Ξ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y) (hF : ∀ x y, 0 ≤ F x y)
    (hZ₁ : ∀ x y, Z₁ x y ∈ Set.Icc 0 B) (hZ₂ : ∀ x y, Z₂ x y ∈ Set.Icc 0 B)
    (hh : ∀ i j, i ≤ j → ∀ x x', h j x = h j x' → h i x = h i x')
    (hg : ∀ i j, i ≤ j → ∀ y y', g j y = g j y' → g i y = g i y')
    (hMax₁ : ∀ t ∈ Set.Icc 0 B, ∀ x y,
      t ≤ Z₁ x y ↔ ∃ j < M, t ≤ finiteHistoryAverage v (F x) (g j) y)
    (hMax₂ : ∀ t ∈ Set.Icc 0 B, ∀ x y,
      t ≤ Z₂ x y ↔ ∃ i < N, t ≤ finiteHistoryAverage w (fun z => Z₁ z y) (h i) x)
    (hBoundF : ∀ x y, F x y ≤ B) :
    (∀ i < N, ∀ j < M, ∀ x y,
      finiteHistoryAverage w (fun z => finiteHistoryAverage v (F z) (g j) y) (h i) x ≤ Z₂ x y) ∧
    (∑ x, ∑ y, w x*v y*(Z₂ x y)^2) ≤ 16*(∑ x, ∑ y, w x*v y*(F x y)^2) := by
  classical
  have hBound₁ (j : ℕ) (hj : j < M) (x : Ω) (y : Ξ) :
      finiteHistoryAverage v (F x) (g j) y ≤ Z₁ x y := by
    apply (hMax₁ (finiteHistoryAverage v (F x) (g j) y) ⟨history_average_nonneg v (F x) (g j) y hv (hF x),?_⟩ x y).mpr ⟨j,hj,le_rfl⟩
    exact (finite_history_average_mono v (g j) y (F x) _ hv (hBoundF x)).trans
      (history_const_upper v (g j) y B hv hB)
  refine ⟨?_,?_⟩
  · intro i hi j hj x y
    refine (finite_history_average_mono w (h i) x _ _ hw (fun z => hBound₁ j hj z y)).trans ?_
    apply (hMax₂ (finiteHistoryAverage w (fun z => Z₁ z y) (h i) x) ⟨history_average_nonneg w (fun z => Z₁ z y) (h i) x hw (fun z => (hZ₁ z y).1),?_⟩ x y).mpr
      ⟨i,hi,le_rfl⟩
    exact (finite_history_average_mono w (h i) x _ _ hw (fun z => (hZ₁ z y).2)).trans
      (history_const_upper w (h i) x B hw hB)
  · have hA (y : Ξ) : (∑ x, w x*(Z₂ x y)^2) ≤ 4*(∑ x, w x*(Z₁ x y)^2) :=
      finite_history_doob_l2 N w (fun x => Z₁ x y) (fun x => Z₂ x y) h B hB hw
        (fun x => (hZ₁ x y).1) (fun x => hZ₂ x y) hh (fun t ht x => hMax₂ t ht x y)
    have hD (x : Ω) : (∑ y, v y*(Z₁ x y)^2) ≤ 4*(∑ y, v y*(F x y)^2) :=
      finite_history_doob_l2 M v (F x) (Z₁ x) g B hB hv (hF x) (hZ₁ x) hg
        (fun t ht y => hMax₁ t ht x y)
    calc
      _ = ∑ y, v y*(∑ x, w x*(Z₂ x y)^2) := by
        rw [sum_comm]
        simp only [mul_sum,mul_left_comm (v _),mul_assoc]
      _ ≤ ∑ y, v y*(4*(∑ x, w x*(Z₁ x y)^2)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hA y) (hv y)
      _ = 4*(∑ x, w x*(∑ y, v y*(Z₁ x y)^2)) := by
        simp only [mul_left_comm (v _) (4 : ℝ),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ ≤ 4*(∑ x, w x*(4*(∑ y, v y*(F x y)^2))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (hw x)) (by norm_num)
      _ = _ := by
        simp_rw [mul_left_comm (w _) (4 : ℝ),← mul_sum,← mul_assoc]
        norm_num
        simp_rw [mul_sum,mul_assoc]

/-- The prefix length is allowed to vary independently in the two
histories. This is the square-maximal estimate with the maxima
constructed from the finite observation sets. -/
theorem finite_history_rectangle_sup {Ω Ξ H J : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype H] [Fintype J]
    (N M : ℕ) (w : Ω → ℝ) (v : Ξ → ℝ)
    (h : ℕ → Ω → H) (g : ℕ → Ξ → J) (F : Ω → Ξ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hF : ∀ x y, F x y ∈ Set.Icc 0 B)
    (hh : ∀ i j, i ≤ j → ∀ x x', h j x = h j x' → h i x = h i x')
    (hg : ∀ i j, i ≤ j → ∀ y y', g j y = g j y' → g i y = g i y') :
    let K (i : ℕ) (j : ℕ) (x : Ω) (y : Ξ) :=
      finiteHistoryAverage w (fun z => finiteHistoryAverage v (F z) (g j) y) (h i) x
    (∑ x, ∑ y, w x*v y*
      ((range (N+1)).sup' (nonempty_range_add_one) fun i =>
        (range (M+1)).sup' (nonempty_range_add_one) fun j => K i j x y)^2) ≤
      16*(∑ x, ∑ y, w x*v y*(F x y)^2) := by
  classical
  intro K
  let Z₁ (x : Ω) (y : Ξ) := (range (M+1)).sup' (nonempty_range_add_one) fun j =>
    finiteHistoryAverage v (F x) (g j) y
  let Z₂ (x : Ω) (y : Ξ) := (range (N+1)).sup' (nonempty_range_add_one) fun i =>
    finiteHistoryAverage w (fun z => Z₁ z y) (h i) x
  have h₁ (x : Ω) (y : Ξ) : Z₁ x y ∈ Set.Icc 0 B := by
    refine ⟨(history_average_nonneg v (F x) (g 0) y hv (fun z => (hF x z).1)).trans
      (le_sup' (fun j => finiteHistoryAverage v (F x) (g j) y)
        (mem_range.mpr (Nat.zero_lt_succ M))),
      Finset.sup'_le nonempty_range_add_one _ fun j _ => ?_⟩
    exact (finite_history_average_mono v (g j) y _ _ hv (fun z => (hF x z).2)).trans
      (history_const_upper v (g j) y B hv hB)
  have h₂ (x : Ω) (y : Ξ) : Z₂ x y ∈ Set.Icc 0 B := by
    refine ⟨(history_average_nonneg w (fun z => Z₁ z y) (h 0) x hw (fun z => (h₁ z y).1)).trans
      (le_sup' (fun i => finiteHistoryAverage w (fun z => Z₁ z y) (h i) x)
        (mem_range.mpr (Nat.zero_lt_succ N))),
      Finset.sup'_le nonempty_range_add_one _ fun i _ => ?_⟩
    exact (finite_history_average_mono w (h i) x _ _ hw (fun z => (h₁ z y).2)).trans
      (history_const_upper w (h i) x B hw hB)
  have hMax₁ (t : ℝ) (x : Ω) (y : Ξ) : t ≤ Z₁ x y ↔
      ∃ j < M+1, t ≤ finiteHistoryAverage v (F x) (g j) y := by
    simp only [Z₁,le_sup'_iff,mem_range]
  have hMax₂ (t : ℝ) (x : Ω) (y : Ξ) : t ≤ Z₂ x y ↔
      ∃ i < N+1, t ≤ finiteHistoryAverage w (fun z => Z₁ z y) (h i) x := by
    simp only [Z₂,le_sup'_iff,mem_range]
  obtain ⟨hRect,hL2⟩ := finite_history_rectangle_maximal (N+1) (M+1) w v h g F Z₁ Z₂
    B hB hw hv (fun x y => (hF x y).1) h₁ h₂ hh hg
    (fun t _ => hMax₁ t) (fun t _ => hMax₂ t) (fun x y => (hF x y).2)
  refine le_trans ?_ hL2
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x) (hv y))
  apply pow_le_pow_left₀ _ _ 2
  · refine (history_average_nonneg w _ (h 0) x hw
      (fun z => history_average_nonneg v _ (g 0) y hv (fun z' => (hF z z').1))).trans ?_
    exact (le_sup' (fun j => K 0 j x y) (mem_range.mpr (Nat.zero_lt_succ M))).trans
      (le_sup' (fun i => (range (M+1)).sup' nonempty_range_add_one (fun j => K i j x y))
        (mem_range.mpr (Nat.zero_lt_succ N)))
  · exact Finset.sup'_le nonempty_range_add_one _ (fun i hi =>
      Finset.sup'_le nonempty_range_add_one _ (fun j hj => hRect i (mem_range.mp hi) j (mem_range.mp hj) x y))

end WindowRanks
