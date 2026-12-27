module
public import FangHuang.Comparison

@[expose] public section
/-! Down-compression. Replacing a family by a down-closed one of the same size does not increase
the pair sum of a nondecreasing cost. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- Closed under turning a one into a zero. -/
def DownClosed (F : Finset (Vertex n)) : Prop :=
  ∀ x ∈ F, ∀ i, x i = true → toggle i x ∈ F

theorem sum_toggle {M : Type*} [AddCommMonoid M] (i : Fin n) (g : Vertex n → M) :
    ∑ x, g (toggle i x) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (toggle_twice i)) g

theorem toggle_self (i : Fin n) (x : Vertex n) : toggle i x i = !(x i) := by simp [toggle]

theorem dist_toggle_same {i : Fin n} {x y : Vertex n} (h : x i = y i) :
    hammingDist (toggle i x) y = hammingDist x y + 1 := by
  have he : univ.filter (fun j => toggle i x j ≠ y j) =
      insert i (univ.filter (fun j => x j ≠ y j)) := by
    ext j
    rw [mem_filter, mem_insert, mem_filter]
    by_cases hj : j = i
    · subst hj; simp [toggle, h]
    · simp [toggle, hj]
  unfold hammingDist
  rw [he, card_insert_of_notMem (by simp [h])]

theorem dist_toggle_diff {i : Fin n} {x y : Vertex n} (h : x i ≠ y i) :
    hammingDist x y = hammingDist (toggle i x) y + 1 := by
  have := dist_toggle_same (i := i) (x := toggle i x) (y := y) (by
    rw [toggle_self]; cases hx : x i <;> cases hy : y i <;> simp_all)
  rwa [toggle_twice] at this

theorem dist_toggle_both (i : Fin n) (x y : Vertex n) :
    hammingDist (toggle i x) (toggle i y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext j
  rw [mem_filter, mem_filter]
  by_cases hj : j = i <;> simp [toggle, hj]

theorem dist_toggle_swap (i : Fin n) (x y : Vertex n) :
    hammingDist x (toggle i y) = hammingDist (toggle i x) y := by
  rw [← dist_toggle_both i x, toggle_twice]

theorem dist_le (x y : Vertex n) : hammingDist x y ≤ n := by
  simpa [hammingDist] using card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i)

/-- One compression step in coordinate `i`. -/
def compress (i : Fin n) (F : Finset (Vertex n)) : Finset (Vertex n) :=
  univ.filter fun x => if x i = false then x ∈ F ∨ toggle i x ∈ F else x ∈ F ∧ toggle i x ∈ F

theorem mem_compress (i : Fin n) (F : Finset (Vertex n)) (x : Vertex n) :
    x ∈ compress i F ↔ if x i = false then x ∈ F ∨ toggle i x ∈ F else x ∈ F ∧ toggle i x ∈ F := by
  simp [compress]

/-- Sums over a compressed family, paired along the coordinate. -/
theorem sum_mem_pair {M : Type*} [AddCommMonoid M] (i : Fin n) (F : Finset (Vertex n))
    (g : Vertex n → M) :
    (∑ x ∈ F, g x) + ∑ x ∈ F, g x =
      ∑ x, ((if x ∈ F then g x else 0) +
        if toggle i x ∈ F then g (toggle i x) else 0) := by
  rw [sum_add_distrib, sum_toggle i (fun x => if x ∈ F then g x else 0)]
  simp

theorem compress_card (i : Fin n) (F : Finset (Vertex n)) : (compress i F).card = F.card := by
  have h (G : Finset (Vertex n)) := sum_mem_pair i G (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have : (compress i F).card + (compress i F).card = F.card + F.card := by
    rw [h, h]
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_compress, toggle_self, toggle_twice]
    cases x i <;> by_cases h1 : x ∈ F <;> by_cases h2 : toggle i x ∈ F <;> simp [h1, h2]
  omega

theorem compress_weight (i : Fin n) (F : Finset (Vertex n)) {z : Vertex n} (hz : z ∈ F)
    (hi : z i = true) (hn : toggle i z ∉ F) :
    ∑ x ∈ compress i F, wt x < ∑ x ∈ F, wt x := by
  have h : (∑ x ∈ compress i F, wt x) + ∑ x ∈ compress i F, wt x <
      (∑ x ∈ F, wt x) + ∑ x ∈ F, wt x := by
    rw [sum_mem_pair i, sum_mem_pair i]
    have key (x : Vertex n) (hx : x i = false) := wt_toggle hx
    have key2 (x : Vertex n) (hx : x i = true) : wt x = wt (toggle i x) + 1 := by
      have := wt_toggle (i := i) (x := toggle i x) (by simp [toggle_self, hx])
      rwa [toggle_twice] at this
    apply sum_lt_sum
    · intro x _
      simp only [mem_compress, toggle_self, toggle_twice]
      cases hx : x i
      · have := key x hx
        by_cases h1 : x ∈ F <;> by_cases h2 : toggle i x ∈ F <;> simp [h1, h2]; omega
      · have := key2 x hx
        by_cases h1 : x ∈ F <;> by_cases h2 : toggle i x ∈ F <;> simp [h1, h2]; omega
    · refine ⟨z, mem_univ _, ?_⟩
      have := key2 z hi
      simp [mem_compress, toggle_self, toggle_twice, hi, hz, hn]
      omega
  omega

theorem cost_indicator (a : ℕ → ℝ) (F : Finset (Vertex n)) :
    cost a F = ∑ x, ∑ y, (if x ∈ F then (1 : ℝ) else 0) * (if y ∈ F then 1 else 0) *
      a (hammingDist x y) := by
  unfold cost
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ F)]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := univ.filter _), add_zero]
  · refine sum_congr rfl fun x hx => ?_
    simp [hx]
  · intro x hx
    simp [(mem_filter.mp hx).2]

theorem cost_four (i : Fin n) (a : ℕ → ℝ) (F : Finset (Vertex n)) :
    4 * cost a F = ∑ x : Vertex n, ∑ y : Vertex n,
      (((if x ∈ F then (1 : ℝ) else 0) * (if y ∈ F then 1 else 0) +
        (if toggle i x ∈ F then (1 : ℝ) else 0) * (if toggle i y ∈ F then 1 else 0)) *
          a (hammingDist x y) +
      ((if toggle i x ∈ F then (1 : ℝ) else 0) * (if y ∈ F then 1 else 0) +
        (if x ∈ F then (1 : ℝ) else 0) * (if toggle i y ∈ F then 1 else 0)) *
          a (hammingDist (toggle i x) y)) := by
  let G : Vertex n → Vertex n → ℝ := fun x y =>
    (if x ∈ F then (1 : ℝ) else 0) * (if y ∈ F then 1 else 0) * a (hammingDist x y)
  have h0 : cost a F = ∑ x, ∑ y, G x y := cost_indicator a F
  have h1 : cost a F = ∑ x, ∑ y, G (toggle i x) y := by
    rw [h0, sum_toggle i (fun x => ∑ y, G x y)]
  have h2 : cost a F = ∑ x, ∑ y, G x (toggle i y) := by
    rw [h0]; exact sum_congr rfl fun x _ => (sum_toggle i (G x)).symm
  have h3 : cost a F = ∑ x, ∑ y, G (toggle i x) (toggle i y) := by
    rw [h2, sum_toggle i (fun x => ∑ y, G x (toggle i y))]
  have : 4 * cost a F = (∑ x, ∑ y, G x y) + (∑ x, ∑ y, G (toggle i x) (toggle i y)) +
      ((∑ x, ∑ y, G (toggle i x) y) + ∑ x, ∑ y, G x (toggle i y)) := by
    rw [← h0, ← h1, ← h2, ← h3]; ring
  rw [this]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [G, dist_toggle_swap, toggle_twice]
  ring

theorem compress_cost (i : Fin n) (a : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (F : Finset (Vertex n)) : cost a (compress i F) ≤ cost a F := by
  suffices h : 4 * cost a (compress i F) ≤ 4 * cost a F by linarith
  rw [cost_four i, cost_four i]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp only [mem_compress, toggle_self, toggle_twice]
  have hd : (x i = y i ∧ a (hammingDist x y) ≤ a (hammingDist (toggle i x) y)) ∨
      (x i ≠ y i ∧ a (hammingDist (toggle i x) y) ≤ a (hammingDist x y)) := by
    by_cases h : x i = y i
    · exact Or.inl ⟨h, hm _ _ (by rw [dist_toggle_same h]; omega) (dist_le _ _)⟩
    · exact Or.inr ⟨h, hm _ _ (by rw [dist_toggle_diff h]; omega) (dist_le _ _)⟩
  generalize a (hammingDist x y) = u at *
  generalize a (hammingDist (toggle i x) y) = v at *
  by_cases h1 : x ∈ F <;> by_cases h2 : toggle i x ∈ F <;> by_cases h3 : y ∈ F <;>
    by_cases h4 : toggle i y ∈ F <;> cases hx : x i <;> cases hy : y i <;>
    simp [h1, h2, h3, h4, hx, hy] at hd ⊢ <;> linarith

/-- Every family can be replaced by a down-closed one of the same size and no larger cost. -/
theorem exists_downClosed (a : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (F : Finset (Vertex n)) :
    ∃ G : Finset (Vertex n), G.card = F.card ∧ cost a G ≤ cost a F ∧ DownClosed G := by
  induction hw : ∑ x ∈ F, wt x using Nat.strong_induction_on generalizing F with
  | _ w ih =>
    by_cases hF : DownClosed F
    · exact ⟨F, rfl, le_rfl, hF⟩
    · unfold DownClosed at hF
      push Not at hF
      obtain ⟨z, hz, i, hi, hn⟩ := hF
      obtain ⟨G, h1, h2, h3⟩ := ih _ (hw ▸ compress_weight i F hz hi hn) (compress i F) rfl
      exact ⟨G, h1.trans (compress_card i F), h2.trans (compress_cost i a hm F), h3⟩

end FangHuang
