module

public import CancellativeFive.Weighted

@[expose] public section

/-! First-order conditions at a maximiser: every support vertex has partial
derivative `5λ`, every vertex at most `5λ`, and for a positive maximum the support weights are at most `1/5`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mixed second partial in coordinates `i` and `j`. -/
def d2poly (H : Finset (Finset V)) (x : V → ℝ) (i j : V) : ℝ :=
  ∑ E ∈ H.filter (fun E => i ∈ E ∧ j ∈ E), ∏ k ∈ (E.erase i).erase j, x k

theorem prod_shift_both {x : V → ℝ} {i j : V} {ε : ℝ} {E : Finset V} (hij : i ≠ j)
    (hi : i ∈ E) (hj : j ∈ E) :
    ∏ k ∈ E, shift x i j ε k = ∏ k ∈ E, x k + ε * ∏ k ∈ E.erase i, x k
      - ε * ∏ k ∈ E.erase j, x k - ε^2 * ∏ k ∈ (E.erase i).erase j, x k := by
  have hj' : j ∈ E.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hi' : i ∈ E.erase j := mem_erase.mpr ⟨hij, hi⟩
  have sw : (E.erase j).erase i = (E.erase i).erase j := erase_right_comm
  have split : ∀ f : V → ℝ, ∏ k ∈ E, f k = f i * (f j * ∏ k ∈ (E.erase i).erase j, f k) :=
    fun f => by rw [mul_prod_erase _ f hj', mul_prod_erase E f hi]
  have ei : ∏ k ∈ E.erase i, x k = x j * ∏ k ∈ (E.erase i).erase j, x k :=
    (mul_prod_erase _ x hj').symm
  have ej : ∏ k ∈ E.erase j, x k = x i * ∏ k ∈ (E.erase i).erase j, x k := by
    rw [← sw]; exact (mul_prod_erase _ x hi').symm
  rw [split, split x, ei, ej]
  have : ∏ k ∈ (E.erase i).erase j, shift x i j ε k = ∏ k ∈ (E.erase i).erase j, x k := by
    apply prod_congr rfl
    intro k hk
    have h1 : k ≠ j := ne_of_mem_erase hk
    have h2 : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
    simp [shift, h1, h2]
  rw [this]; simp [shift, hij.symm]; ring

/-- Quadratic expansion of a transfer between two coordinates. -/
theorem poly_shift2 (H : Finset (Finset V)) (x : V → ℝ) {i j : V} (hij : i ≠ j) (ε : ℝ) :
    poly H (shift x i j ε) = poly H x + ε * (dpoly H x i - dpoly H x j)
      - ε^2 * d2poly H x i j := by
  unfold poly dpoly d2poly
  rw [mul_sub, mul_sum, mul_sum, mul_sum, sum_filter, sum_filter, sum_filter,
    ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro E _
  by_cases hi : i ∈ E <;> by_cases hj : j ∈ E
  · rw [prod_shift_both hij hi hj]; simp [hi, hj]; ring
  · rw [prod_shift_left hij hi hj]; simp [hi, hj]
  · rw [prod_shift_right hij hi hj]; simp [hi, hj]; ring
  · rw [prod_shift_of_not_mem hi hj]; simp [hi, hj]

theorem d2_nonneg (H : Finset (Finset V)) {x : V → ℝ} (hx : ∀ k, 0 ≤ x k) (i j : V) :
    0 ≤ d2poly H x i j :=
  sum_nonneg fun E _ => prod_nonneg fun k _ => hx k

/-- Moving mass away from a positive coordinate cannot help: `∂ⱼ ≤ ∂ᵢ`. -/
theorem d_le {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMax H x) {i j : V}
    (hi : 0 < x i) : dpoly H x j ≤ dpoly H x i := by
  by_cases hij : j = i
  · rw [hij]
  by_contra h
  have h := not_le.mp h
  set g := dpoly H x j - dpoly H x i with hg
  have g0 : 0 < g := by linarith
  set c := d2poly H x j i
  have c0 : 0 ≤ c := d2_nonneg H hx.1.1 j i
  set ε := min (x i) (g/(2*(c+1))) with he
  have ε0 : 0 < ε := lt_min hi (by positivity)
  have ε1 : ε ≤ x i := min_le_left _ _
  have ε2 : ε ≤ g/(2*(c+1)) := min_le_right _ _
  have mem := shift_mem hx.1 hij (by linarith [hx.1.1 j]) ε1
  have := hx.2 _ mem
  rw [poly_shift2 H x hij] at this
  have k1 : ε * c ≤ g/2 := by
    have : ε*(2*(c+1)) ≤ g := (le_div_iff₀ (by positivity)).mp ε2
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k1 ε0.le]

/-- Euler's identity for a 5-uniform family. -/
theorem euler {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) (x : V → ℝ) :
    ∑ i, x i * dpoly H x i = 5 * poly H x := by
  unfold dpoly poly
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro E hE
  have : ∀ i, (if i ∈ E then x i * ∏ k ∈ E.erase i, x k else 0) =
      if i ∈ E then ∏ k ∈ E, x k else 0 := by
    intro i; split_ifs with h
    · exact mul_prod_erase E x h
    · rfl
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, sum_const, h5 E hE, nsmul_eq_mul]
  norm_num

theorem pos_of_supp {x : V → ℝ} (hx : x ∈ Simplex V) {i : V} (h : i ∈ supp x) : 0 < x i :=
  lt_of_le_of_ne (hx.1 i) (Ne.symm (mem_filter.mp h).2)

/-- **Stationarity.** At a maximiser every support vertex has `∂ᵢ = 5λ`, and
every vertex has `∂ⱼ ≤ 5λ`. -/
theorem stationary {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) :
    (∀ i ∈ supp x, dpoly H x i = 5 * poly H x) ∧ ∀ j, dpoly H x j ≤ 5 * poly H x := by
  have ne : (supp x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∀ i, x i = 0 := fun i => by
      by_contra hi; have : i ∈ supp x := mem_filter.mpr ⟨mem_univ _, hi⟩; simp_all
    have := hx.1.2; simp_all
  obtain ⟨i₀, hi₀⟩ := ne
  set c := dpoly H x i₀
  have eq : ∀ i ∈ supp x, dpoly H x i = c := fun i hi =>
    le_antisymm (d_le hx (pos_of_supp hx.1 hi₀)) (d_le hx (pos_of_supp hx.1 hi))
  have sum : ∑ i, x i * dpoly H x i = c := by
    calc ∑ i, x i * dpoly H x i = ∑ i, x i * c := by
          apply sum_congr rfl; intro i _
          by_cases h : i ∈ supp x
          · rw [eq i h]
          · have : x i = 0 := by simpa [supp] using h
            simp [this]
      _ = c := by rw [← sum_mul, hx.1.2, one_mul]
  have c5 : c = 5 * poly H x := by rw [← sum, euler h5]
  refine ⟨fun i hi => (eq i hi).trans c5, fun j => c5 ▸ d_le hx (pos_of_supp hx.1 hi₀)⟩

/-- The weight through a vertex is at most the total: `xᵢ ∂ᵢ ≤ λ`. -/
theorem through_le {H : Finset (Finset V)} {x : V → ℝ} (hx : ∀ k, 0 ≤ x k) (i : V) :
    x i * dpoly H x i ≤ poly H x := by
  unfold dpoly poly
  rw [mul_sum]
  calc ∑ E ∈ H.filter (i ∈ ·), x i * ∏ k ∈ E.erase i, x k
      = ∑ E ∈ H.filter (i ∈ ·), ∏ k ∈ E, x k := by
        apply sum_congr rfl; intro E hE; exact mul_prod_erase E x (mem_filter.mp hE).2
    _ ≤ ∑ E ∈ H, ∏ k ∈ E, x k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ => prod_nonneg fun k _ => hx k

/-- **Weight cap.** At a maximiser with positive value every weight is at most `1/5`. -/
theorem cap {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (hpos : 0 < poly H x) (i : V) : x i ≤ 1/5 := by
  by_cases h : i ∈ supp x
  · have a := through_le (H := H) hx.1.1 i
    rw [(stationary h5 hx).1 i h] at a
    nlinarith
  · have : x i = 0 := by simpa [supp] using h
    rw [this]; norm_num

end CancellativeFive.Weighted
