module

public import BalanWang.Sigma

@[expose] public section

/-!
# From points in the unit square to an `n × (n+3)` matrix

Given `N = n + 3` points `p_i` of the unit square with all triangles of area at least `a > 0`,
the rows of `F` are orthonormal vectors in the kernel of the `3 × N` matrix with columns
`(1, x_i, y_i)`. Every `n × n` column submatrix of `F` has least singular value at least
`a / √(8N)`.
-/

open scoped InnerProductSpace

namespace BalanWang

/-- Twice the signed area of a triangle. -/
def det3 (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def InSquare (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

theorem abs_det3_le_two {p q r : ℝ × ℝ} (hp : InSquare p) (hq : InSquare q) (hr : InSquare r) :
    |det3 p q r| ≤ 2 := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  obtain ⟨c1, c2, c3, c4⟩ := hr
  have h : ∀ {s t : ℝ}, |s| ≤ 1 → |t| ≤ 1 → |s * t| ≤ 1 := fun hs ht => by
    rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) ht
  have h₁ := h (s := q.1 - p.1) (t := r.2 - p.2)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h₂ := h (s := q.2 - p.2) (t := r.1 - p.1)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  exact (abs_sub _ _).trans (by linarith)

theorem sq_combo_le {t₁ t₂ t₃ m₁ m₂ m₃ R : ℝ} (h₁ : t₁ ^ 2 ≤ R) (h₂ : t₂ ^ 2 ≤ R)
    (h₃ : t₃ ^ 2 ≤ R) (k₁ : m₁ ^ 2 ≤ 1) (k₂ : m₂ ^ 2 ≤ 1) (k₃ : m₃ ^ 2 ≤ 1) :
    (t₁ * m₁ + t₂ * m₂ + t₃ * m₃) ^ 2 ≤ 9 * R := by
  have hR : 0 ≤ R := (sq_nonneg _).trans h₁
  have e₁ : (t₁ * m₁) ^ 2 ≤ R := by
    rw [mul_pow]; nlinarith [mul_le_mul h₁ k₁ (sq_nonneg _) hR]
  have e₂ : (t₂ * m₂) ^ 2 ≤ R := by
    rw [mul_pow]; nlinarith [mul_le_mul h₂ k₂ (sq_nonneg _) hR]
  have e₃ : (t₃ * m₃) ^ 2 ≤ R := by
    rw [mul_pow]; nlinarith [mul_le_mul h₃ k₃ (sq_nonneg _) hR]
  nlinarith [sq_nonneg (t₁ * m₁ - t₂ * m₂), sq_nonneg (t₁ * m₁ - t₃ * m₃),
    sq_nonneg (t₂ * m₂ - t₃ * m₃)]

/-- One coordinate of a `3 × 3` linear system, by Cramer's rule. -/
theorem cramer_sq_le {p q r : ℝ × ℝ} (hp : InSquare p) (hq : InSquare q) (hr : InSquare r)
    {u v w t₁ t₂ t₃ R : ℝ} (e₁ : u + v + w = t₁) (e₂ : p.1 * u + q.1 * v + r.1 * w = t₂)
    (e₃ : p.2 * u + q.2 * v + r.2 * w = t₃) (h₁ : t₁ ^ 2 ≤ R) (h₂ : t₂ ^ 2 ≤ R)
    (h₃ : t₃ ^ 2 ≤ R) : det3 p q r ^ 2 * u ^ 2 ≤ 9 * R := by
  obtain ⟨-, -, -, -⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  obtain ⟨c1, c2, c3, c4⟩ := hr
  have key : det3 p q r * u =
      t₁ * (q.1 * r.2 - q.2 * r.1) + t₂ * (q.2 - r.2) + t₃ * (r.1 - q.1) := by
    subst e₁ e₂ e₃; unfold det3; ring
  rw [← mul_pow, key]
  refine sq_combo_le h₁ h₂ h₃ ?_ ?_ ?_ <;> rw [sq_le_one_iff_abs_le_one, abs_le]
  · constructor <;> nlinarith [mul_nonneg b1 c3, mul_nonneg b3 c1,
      mul_nonneg b1 (sub_nonneg.2 c4), mul_nonneg b3 (sub_nonneg.2 c2)]
  · constructor <;> linarith
  · constructor <;> linarith

theorem sq_sum_mul_le {ι : Type*} (S : Finset ι) (c y : ι → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    (∑ i ∈ S, c i * y i) ^ 2 ≤ S.card * ∑ i ∈ S, y i ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq S c y).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc ∑ i ∈ S, c i ^ 2 ≤ ∑ _i ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ (hc i).1 (hc i).2
    _ = S.card := by simp

/-- The quantitative core. If `y` is orthogonal to the all-ones vector and to both
coordinate vectors of the points, then
the part of `y` on any set `S` missing exactly three indices controls all of `y`. -/
theorem core_bound {N : ℕ} (p : Fin N → ℝ × ℝ) (hp : ∀ i, InSquare (p i)) {a : ℝ} (ha : 0 < a)
    (harea : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → a ≤ |det3 (p i) (p j) (p l)| / 2)
    (y : Fin N → ℝ) (h₁ : ∑ i, y i = 0) (h₂ : ∑ i, (p i).1 * y i = 0)
    (h₃ : ∑ i, (p i).2 * y i = 0) (S : Finset (Fin N)) (hS : Sᶜ.card = 3) :
    a ^ 2 * ∑ i, y i ^ 2 ≤ 8 * N * ∑ i ∈ S, y i ^ 2 := by
  obtain ⟨i, j, l, hij, hil, hjl, hc⟩ := Finset.card_eq_three.1 hS
  set r := ∑ i ∈ S, y i ^ 2 with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from Fin.pos i)
  have split : ∀ f : Fin N → ℝ, ∑ i, f i = (f i + f j + f l) + ∑ i ∈ S, f i := by
    intro f
    rw [← Finset.sum_compl_add_sum S f, hc, Finset.sum_insert (by simp [hij, hil]),
      Finset.sum_insert (by simp [hjl]), Finset.sum_singleton]
    ring
  have bound : ∀ c : Fin N → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
      (-∑ i ∈ S, c i * y i) ^ 2 ≤ N * r := by
    intro c hc
    rw [neg_sq]
    exact (sq_sum_mul_le S c y hc).trans (mul_le_mul_of_nonneg_right hcard hr0)
  have b₁ := bound (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have b₂ := bound (fun i => (p i).1) fun i => ⟨(hp i).1, (hp i).2.1⟩
  have b₃ := bound (fun i => (p i).2) fun i => ⟨(hp i).2.2.1, (hp i).2.2.2⟩
  simp only [one_mul] at b₁
  rw [split] at h₁ h₂ h₃
  have ci := cramer_sq_le (hp i) (hp j) (hp l) (u := y i) (v := y j) (w := y l)
    (eq_neg_of_add_eq_zero_left h₁) (eq_neg_of_add_eq_zero_left h₂)
    (eq_neg_of_add_eq_zero_left h₃) b₁ b₂ b₃
  have cj := cramer_sq_le (hp j) (hp i) (hp l) (u := y j) (v := y i) (w := y l)
    (by rw [← eq_neg_of_add_eq_zero_left h₁]; ring)
    (by rw [← eq_neg_of_add_eq_zero_left h₂]; ring)
    (by rw [← eq_neg_of_add_eq_zero_left h₃]; ring) b₁ b₂ b₃
  have cl := cramer_sq_le (hp l) (hp i) (hp j) (u := y l) (v := y i) (w := y j)
    (by rw [← eq_neg_of_add_eq_zero_left h₁]; ring)
    (by rw [← eq_neg_of_add_eq_zero_left h₂]; ring)
    (by rw [← eq_neg_of_add_eq_zero_left h₃]; ring) b₁ b₂ b₃
  have sj : det3 (p j) (p i) (p l) ^ 2 = det3 (p i) (p j) (p l) ^ 2 := by unfold det3; ring
  have sl : det3 (p l) (p i) (p j) ^ 2 = det3 (p i) (p j) (p l) ^ 2 := by unfold det3; ring
  rw [sj] at cj
  rw [sl] at cl
  have hd := harea i j l hij hil hjl
  have hd1 := abs_det3_le_two (hp i) (hp j) (hp l)
  have hD : 4 * a ^ 2 ≤ det3 (p i) (p j) (p l) ^ 2 := by
    rw [← sq_abs (det3 _ _ _)]; nlinarith
  have ha1 : a ^ 2 ≤ 1 := by nlinarith
  rw [split fun i => y i ^ 2, ← hr]
  have m := mul_le_mul_of_nonneg_right hD
    (add_nonneg (add_nonneg (sq_nonneg (y i)) (sq_nonneg (y j))) (sq_nonneg (y l)))
  have m' := mul_le_mul_of_nonneg_right (ha1.trans hN) hr0
  nlinarith

/-- The linear map whose kernel is the orthogonal complement of the three rows `1`, `x`, `y`. -/
noncomputable def liftMap {N : ℕ} (p : Fin N → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (Matrix.of ![fun _ => 1, fun i => (p i).1, fun i => (p i).2])

theorem exists_orthonormal_kernel {n : ℕ} (p : Fin (n + 3) → ℝ × ℝ) :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin (n + 3)), Orthonormal ℝ b ∧
      ∀ i, b i ∈ LinearMap.ker (liftMap p) := by
  have hdim : n ≤ Module.finrank ℝ (LinearMap.ker (liftMap p)) := by
    have h := (liftMap p).finrank_range_add_finrank_ker
    have h' := (LinearMap.range (liftMap p)).finrank_le
    rw [finrank_euclideanSpace_fin] at h h'
    omega
  let e := stdOrthonormalBasis ℝ (LinearMap.ker (liftMap p))
  refine ⟨fun i => (e (Fin.castLE hdim i) : EuclideanSpace ℝ (Fin (n + 3))), ?_, fun i =>
    (e (Fin.castLE hdim i)).2⟩
  exact (e.orthonormal.comp _ (Fin.castLE_injective hdim)).comp_linearIsometry
    (LinearMap.ker (liftMap p)).subtypeₗᵢ

/-- **The bridge.** Points in the square with large triangles give an `n × (n+3)` matrix with
orthonormal rows, all of whose `n × n` column submatrices are well conditioned. -/
theorem exists_matrix_of_points {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 3) → ℝ × ℝ)
    (hp : ∀ i, InSquare (p i)) {a : ℝ} (ha : 0 < a)
    (harea : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → a ≤ |det3 (p i) (p j) (p l)| / 2) :
    ∃ F : Matrix (Fin n) (Fin (n + 3)) ℝ, F * F.transpose = 1 ∧ (∀ j, ‖column F j‖ ≤ 1) ∧
      a / √(8 * (n + 3 : ℕ)) ≤ tau F := by
  obtain ⟨b, hb, hker⟩ := exists_orthonormal_kernel p
  refine ⟨Matrix.of fun i j => b i j, ?_, ?_, ?_⟩
  · ext i j
    have h := orthonormal_iff_ite.1 hb i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp only [PiLp.inner_apply, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    have h := hb.sum_inner_products_le (x := EuclideanSpace.single j (1 : ℝ)) (s := Finset.univ)
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simpa [column, EuclideanSpace.inner_single_right] using h
  · refine le_ciInf fun S => le_sigmaLast_of_transpose hn _ (by positivity) fun x => ?_
    obtain ⟨S, hS⟩ := S
    set y : EuclideanSpace ℝ (Fin (n + 3)) := ∑ i, x i • b i with hy
    have hyker : liftMap p y = 0 := by
      rw [hy, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, LinearMap.mem_ker.1 (hker i), smul_zero]
    have hynorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hy, hb.inner_sum, EuclideanSpace.real_norm_sq_eq]
      simp [sq]
    have hcoord : ∀ s : Fin n, Matrix.toEuclideanLin
        (columnSubmatrix (Matrix.of fun i j => b i j) S hS).transpose x s
          = y (S.orderEmbOfFin hS s) := by
      intro s
      simp [hy, columnSubmatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    have k := fun t : Fin 3 => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z t) hyker
    have k₁ := k 0
    have k₂ := k 1
    have k₃ := k 2
    simp [liftMap, Matrix.toLpLin_apply, dotProduct] at k₁ k₂ k₃
    have hcompl : Sᶜ.card = 3 := by rw [Finset.card_compl, hS, Fintype.card_fin]; omega
    have hcore := core_bound p hp ha harea y k₁ k₂ k₃ S hcompl
    have hnormS : ‖Matrix.toEuclideanLin
        (columnSubmatrix (Matrix.of fun i j => b i j) S hS).transpose x‖ ^ 2
          = ∑ j ∈ S, y j ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hcoord]
      rw [← Finset.sum_coe_sort S, ← (S.orderIsoOfFin hS).toEquiv.sum_comp]
      rfl
    rw [← EuclideanSpace.real_norm_sq_eq, hynorm, ← hnormS] at hcore
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hpos : (0 : ℝ) < 8 * (n + 3 : ℕ) := by positivity
    rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos, mul_pow]
    linarith

end BalanWang
