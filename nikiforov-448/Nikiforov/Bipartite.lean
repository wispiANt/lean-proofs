module

public import Nikiforov.Graph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open SimpleGraph Matrix Unitary Finset
open scoped Classical
noncomputable section
namespace Nikiforov
variable {n : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}

abbrev eig (G : SimpleGraph (Fin n)) := (G.isHermitian_adjMatrix ℝ).eigenvalues

theorem moment (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ i, eig G i ^ k = ((G.adjMatrix ℝ)^k).trace := by
  conv_rhs =>
    rw [(G.isHermitian_adjMatrix ℝ).spectral_theorem, ← map_pow,
      conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow, eig]

abbrev edges (G : SimpleGraph (Fin n)) : ℝ := G.edgeFinset.card

theorem second (G : SimpleGraph (Fin n)) : ∑ i, eig G i ^ 2 = 2 * edges G := by
  rw [moment, pow_two, Matrix.trace]
  simp only [diag_apply, adjMatrix_mul_self_apply_self, edges]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem third (h : G.Colorable 2) : ∑ i, eig G i ^ 3 = 0 := by
  obtain ⟨c⟩ := h
  rw [moment, pow_succ, pow_two, Matrix.trace]
  apply sum_eq_zero
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  rw [Matrix.mul_apply, sum_mul]
  apply sum_eq_zero
  intro k _
  simp only [adjMatrix_apply]
  split_ifs with a b d <;> simp
  have ha := c.valid a
  have hb := c.valid b
  have hd := c.valid d
  omega

/-- A zero third moment bounds the square of every eigenvalue by half
the second moment. Take a maximum in absolute value first. -/
theorem square_le {x : Fin n → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h₂ : ∑ i, x i ^ 2 = 2*e) (h₃ : ∑ i, x i ^ 3 = 0) (i : Fin n) : x i ^ 2 ≤ e := by
  obtain ⟨j, hj, hm⟩ := exists_max_image univ (fun k => |x k|) ⟨i,mem_univ i⟩
  have hle : x i ^ 2 ≤ x j ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hm i (mem_univ _)) 2
  apply hle.trans
  by_cases hz : x j = 0
  · simpa [hz] using he
  have h : |x j|^3 ≤ |x j| * ∑ k ∈ univ.erase j, x k ^ 2 := by
    rw [← abs_pow, ← abs_neg, ← eq_neg_of_add_eq_zero_left
      ((sum_erase_add _ (fun k => x k ^ 3) hj).trans h₃), mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_pow, pow_succ', sq_abs]
    exact mul_le_mul_of_nonneg_right (hm k (mem_univ _)) (sq_nonneg _)
  rw [pow_succ', sq_abs] at h
  have hs := le_of_mul_le_mul_left h (abs_pos.mpr hz)
  linarith [(sum_erase_add _ (fun k => x k ^ 2) hj).trans h₂]

def twoColor (n : ℕ) (i : Fin n) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

theorem turan_two_colorable (n : ℕ) : (turanGraph n 2).Colorable 2 :=
  ⟨Coloring.mk (twoColor n) (fun h e => h (congrArg Fin.val e))⟩

theorem rank_two (n : ℕ) : ((turanGraph n 2).adjMatrix ℝ).rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℝ := of fun i j => if twoColor n i = j then 1 else 0
  let V : Matrix (Fin 2) (Fin n) ℝ := of fun j k => if j = twoColor n k then 0 else 1
  have he : (turanGraph n 2).adjMatrix ℝ = U*V := by
    ext i k
    simp [U,V,Matrix.mul_apply,adjMatrix_apply,turanGraph_adj,twoColor,ite_not]
    split_ifs <;> first | omega | norm_num
  rw [he]
  exact (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans (Fintype.card_fin 2).le)


theorem eig_le_edges (hG : G.Colorable 2) (i : Fin n) : eig G i ^ 2 ≤ edges G :=
  square_le (Nat.cast_nonneg _) (second G) (third hG) i

theorem rank_two_saturation (hG : G.Colorable 2) (hr : (G.adjMatrix ℝ).rank ≤ 2)
    (i : Fin n) (hi : eig G i ≠ 0) : eig G i ^ 2 = edges G := by
  let S := univ.filter fun j => eig G j ≠ 0
  have hs : S.card ≤ 2 := by
    rw [(G.isHermitian_adjMatrix ℝ).rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hr
    exact hr
  have hsum : ∑ j ∈ S, eig G j ^ 2 = 2 * edges G := by
    rw [← second]
    apply sum_subset (filter_subset _ _)
    intro j hj h
    have hz : eig G j = 0 := by simpa [S] using h
    simp [hz]
  by_contra h
  have hlt : ∑ j ∈ S, eig G j ^ 2 < ∑ _j ∈ S, edges G :=
    sum_lt_sum (fun j _ => eig_le_edges hG j)
      ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩, lt_of_le_of_ne (eig_le_edges hG i) h⟩
  rw [hsum, sum_const, nsmul_eq_mul] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Nat.cast_nonneg _))

theorem energy_factor (G : SimpleGraph (Fin n)) (hp : 2 < p) :
    energy p G = ∑ i, eig G i ^ 2 * (eig G i ^ 2)^((p-2)/2) := by
  apply sum_congr rfl
  intro i _
  change |eig G i| ^ p = _
  rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat,
    show 2*((p-2)/2) = p-2 by ring, ← Real.rpow_two,
    ← Real.rpow_add' (abs_nonneg _) (by linarith : (2:ℝ)+(p-2) ≠ 0),
    show (2:ℝ)+(p-2) = p by ring]

theorem energy_upper (hp : 2 < p) (hG : G.Colorable 2) :
    energy p G ≤ 2 * edges G * (edges G)^((p-2)/2) := by
  rw [energy_factor _ hp, ← second G, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sq_nonneg _) (eig_le_edges hG i) (by linarith)) (sq_nonneg _)

theorem turan_two_energy (n : ℕ) (hp : 2 < p) :
    energy p (turanGraph n 2) =
      2 * edges (turanGraph n 2) * (edges (turanGraph n 2))^((p-2)/2) := by
  rw [energy_factor _ hp, ← second, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : eig (turanGraph n 2) i = 0
  · simp [hi]
  have hr := rank_two n
  rw [show instDecidableRelFinAdjTuranGraph (n := n) (r := 2) = (fun i j => Classical.propDecidable ((turanGraph n 2).Adj i j)) from Subsingleton.elim _ _] at hr
  rw [rank_two_saturation (turan_two_colorable n) hr i hi]

/-- The previously known bipartite case (Eriksson and Omar, Theorem 4). -/
theorem bipartite (hp : 2 < p) (hG : G.Colorable 2) :
    UniqueMaximum (schatten p) 2 G := by
  apply from_strict (by linarith)
  intro hne
  have he : edges G < edges (turanGraph n 2) := by
    unfold edges
    apply Nat.cast_lt.mpr
    by_contra! hc
    have hmax : G.IsTuranMaximal 2 := by
      refine ⟨hG.cliqueFree (by decide), ?_⟩
      intro H _ hH
      have aux := ((isTuranMaximal_turanGraph (n := n) (r := 2) (by decide)).2 hH)
      convert aux.trans (show (turanGraph n 2).edgeFinset.card ≤ G.edgeFinset.card by convert hc using 3) using 1
    apply hne
    have hi := hmax.nonempty_iso_turanGraph
    rw [Fintype.card_fin] at hi
    exact hi
  have h₀ : 0 ≤ edges G := Nat.cast_nonneg _
  have h₁ := h₀.trans_lt he
  rw [turan_two_energy n hp]
  exact (energy_upper hp hG).trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (by linarith : 2 * edges G ≤ 2 * edges (turanGraph n 2))
    (Real.rpow_lt_rpow h₀ he (by linarith)) (by positivity) (by positivity))

end Nikiforov
