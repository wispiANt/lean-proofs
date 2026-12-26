module

public import CancellativeFive.Stationary

@[expose] public section

/-! Maclaurin's bound for elementary symmetric sums on the simplex:
`e_k(y) ≤ C(n,k)/nᵏ`, by symmetric smoothing at a maximiser of least
square sum. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- All `k`-sets. -/
def K (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) : Finset (Finset W) :=
  univ.powersetCard k

theorem poly_perm (k : ℕ) (y : W → ℝ) (σ : Equiv.Perm W) :
    poly (K W k) (fun v => y (σ v)) = poly (K W k) y := by
  unfold poly K
  refine sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT; simp only [mem_powersetCard] at *
    exact ⟨subset_univ _, by rw [card_map]; exact hT.2⟩
  · intro T hT; simp only [mem_powersetCard] at *
    exact ⟨subset_univ _, by rw [card_map]; exact hT.2⟩
  · intro T _; simp [map_map]
  · intro T _; simp [map_map]
  · intro T _; rw [prod_map]; rfl

theorem shift_swap (y : W → ℝ) {i j : W} (hij : i ≠ j) :
    shift y i j (y j - y i) = fun v => y (Equiv.swap i j v) := by
  funext v
  unfold shift
  by_cases hi : v = i
  · subst hi; simp
  by_cases hj : v = j
  · subst hj; simp [hij.symm]
  · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Averaging two coordinates does not decrease `e_k`. -/
theorem poly_avg (k : ℕ) (y : W → ℝ) (hy : ∀ v, 0 ≤ y v) {i j : W} (hij : i ≠ j) :
    poly (K W k) y ≤ poly (K W k) (shift y i j ((y j - y i)/2)) := by
  have h1 := poly_shift2 (K W k) y hij (y j - y i)
  rw [shift_swap y hij, poly_perm] at h1
  have h2 := poly_shift2 (K W k) y hij ((y j - y i)/2)
  have d := d2_nonneg (K W k) hy i j
  rw [h2]
  nlinarith [sq_nonneg (y j - y i), mul_nonneg (sq_nonneg (y j - y i)) d]

def sq (y : W → ℝ) : ℝ := ∑ v, y v ^ 2

theorem sum_two (f : W → ℝ) {i j : W} (hij : i ≠ j) :
    ∑ v, f v = f i + f j + ∑ v ∈ (univ.erase i).erase j, f v := by
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  ring

theorem sq_avg (y : W → ℝ) {i j : W} (hij : i ≠ j) :
    sq (shift y i j ((y j - y i)/2)) = sq y - (y j - y i)^2/2 := by
  unfold sq
  rw [sum_two _ hij, sum_two (fun v => y v ^ 2) hij]
  have : ∑ v ∈ (univ.erase i).erase j, shift y i j ((y j - y i)/2) v ^ 2
      = ∑ v ∈ (univ.erase i).erase j, y v ^ 2 := by
    apply sum_congr rfl; intro v hv
    have h1 : v ≠ j := ne_of_mem_erase hv
    have h2 : v ≠ i := ne_of_mem_erase (mem_of_mem_erase hv)
    simp [shift, h1, h2]
  rw [this]; simp [shift, hij.symm]; ring

theorem continuous_sq : Continuous (sq (W := W)) := by
  unfold sq
  exact continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2

/-- **Maclaurin.** On the simplex of `n = |W|` coordinates, `e_k ≤ C(n,k)/nᵏ`. -/
theorem maclaurin (k : ℕ) {y : W → ℝ} (hy : y ∈ Simplex W) :
    poly (K W k) y ≤ (Fintype.card W).choose k / (Fintype.card W : ℝ) ^ k := by
  have : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hy.2; simp at this
  obtain ⟨y0, hy0⟩ := exists_max (K W k)
  set M := poly (K W k) y0
  set S := Simplex W ∩ {z | M ≤ poly (K W k) z}
  have cS : IsCompact S :=
    isCompact_simplex.inter_right (isClosed_le continuous_const (continuous_poly _))
  have nS : S.Nonempty := ⟨y0, hy0.1, show M ≤ M from le_refl _⟩
  obtain ⟨z, hz, hmin⟩ := cS.exists_isMinOn nS continuous_sq.continuousOn
  have const : ∀ i j, z i = z j := by
    intro i j
    by_contra hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have mem := shift_mem hz.1 hij (ε := (z j - z i)/2)
      (by linarith [hz.1.1 i, hz.1.1 j]) (by linarith [hz.1.1 i, hz.1.1 j])
    have inS : shift z i j ((z j - z i)/2) ∈ S :=
      ⟨mem, le_trans hz.2 (poly_avg k z hz.1.1 hij)⟩
    have := hmin inS
    simp only [Set.mem_setOf_eq, sq_avg z hij] at this
    have : 0 < (z j - z i)^2 := by
      have : z j - z i ≠ 0 := fun h => hne (by linarith)
      positivity
    linarith
  have zc : ∀ v, z v = 1 / Fintype.card W := by
    intro v
    have hs := hz.1.2
    simp only [fun u => const u v, sum_const, card_univ, nsmul_eq_mul] at hs
    have : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp; linarith
  have pz : poly (K W k) z = (Fintype.card W).choose k / (Fintype.card W : ℝ) ^ k := by
    unfold poly K
    simp only [zc, prod_const]
    have : ∀ T ∈ (univ : Finset W).powersetCard k, ((1:ℝ) / Fintype.card W) ^ T.card
        = (1 / (Fintype.card W : ℝ)) ^ k := fun T hT => by rw [(mem_powersetCard.mp hT).2]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    ring
  rw [← pz]
  exact (hy0.2 y hy).trans hz.2

end CancellativeFive.Weighted
