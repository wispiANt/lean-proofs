module

public import Badea.Phase
public import Badea.Step
public import Badea.Concrete

@[expose] public section

open IspMinimal Polynomial
open scoped InnerProductSpace
namespace Badea

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- All four requirements of the finite step, on the very same distorted block. -/
theorem finite_step {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (g : Geometry K) (t : K →L[ℂ] K)
    (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (hc : ‖realize g t‖ < 1)
    (M : ℝ) (F : Finset ℂ[X]) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (φ : K →ₗ[ℂ] ℂ), (∀ x, φ (t x) = 0) ∧
    ∃ d : ℕ, 2*q + 2 ≤ d+1 ∧ ∃ l : Fin (d+1) → ℝ, l 0 = 0 ∧ l (Fin.last d) = 0 ∧
    let G := slots g φ l
    ∃ s : Pw d K →L[ℂ] Pw d K, IsBlock s (q * (d+1)) ∧ ‖realize G s‖ < 1 ∧
      (∃ u : Pw d K, u ≠ 0 ∧ M * ‖G.embed u‖ ≤ ‖G.embed (Complex.I • u)‖) ∧
      (∀ p ∈ F, ‖realize G (aeval s p) - realize G (lift d (aeval t p))‖ ≤ δ) ∧
      (∀ A ∈ Alg2 t, ‖realize g A‖ ≤ 1 → ∀ B ∈ Alg2 t, ‖realize g B‖ ≤ 1 →
        ∃ D ∈ Alg2 s, ‖realize G D‖ ≤ 1 ∧ ‖realize G D - realize G (endPair d A B)‖ < δ) ∧
      (∃ a : ℝ, ‖a • (realize G s) ^ (2*q) -
        realize G (endPair d (Complex.I • t^2) (Complex.I • t^2))‖ ≤ δ) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ v z : Pw d K, ‖G.embed v‖ ≤ 2 → ‖G.embed z‖ ≤ 2 →
        1/4 ≤ ‖g.embed (v 0)‖ → 1/4 ≤ ‖g.embed (z (Fin.last d))‖ →
        ∃ A ∈ Alg2 s, ‖realize G A‖ ≤ 1 ∧ μ ≤ ⟪G.embed z, G.embed (A v)⟫_ℝ := by
  have : Nontrivial K := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [ht.finrank_eq]; exact hq)
  obtain ⟨φ,hk,b,hb⟩ := quotient_direction t ht.pow_eq_zero
  let L := M * ‖g.embed b‖
  obtain ⟨η,hη,hplace⟩ := concrete_placement g φ L t q ht hq hk hc.le δ hδ
  obtain ⟨θ,hθ,hphase⟩ := phase_radius g φ L t hc.le δ hδ
  obtain ⟨r,hr,hradius⟩ := choose_radius g φ L t (min η θ) (lt_min hη hθ)
  classical
  obtain ⟨d,hd,w,h₀,h₁,hw,H⟩ := chain_step g φ t q ht hq hk hc r hr
    (insert X F) (min δ η) (lt_min hδ hη)
  let j : Fin (d+1) := ⟨1, by omega⟩
  have hj : (0 : Fin (d+1)) ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  have hj' : Fin.last d ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [j] at this
    omega
  let l := fun i => if i = j then L else 0
  have hl : ∀ i, l i = 0 ∨ l i = L := by intro i; unfold l; split <;> simp
  have l₀ : l 0 = 0 := by simp [l,hj]
  have l₁ : l (Fin.last d) = 0 := by simp [l,hj']
  obtain ⟨s,hs,hsc,hf,⟨a,ha,hpow,hp⟩,hreach⟩ := H l (r : ℂ) (by exact_mod_cast hr.ne')
  have hy := hradius d l hl w h₀ h₁ hw (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])
  rw [signed_pair_eq] at hy
  have hx := hf X (Finset.mem_insert_self _ _)
  rw [aeval_X, aeval_X] at hx
  refine ⟨φ,hk,d,hd,l,l₀,l₁,s,hs,hsc,middle_stretch g φ l j b hb M (by simp [l,L]),
    fun p h => (hf p (Finset.mem_insert_of_mem h)).le.trans (min_le_left _ _), ?_,
    ⟨(2*a^2)⁻¹,?_⟩, hreach⟩
  · refine hplace d l hl l₀ l₁ s _ _ ?_ hpow hsc.le (hy.trans (min_le_left _ _))
      (hx.le.trans (min_le_right _ _))
    exact mul_ne_zero (by exact_mod_cast ha.ne') (by
      intro he; have := congrArg Complex.re he; simp at this)
  · rw [hp]
    exact hphase d l hl l₀ l₁ _ (hy.trans (min_le_right _ _))

end Badea
