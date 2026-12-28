module

public import FixedProof.DualProjection

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
attribute [local irreducible] avg normSq lin vfac proj inside

set_option maxHeartbeats 600000 in
/-- Convert an estimate of the rescaled rank-layer covariance into the
projection approximation. Each finite side variance needs to be within
θ of the prefactor furnished by the location norm and central atom. -/
theorem projection_from_layer_covariance {n m : ℕ} (hm : 1 < m) (hn : 1 < n - m)
    (A : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) {c : Fin n → ℝ}
    (hc : Centred m c) {ρ α θ ε : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (vi : ρ ≤ vfac m (A ∩ inside n m).card)
    (vo : ρ ≤ vfac (n - m) (A \ inside n m).card)
    (nearI : |vfac m (A ∩ inside n m).card - α| ≤ θ)
    (nearO : |vfac (n - m) (A \ inside n m).card - α| ≤ θ)
    (layer : ∀ v : Fin n → ℝ, Centred m v →
      |avg n m (fun σ => T σ * lin v (σ • A)) - α * ∑ x, c x * v x| ≤
        ε * √(normSq v)) :
    ρ * √(normSq (fun x => proj m T A x - c x)) ≤ ε + 2 * θ * √(normSq c) := by
  have hc0 : 0 ≤ √(normSq c) := Real.sqrt_nonneg _
  have budget : 0 ≤ ε + 2 * θ * √(normSq c) := by positivity
  refine projection_from_pairings (ε := ε + 2 * θ * √(normSq c)) hm hn A hρ budget vi vo T hc ?_
  intro v hv
  have cs (s : Finset (Fin n)) :
      |∑ x ∈ s, c x * v x| ≤ √(normSq c) * √(normSq v) := by
    have b := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq s c v)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at b
    refine b.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · apply Real.sqrt_le_sqrt
      rw [normSq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _
    · apply Real.sqrt_le_sqrt
      rw [normSq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _
  have z : |avg n m (fun σ => lin c (σ • A) * lin v (σ • A)) - α * ∑ x, c x * v x| ≤
      2 * θ * (√(normSq c) * √(normSq v)) := by
    rw [cov_all hm hn A c hv, split_sides (m := m) (fun x => c x * v x)]
    let a := ∑ x ∈ inside n m, c x * v x
    let b := ∑ x ∈ (inside n m)ᶜ, c x * v x
    let V := vfac m (A ∩ inside n m).card
    let W := vfac (n - m) (A \ inside n m).card
    change |V * a + W * b - α * (a + b)| ≤ _
    rw [show V * a + W * b - α * (a + b) = (V - α) * a + (W - α) * b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have fa : |V - α| * |a| ≤ θ * (√(normSq c) * √(normSq v)) :=
      mul_le_mul nearI (cs _) (abs_nonneg _) hθ
    have fb : |W - α| * |b| ≤ θ * (√(normSq c) * √(normSq v)) :=
      mul_le_mul nearO (cs _) (abs_nonneg _) hθ
    exact (add_le_add fa fb).trans_eq (by ring)
  rw [show avg n m (fun σ => (T σ - lin c (σ • A)) * lin v (σ • A)) =
      avg n m (fun σ => T σ * lin v (σ • A)) -
        avg n m (fun σ => lin c (σ • A) * lin v (σ • A)) by simp only [sub_mul, avg_sub]]
  let x := avg n m (fun σ => T σ * lin v (σ • A))
  let y := avg n m (fun σ => lin c (σ • A) * lin v (σ • A))
  let w := α * ∑ x, c x * v x
  change |x - y| ≤ _
  calc
    _ ≤ |x - w| + |y - w| := by simpa only [abs_sub_comm w y] using abs_sub_le x w y
    _ ≤ ε * √(normSq v) + 2 * θ * (√(normSq c) * √(normSq v)) := add_le_add (layer v hv) z
    _ = _ := by rw [add_mul]; ring

end Last
