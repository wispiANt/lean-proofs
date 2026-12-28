module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.SliceOrbits

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Ordered pairs of the prescribed ranks and with the prescribed intersection size. -/
def overlapOrbit (m a b j : ℕ) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  ((univ.powersetCard a).product ((univ : Finset (Fin m)).powersetCard b)).filter (fun z => #(z.1 ∩ z.2) = j)

/-- Invariant weights are constant inside each ordered overlap orbit. -/
theorem overlap_orbit_weighted_sum {m a b j : ℕ}
    (w g : Finset (Fin m) × Finset (Fin m) → ℝ)
    (h : ∀ (e : Equiv.Perm (Fin m)) X Y,
      w (X.map e.toEmbedding, Y.map e.toEmbedding) = w (X,Y)) :
    (∑ z ∈ overlapOrbit m a b j, w z * g z) =
      (∑ z ∈ overlapOrbit m a b j, w z) * 𝔼 z ∈ overlapOrbit m a b j, g z := by
  classical
  let T := overlapOrbit m a b j
  change (∑ z ∈ T, w z * g z) = (∑ z ∈ T, w z) * 𝔼 z ∈ T, g z
  by_cases ht : T.Nonempty
  · obtain ⟨⟨X,Y⟩, hz⟩ := ht
    have hconst (z) (hz' : z ∈ T) : w z = w (X,Y) := by
      obtain ⟨U,V⟩ := z
      obtain ⟨⟨hx, hy⟩, hxy⟩ := (mem_filter.mp hz).imp_left mem_product.mp
      obtain ⟨⟨hu, hv⟩, huv⟩ := (mem_filter.mp hz').imp_left mem_product.mp
      obtain ⟨e, hX, hY⟩ := slice_pair_orbit
        ((mem_powersetCard.mp hx).2.trans (mem_powersetCard.mp hu).2.symm)
        ((mem_powersetCard.mp hy).2.trans (mem_powersetCard.mp hv).2.symm)
        (hxy.trans huv.symm)
      simpa only [hX,hY] using h e X Y
    rw [sum_congr rfl (fun z hz' => by rw [hconst z hz']), sum_congr rfl hconst,
      sum_const, nsmul_eq_mul, ← mul_sum, expect_eq_sum_div_card]
    have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr ⟨(X,Y),hz⟩)
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp

/-- The centered derivative identity for an invariant signed weight supported
on disjoint and one-overlap pairs. In the thinning proof the weight is the
pushforward of the bit-field derivative. The formula cancels the entire
disjoint contribution, regardless of its sign. -/
theorem overlap_orbit_centered_weight {m a b : ℕ}
    (w g : Finset (Fin m) × Finset (Fin m) → ℝ)
    (hinv : ∀ (e : Equiv.Perm (Fin m)) X Y,
      w (X.map e.toEmbedding, Y.map e.toEmbedding) = w (X,Y))
    (hsupp : ∀ z, 2 ≤ #(z.1 ∩ z.2) → w z = 0) :
    let S := ((univ : Finset (Fin m)).powersetCard a).product ((univ : Finset (Fin m)).powersetCard b)
    let T₀ := overlapOrbit m a b 0
    let T₁ := overlapOrbit m a b 1
    (∑ z ∈ S, w z * g z) - (∑ z ∈ S, w z) * (𝔼 z ∈ T₀, g z) =
      (∑ z ∈ T₁, w z) * ((𝔼 z ∈ T₁, g z) - (𝔼 z ∈ T₀, g z)) := by
  classical
  dsimp only
  let S := ((univ : Finset (Fin m)).powersetCard a).product ((univ : Finset (Fin m)).powersetCard b)
  have hsplit (f : Finset (Fin m) × Finset (Fin m) → ℝ) :
      (∑ z ∈ S, w z * f z) =
        (∑ z ∈ overlapOrbit m a b 0, w z * f z) +
          ∑ z ∈ overlapOrbit m a b 1, w z * f z := by
    change _ = (∑ z ∈ S.filter (fun z => #(z.1 ∩ z.2) = 0), w z * f z) +
      ∑ z ∈ S.filter (fun z => #(z.1 ∩ z.2) = 1), w z * f z
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases h₀ : #(z.1 ∩ z.2) = 0
    · simp [h₀]
    by_cases h₁ : #(z.1 ∩ z.2) = 1
    · simp [h₀,h₁]
    have hz : w z = 0 := hsupp z (by omega)
    simp [h₀,h₁,hz]
  have hmass := hsplit (fun _ => 1)
  simp only [mul_one] at hmass
  change (∑ z ∈ S, w z * g z) - _ = _
  rw [hsplit g, hmass, overlap_orbit_weighted_sum w g hinv, overlap_orbit_weighted_sum w g hinv]
  ring

end WindowSlices
