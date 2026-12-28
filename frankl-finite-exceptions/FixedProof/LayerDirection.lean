module

public import FixedProof.Locate.Regress2
public import FixedProof.Last.Proj
public import FixedProof.Last.Weight

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The uniform expectation of a statistic of a d-set is the sum over
rank layers, each divided by the cardinality of the entire d-slice. -/
theorem uniform_slice_layers {n m d : ℕ} (g : Finset (Fin n) → ℝ) :
    Locate.E d g =
      ∑ a ∈ range (d + 1), (∑ X ∈ slice n m d a, g X) / (n.choose d : ℝ) := by
  classical
  let s := (univ : Finset (Fin n)).powersetCard d
  let k := fun X : Finset (Fin n) => (X ∩ inside n m).card
  have maps : (s : Set (Finset (Fin n))).MapsTo k (range (d + 1)) := by
    intro X hX
    have hc := (mem_powersetCard.mp (show X ∈ s from hX)).2
    exact mem_range.mpr ((card_le_card inter_subset_left).trans_lt (by omega))
  have eq (a : ℕ) : s.filter (fun X => k X = a) = slice n m d a := by
    ext X
    simp [s, k, mem_powersetCard, mem_slice]
  unfold Locate.E LastTools.smean
  rw [expect_eq_sum_div_card, ← sum_div]
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  congr 1
  change ∑ X ∈ s, g X = ∑ a ∈ range (d + 1), ∑ X ∈ slice n m d a, g X
  rw [← sum_fiberwise_of_maps_to maps g]
  exact sum_congr rfl fun a _ => by rw [eq]

/-- The normalized first-level direction pairs with a centred vector as
the sum of its covariances over rank layers. The factor k here is the norm
of the first-level vector on the original uniform slice. -/
theorem direction_layer_pairing {n m d : ℕ} (g : Finset (Fin n) → ℝ)
    (v : Fin n → ℝ) (hc : ∑ x, v x = 0) :
    Locate.knorm d g * (∑ x, v x * Locate.dir d g x) =
      ∑ a ∈ range (d + 1),
        (∑ X ∈ slice n m d a, g X * lin v X) / (n.choose d : ℝ) := by
  rw [mul_sum]
  simp only [mul_left_comm (Locate.knorm d g), Locate.knorm_mul_dir]
  rw [Locate.inner_cen hc, uniform_slice_layers (m := m)]

/-- The same identity in the chain model. At every rank, the arbitrary
baseline has zero pairing with a vector centred on the two sides. -/
theorem direction_chain_pairing {n m d : ℕ} (hd : d + m ≤ n)
    (g : Finset (Fin n) → ℝ) (v : Fin n → ℝ) (hv : Centred m v) (s : ℕ → ℝ) :
    Locate.knorm d g * (∑ x, v x * Locate.dir d g x) =
      ∑ a ∈ range (d + 1), weight n d m a *
        avg n m (fun σ => (g (chain m d σ a) - s a) * lin v (chain m d σ a)) := by
  have hm : m ≤ n := by omega
  have hz : ∑ x, v x = 0 := by
    rw [split_sides (m := m)]
    exact (congrArg₂ (· + ·) hv.1 hv.2).trans (add_zero 0)
  rw [direction_layer_pairing (m := m) g v hz]
  refine sum_congr rfl fun a ha => ?_
  have had : a ≤ d := by have := mem_range.mp ha; omega
  have c0 := fun σ => chain_eq (n := n) (m := m) (d := d) σ a
  by_cases ham : a ≤ m
  · have hstart := start_mem_slice (d := d) hm ham had (by omega)
    have baseline : avg n m (fun σ => lin v (chain m d σ a)) = 0 := by
      simp only [c0]
      rw [avg_congr fun σ _ => lin_split (m := m) v σ _, avg_add,
        avg_lin (Or.inl rfl) inter_subset_right hv.1,
        avg_lin (Or.inr rfl) (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) hv.2, add_zero]
    have clean : avg n m (fun σ => (g (chain m d σ a) - s a) * lin v (chain m d σ a)) =
        avg n m (fun σ => g (chain m d σ a) * lin v (chain m d σ a)) := by
      simp only [sub_mul, avg_sub, avg_mul, baseline, mul_zero, sub_zero]
    have e : avg n m (fun σ => g (chain m d σ a) * lin v (chain m d σ a)) =
        𝔼 X ∈ slice n m d a, g X * lin v X := by
      simpa only [c0] using avg_slice hstart (fun X => g X * lin v X)
    have card0 : ((slice n m d a).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨_, hstart⟩).ne'
    rw [clean, e, expect_eq_sum_div_card]
    have w : weight n d m a = (slice n m d a).card / (n.choose d : ℝ) := by
      unfold weight
      rw [ite_eq_left had, card_slice hm had, Nat.cast_mul]
    have choose0 : (n.choose d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : d ≤ n)).ne'
    rw [w]
    field_simp
  · have empty : slice n m d a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      have h := card_le_card (inter_subset_right (s₁ := X) (s₂ := inside n m))
      rw [card_inside hm, (mem_slice.mp hx).2] at h
      exact ham h
    rw [empty, sum_empty, zero_div, weight_zero (Or.inl (lt_of_not_ge ham)), zero_mul]

end Last
