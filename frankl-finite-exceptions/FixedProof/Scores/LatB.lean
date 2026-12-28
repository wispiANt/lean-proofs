module

public import FixedProof.Scores.LatA
public import FixedProof.Last.Exchange

@[expose] public section

/-! Lemma 45, steps (3) to (5), for swaps at fixed pairs of positions moved by a uniform permutation of the side. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Sc
variable {n m : ℕ}

/-- two labels of the same side, any function of both -/
theorem avg_pair {I : Finset (Fin n)} (hI : IsSide n m I) {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) (H : Fin n → Fin n → ℝ) :
    (I.card * (I.card - 1) : ℝ) * avg n m (fun σ => H (σ x) (σ y)) = ∑ u ∈ I, ∑ z ∈ I.erase u, H u z := by
  have h1 : ((I.erase x).card : ℝ) = I.card - 1 := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]; push_cast; ring
  have s2 : ∀ z ∈ I.erase x, avg n m (fun σ => H (σ x) (σ z)) = avg n m (fun σ => H (σ x) (σ y)) := fun z hz => by
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    rw [← avg_mul_right (swap_mem ((side_iff hI hy).mp hz)) fun σ => H (σ x) (σ y)]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hzx.symm]
  -- sum over the second label
  have e1 : (I.card - 1 : ℝ) * avg n m (fun σ => H (σ x) (σ y)) = avg n m (fun σ => ∑ z ∈ I.erase (σ x), H (σ x) z) := by
    rw [← h1, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl s2, ← avg_sum]
    refine avg_congr fun σ hσ => ?_
    refine sum_equiv σ (fun z => ?_) fun _ _ => rfl
    rw [mem_erase, mem_erase, side_apply hI hσ, σ.injective.ne_iff]
  rw [mul_assoc, e1]
  exact avg_point hI hx fun u => ∑ z ∈ I.erase u, H u z

/-- the score change of the swaps in `A` at the pairs `(i_s, j_s)` -/
noncomputable def dl {ι : Type*} (c : Fin n → ℝ) (i j : ι → Fin n) (σ : Equiv.Perm (Fin n)) (A : Finset ι) : ℝ := ∑ s ∈ A, (c (σ (j s)) - c (σ (i s)))

/-- **Lemma 45, steps (3) to (5)** with explicit constants. `I` is a side with centred scores of square sum `q`. Every pair of positions `(i_s, j_s)` in `I` is
swapped independently with probability `p`, after a uniform permutation. If the score change is close to an integer, `E cos(2π ΔZ) ≥ 1 - δ`, then the scores
are close to the integers in square mean. -/
theorem lattice {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {I : Finset (Fin n)} (hI : IsSide n m I) {i j : ι → Fin n} (hi : ∀ s, i s ∈ I) (hj : ∀ s, j s ∈ I)
    (inj : Function.Injective i) (inj' : Function.Injective j) (dis : ∀ s s', i s ≠ j s') {c : Fin n → ℝ} {q p δ : ℝ} (hc : ∑ x ∈ I, c x = 0)
    (hq : ∑ x ∈ I, c x ^ 2 = q) (h32 : 32 * q ≤ I.card) (p0 : 0 < p) (p1 : p ≤ 1 / 2)
    (hδ : 1 - δ ≤ avg n m fun σ => ∑ A : Finset ι, wt p A * Real.cos (2 * Real.pi * dl c i j σ A)) :
    ∑ x ∈ I, dz (c x) ≤ I.card / Fintype.card ι * ((1 + 16 * p * q) / p * δ) + 96 * q ^ 2 / I.card := by
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  have hne : I.Nonempty := ⟨_, hi s₀⟩
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast hne.card_pos
  have k0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s₀⟩
  have q0 : 0 ≤ q := by rw [← hq]; exact sum_nonneg fun _ _ => sq_nonneg _
  set X : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ s, dz (c (σ (j s)) - c (σ (i s))) with hX
  have X0 : ∀ σ, 0 ≤ X σ := fun σ => sum_nonneg fun _ _ => dz_nonneg _
  have Xq : ∀ σ ∈ sides n m, X σ ≤ 4 * q := fun σ hσ => by
    have h1 : ∀ f : ι → Fin n, Function.Injective f → (∀ s, f s ∈ I) → ∑ s, c (σ (f s)) ^ 2 ≤ q := fun f hf hf' => by
      rw [← hq, ← sum_side hI hσ fun x => c x ^ 2, ← sum_image (s := univ) (g := f) (f := fun x => c (σ x) ^ 2) fun _ _ _ _ e => hf e]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun s _ => hf' s) fun _ _ _ => sq_nonneg _
    calc X σ ≤ ∑ s, (2 * c (σ (j s)) ^ 2 + 2 * c (σ (i s)) ^ 2) := sum_le_sum fun s _ => (dz_le_sq _).trans (by nlinarith [sq_nonneg (c (σ (j s)) + c (σ (i s)))])
      _ = 2 * ∑ s, c (σ (j s)) ^ 2 + 2 * ∑ s, c (σ (i s)) ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by linarith [h1 j inj' hj, h1 i inj hi]
  -- from the characteristic function to the mean of `X`
  have K0 : 0 < 1 + 16 * p * q := by positivity
  have ex : ∀ σ ∈ sides n m, ∑ A : Finset ι, wt p A * Real.cos (2 * Real.pi * dl c i j σ A) ≤ 1 - 4 * p / (1 + 16 * p * q) * X σ := fun σ hσ => by
    refine (swaps_cos p0.le p1 _).trans ?_
    set u := 4 * p * X σ
    have u0 : 0 ≤ u := by have := X0 σ; positivity
    have hu : u ≤ 16 * p * q := by calc u ≤ 4 * p * (4 * q) := by have := Xq σ hσ; simp only [u]; gcongr
                                     _ = _ := by ring
    have h1 : Real.exp (-u) ≤ 1 / (1 + u) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
    have h2 : 1 / (1 + u) = 1 - u / (1 + u) := by field_simp; ring
    have h3 : u / (1 + 16 * p * q) ≤ u / (1 + u) := by gcongr
    have h4 : 4 * p / (1 + 16 * p * q) * X σ = u / (1 + 16 * p * q) := by simp only [u]; ring
    rw [h4]; linarith
  have mX : avg n m X ≤ (1 + 16 * p * q) / (4 * p) * δ := by
    have h1 := hδ.trans (avg_mono ex)
    rw [avg_sub, avg_const, avg_mul] at h1
    have h2 : 4 * p / (1 + 16 * p * q) * avg n m X ≤ δ := by linarith
    calc avg n m X = (1 + 16 * p * q) / (4 * p) * (4 * p / (1 + 16 * p * q) * avg n m X) := by field_simp
      _ ≤ _ := by gcongr
  -- the mean of `X` is the mean over all pairs
  set R := ∑ x ∈ I, ∑ y ∈ I, dz (c x - c y)
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dz_nonneg _
  have pr : ∀ s, (I.card * (I.card - 1) : ℝ) * avg n m (fun σ => dz (c (σ (j s)) - c (σ (i s)))) = R := fun s => by
    rw [avg_pair hI (hj s) (hi s) (dis s s).symm fun u z => dz (c u - c z)]
    refine sum_congr rfl fun u hu => ?_
    rw [← add_sum_erase I _ hu, sub_self]; simp [dz]
  have eR : (Fintype.card ι : ℝ) * R = I.card * (I.card - 1) * avg n m X := by
    have h1 : ∑ s, (I.card * (I.card - 1) : ℝ) * avg n m (fun σ => dz (c (σ (j s)) - c (σ (i s)))) = Fintype.card ι * R := by
      rw [sum_congr rfl fun s _ => pr s, sum_const, card_univ, nsmul_eq_mul]
    rw [← h1, hX, avg_sum, mul_sum]
  have aX : 0 ≤ avg n m X := by rw [← avg_const (n := n) (m := m) 0]; exact avg_mono fun σ _ => X0 σ
  have hR : R ≤ I.card * (I.card / Fintype.card ι * ((1 + 16 * p * q) / (4 * p) * δ)) := by
    have h1 : (Fintype.card ι : ℝ) * R ≤ I.card * I.card * ((1 + 16 * p * q) / (4 * p) * δ) := by
      rw [eR]
      calc (I.card * (I.card - 1) : ℝ) * avg n m X ≤ I.card * I.card * avg n m X := by gcongr; linarith
        _ ≤ _ := by gcongr
    calc R = (Fintype.card ι * R) / Fintype.card ι := by field_simp
      _ ≤ (I.card * I.card * ((1 + 16 * p * q) / (4 * p) * δ)) / Fintype.card ι := by gcongr
      _ = _ := by ring
  refine (dz_of_pairs hne hc hq h32 hR).trans_eq ?_
  congr 1; field_simp

end Last.Sc
