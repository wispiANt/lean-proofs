module

public import OddHulls.Interface

/-! The final theorem from the targets. Used: `normalize`, `small`, `polygon` (A), `word_packing`, `realize` (B),
`loses_seven` (C), `loses_five` (D). The other targets are inputs of the last two, see `Fit.lean`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls
open Real MeasureTheory

theorem centre_eq (k : ℕ) (h : ℕ → ℤ) : centre k h = Chains.centre k h := rfl

theorem chains_cell (k : ℕ) (h : ℕ → ℤ) (i : ℕ) : Chains.cell k h i = tile k (centre k h i) i := rfl

/-- The two descriptions of a cell agree. -/
theorem cell_eq_tile {k : ℕ} (hk : 0 < k) (p : Point) (z : ℤ) :
    cell k (radius k) p ((z + 1) * (π / k)) = tile k p z := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold cell tile
  congr 1
  ext q
  constructor
  · rintro ⟨j, -, rfl⟩
    refine ⟨z + 1 + 2 * j, by omega, ?_⟩
    unfold vertex
    congr 3
    simp only [Chains.ang]; push_cast; ring
  · rintro ⟨j, hj, rfl⟩
    have h0 := Int.emod_nonneg ((j - z - 1) / 2) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos ((j - z - 1) / 2) (by exact_mod_cast hk : (0 : ℤ) < k)
    have h2 := Int.emod_add_mul_ediv ((j - z - 1) / 2) k
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h0
    set w := (j - z - 1) / 2 / (k : ℤ)
    have hj' : j = z + 1 + 2 * (u + k * w) := by omega
    refine ⟨u, by simp only [Set.mem_Iio]; omega, ?_⟩
    have ha : (j : ℝ) * Chains.ang k = (z + 1) * (π / k) + u * (2 * π / k) + w * (2 * π) := by
      rw [hj', Chains.ang]; push_cast; field_simp; ring
    simp only [vertex, unit, ha, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rfl

theorem wordCell_eq_tile {k : ℕ} (hk : 0 < k) (h : ℕ → ℤ) (i : ℕ) :
    wordCell k h i = tile k (centre k h i) i := by
  rw [← cell_eq_tile hk]; simp [wordCell]

theorem wordCell_zero {k : ℕ} (hk : 0 < k) (h : ℕ → ℤ) : wordCell k h 0 = tile k 0 0 := by
  rw [wordCell_eq_tile hk]; simp [centre]

/-- Only finitely many values: a word is used through its first `m` letters, which lie in `[-1, k]`. -/
theorem wordValues_finite (k m : ℕ) : (wordValues k m).Finite := by
  let ext (f : Fin m → Set.Icc (-1 : ℤ) k) (i : ℕ) : ℤ := if hi : i < m then f ⟨i, hi⟩ else 0
  refine (Set.finite_range fun f => volume.real (wordHull k m (ext f)) / volume.real (wordCell k (ext f) 0)).subset ?_
  rintro _ ⟨h, ho, -, rfl⟩
  refine ⟨fun i => ⟨h i, (ho.2.1 i i.2).2⟩, ?_⟩
  have hc : ∀ i ≤ m, centre k (ext fun i => ⟨h i, (ho.2.1 i i.2).2⟩) i = centre k h i := fun i hi =>
    Finset.sum_congr rfl fun j hj => by
      have : j < m := (Finset.mem_range.1 hj).trans_le hi
      simp [ext, this]
  have hw : ∀ i ≤ m, wordCell k (ext fun i => ⟨h i, (ho.2.1 i i.2).2⟩) i = wordCell k h i := fun i hi => by
    simp only [wordCell, hc i hi]
  simp only [wordHull, hw 0 (Nat.zero_le m), fun i : Fin (m + 1) => hw i (Nat.le_of_lt_succ i.2)]

theorem wordValues_subset (hW : Target.word_packing) {k : ℕ} (m : ℕ) (hk : 5 ≤ k) (ho : Odd k) :
    wordValues k m ⊆ values k (m + 1) := by
  rintro _ ⟨h, h1, h2, rfl⟩
  exact ⟨radius k, _, _, 0, hW k m h hk ho h1 h2, by simp [wordHull, wordCell]⟩

/-- **Assembly.** -/
theorem maximum_of_targets (hN : Target.normalize) (hS : Target.small) (hP : Target.polygon)
    (hW : Target.word_packing) (hR : Target.realize) (h7 : Target.loses_seven) (h5 : Target.loses_five) :
    Maximum := by
  intro k n hk ho hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, hO, hC, hB⟩ := hR k m hk ho
  have reach : ∀ X, Reaches k m X → X ≤ 2 * volume.real (wordHull k m h) := fun X ⟨h', L, hL, hX⟩ =>
    hX.trans (hB h' L hL)
  have key : ∀ (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), Animal k P σ →
      volume.real (hull k P σ) ≤ volume.real (wordHull k m h) := by
    intro P σ hA
    suffices hull2 k P σ ≤ 2 * volume.real (wordHull k m h) by unfold hull2 at this; linarith
    by_cases h1 : OneSided k P σ
    · obtain ⟨h', L, hL, he⟩ := hP k m P σ hk ho hA h1
      exact he ▸ hB h' L hL
    · have hm : 3 ≤ m := by
        by_contra hm
        exact h1 (hS k m P σ hk ho (by omega) hA)
      rcases eq_or_ne k 5 with rfl | hne
      · exact reach _ (h5 m P σ hm hA h1)
      · obtain ⟨X, hX, hr⟩ := h7 k m P σ (by obtain ⟨j, rfl⟩ := ho; omega) ho hm hA h1
        exact hX.le.trans (reach X hr)
  have hq : volume.real (wordHull k m h) / volume.real (wordCell k h 0) ∈ wordValues k m := ⟨h, hO, hC, rfl⟩
  have ub : volume.real (wordHull k m h) / volume.real (wordCell k h 0) ∈ upperBounds (values k (m + 1)) := by
    rintro _ ⟨r, p, a, i, hp, rfl⟩
    obtain ⟨P, σ, hA, he⟩ := hN k (m + 1) r p a hk ho hp
    rw [he i, wordCell_zero (by omega)]
    exact div_le_div_of_nonneg_right (key P σ hA) measureReal_nonneg
  have sub := wordValues_subset hW m hk ho
  exact ⟨_, ⟨hq, fun x hx => ub (sub hx)⟩, sub hq, ub⟩

end OddHulls
