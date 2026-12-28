module

public import FixedProof.Last.CrossAvg

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last.Signs

variable {n m : ℕ}

theorem side_iff {I : Finset (Fin n)} (hI : IsSide n m I) {x y : Fin n} (hx : x ∈ I) : y ∈ I ↔ (x.val < m ↔ y.val < m) := by
  rcases hI with rfl | rfl <;> simp only [mem_compl, mem_inside] at hx ⊢ <;> tauto

/-- `Φ` does not see permutations of the positions in `Z` -/
def Blind (m : ℕ) (Z : Finset (Fin n)) (Φ : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ σ, ∀ π ∈ sides n m, (∀ x, x ∉ Z → π x = x) → Φ (σ * π) = Φ σ

theorem smul_disj {Z A : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Z → π x = x) (hA : Disjoint A Z) : π • A = A := by
  have e : ∀ x ∈ A, π x = x := fun x hx => h x (disjoint_left.mp hA hx)
  refine eq_of_subset_of_card_le (fun y hy => ?_) (card_smul' π A).ge
  obtain ⟨x, rfl⟩ := π.surjective y
  rw [mem_smul'] at hy; rwa [e x hy]

theorem smul_super {Z A : Finset (Fin n)} {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Z → π x = x) (hA : Z ⊆ A) : π • A = A := by
  have h1 : π • Aᶜ = Aᶜ := smul_disj h (disjoint_left.mpr fun x hx hz => mem_compl.mp hx (hA hz))
  ext y; obtain ⟨x, rfl⟩ := π.surjective y
  rw [mem_smul', ← not_iff_not, ← mem_compl, ← mem_compl (a := π x)]
  nth_rw 2 [← h1]; rw [mem_smul']

/-- two subsets of `Z` of the same size are exchanged by a permutation of `Z` -/
theorem exists_inner {I Z H H' : Finset (Fin n)} (hI : IsSide n m I) (hZ : Z ⊆ I) (hH : H ⊆ Z) (hH' : H' ⊆ Z) (h : H.card = H'.card) :
    ∃ π ∈ sides n m, (∀ x, x ∉ Z → π x = x) ∧ π • H' = H := by
  let c : Finset (Fin n) → Fin n → Option (Fin n) × Bool := fun H x => if x ∈ Z then (none, decide (x ∈ H)) else (some x, false)
  obtain ⟨π, hπ⟩ := exists_perm (c H') (c H) (fun k => by
    rcases k with ⟨_ | y, b⟩
    · cases b
      · have e : ∀ H : Finset (Fin n), (univ.filter fun x => c H x = (none, false)) = Z \ H := fun H => by
          ext x; by_cases hx : x ∈ Z <;> simp [c, hx]
        rw [e, e, card_sdiff_of_subset hH, card_sdiff_of_subset hH', h]
      · have e : ∀ H : Finset (Fin n), H ⊆ Z → (univ.filter fun x => c H x = (none, true)) = H := fun H hH => by
          ext x; by_cases hx : x ∈ Z
          · simp [c, hx]
          · have : x ∉ H := fun h => hx (hH h)
            simp [c, hx, this]
        rw [e H hH, e H' hH', h]
    · congr 1; ext x; by_cases hx : x ∈ Z <;> simp [c, hx])
  have out : ∀ x, x ∉ Z → π x = x := fun x hx => by
    have := hπ x
    by_cases h' : π x ∈ Z <;> simp [c, hx, h'] at this
    exact this
  have inn : ∀ x, x ∈ Z → π x ∈ Z ∧ (x ∈ H' ↔ π x ∈ H) := fun x hx => by
    have := hπ x
    by_cases h' : π x ∈ Z <;> simp [c, hx, h'] at this
    exact ⟨h', this.symm⟩
  refine ⟨π, fun x => ?_, out, ?_⟩
  · by_cases hx : x ∈ Z
    · exact ((side_iff hI (hZ hx)).mp (hZ (inn x hx).1)).symm
    · rw [out x hx]
  · ext y; obtain ⟨x, rfl⟩ := π.surjective y
    rw [mem_smul']
    by_cases hx : x ∈ Z
    · exact (inn x hx).2
    · rw [out x hx]; exact iff_of_false (fun h => hx (hH' h)) fun h => hx (hH h)

/-- a density at positions that `Φ` does not see is replaced by its mean -/
theorem avg_blind {I Z H : Finset (Fin n)} (hI : IsSide n m I) (hZ : Z ⊆ I) (hH : H ⊆ Z) (G : Finset (Fin n) → ℝ) {Φ : Equiv.Perm (Fin n) → ℝ}
    (hΦ : Blind m Z Φ) : avg n m (fun σ => G (σ • H) * Φ σ) = avg n m fun σ => (𝔼 Y ∈ powersetCard H.card (σ • Z), G Y) * Φ σ := by
  have one : ∀ H' ∈ powersetCard H.card Z, avg n m (fun σ => G (σ • H') * Φ σ) = avg n m fun σ => G (σ • H) * Φ σ := fun H' h' => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp h'
    obtain ⟨π, p1, p2, p3⟩ := exists_inner hI hZ hH h1 h2.symm
    rw [← p3, ← avg_mul_right p1 fun σ => G (σ • H') * Φ σ]
    exact avg_congr fun σ _ => by rw [hΦ σ π p1 p2, mul_smul]
  have ne : (powersetCard H.card Z).Nonempty := powersetCard_nonempty.mpr (card_le_card hH)
  have c0 : ((powersetCard H.card Z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  have e : ∀ σ : Equiv.Perm (Fin n), 𝔼 Y ∈ powersetCard H.card (σ • Z), G Y = (∑ H' ∈ powersetCard H.card Z, G (σ • H')) / (powersetCard H.card Z).card := fun σ => by
    rw [expect_eq_sum_div_card, card_powersetCard, card_powersetCard, card_smul']
    congr 1
    refine (sum_bij (fun H' _ => σ • H') (fun H' h' => ?_) (fun _ _ _ _ h => smul_left_cancel σ h) (fun Y hY => ?_) fun _ _ => rfl).symm
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp h'
      exact mem_powersetCard.mpr ⟨smul_finset_subset_smul_finset h1, by rw [card_smul', h2]⟩
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hY
      refine ⟨σ⁻¹ • Y, mem_powersetCard.mpr ⟨?_, by rw [card_smul', h2]⟩, smul_inv_smul σ Y⟩
      rw [← inv_smul_smul σ Z]; exact smul_finset_subset_smul_finset h1
  have s : avg n m (fun σ => G (σ • H) * Φ σ) = (∑ H' ∈ powersetCard H.card Z, avg n m fun σ => G (σ • H') * Φ σ) / (powersetCard H.card Z).card := by
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ c0]
  rw [s, ← avg_sum, div_eq_inv_mul, ← avg_mul]
  refine avg_congr fun σ _ => ?_
  rw [e, ← sum_mul]; ring


/-- the two sides are independent -/
theorem avg_indep {A A' : Finset (Fin n)} (hA : A ⊆ inside n m) (hA' : A' ⊆ (inside n m)ᶜ) (f g : Finset (Fin n) → ℝ) :
    avg n m (fun σ => f (σ • A) * g (σ • A')) = avg n m (fun σ => f (σ • A)) * avg n m fun σ => g (σ • A') := by
  have hb : Blind m (inside n m) fun σ => g (σ • A') := fun σ π _ h => by
    dsimp only
    rw [mul_smul, smul_disj h (disjoint_left.mpr fun x hx hx' => mem_compl.mp (hA' hx) hx')]
  rw [avg_blind (.inl rfl) le_rfl hA f hb]
  have : avg n m (fun σ => f (σ • A)) = 𝔼 Y ∈ powersetCard A.card (inside n m), f Y := avg_side (.inl rfl) hA f
  rw [this, ← avg_mul]
  exact avg_congr fun σ hσ => by rw [smul_inside hσ]

end Last.Signs
