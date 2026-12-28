module

public import FixedProof.Last.Cross

@[expose] public section

/-! The crossing bound for a uniform set of a given rank, on either side of `[m]`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m : ℕ}

/-- a side of `[m]` -/
def IsSide (n m : ℕ) (I : Finset (Fin n)) : Prop := I = inside n m ∨ I = (inside n m)ᶜ

theorem smul_side {I : Finset (Fin n)} (hI : IsSide n m I) {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) : σ • I = I := by
  rcases hI with rfl | rfl
  · exact smul_inside h
  · ext x; rw [mem_smul_iff, mem_compl, mem_compl, mem_inside, mem_inside, (sides n m).inv_mem h x]

/-- a uniform permutation takes a `k`-subset of a side to a uniform `k`-subset -/
theorem avg_side {I : Finset (Fin n)} (hI : IsSide n m I) {B : Finset (Fin n)} (hB : B ⊆ I) (f : Finset (Fin n) → ℝ) :
    avg n m (fun σ => f (σ • B)) = 𝔼 Y ∈ powersetCard B.card I, f Y := by
  have key : ∃ a, B ∈ slice n m B.card a ∧ slice n m B.card a = powersetCard B.card I := by
    rcases hI with rfl | rfl
    · refine ⟨B.card, mem_slice.mpr ⟨rfl, by rw [inter_eq_left.mpr hB]⟩, ?_⟩
      ext X; rw [mem_slice, mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [inter_eq_left.mpr h1, h2]⟩
    · have h0 : ∀ X : Finset (Fin n), (X ∩ inside n m).card = 0 ↔ X ⊆ (inside n m)ᶜ := fun X => by
        rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, subset_compl_iff_disjoint_right]
      refine ⟨0, mem_slice.mpr ⟨rfl, (h0 B).mpr hB⟩, ?_⟩
      ext X; rw [mem_slice, mem_powersetCard, h0, and_comm]
  obtain ⟨a, h1, h2⟩ := key
  rw [avg_slice h1, h2]

/-- the average of an indicator over the `k`-subsets -/
theorem crossing_avg {I : Finset (Fin n)} (hI : IsSide n m I) {code : Fin n → ℕ} (hc : Set.InjOn code I) {M : ℕ}
    (hM0 : 0 < M) (hcM : I.image code = range M) (A : Finset (Fin n)) {a α θ s : ℝ} (hs : s = 1 ∨ s = -1) (ha : 0 ≤ a)
    (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ * (1 + 6 / (α * M)) ≤ 1) (G : Equiv.Perm (Fin n) → ℝ)
    (hG1 : ∀ σ ∈ sides n m, G σ ≤ 1)
    (hG : ∀ σ ∈ sides n m, (∀ y < M, s * ((((σ • A ∩ I).filter fun x => code x < y).card : ℝ) - (A ∩ I).card / M * y) <
      a * (1 - y / M) + α * y) → G σ ≤ 0) :
    avg n m G ≤ Real.exp (-(8 * θ * α * a)) := by
  classical
  let E : ℕ → ℕ → Prop := fun y c => a * (1 - y / M) + α * y ≤ s * (c - ((A ∩ I).card : ℕ) / M * y)
  let k := (A ∩ I).card
  let f : Finset (Fin n) → ℝ := fun Y => if Y.image code ∈ hits M E 0 0 k then 1 else 0
  have hIM : I.card = M := by rw [← card_image_of_injOn hc, hcM, card_range]
  have hsub : ∀ Y ∈ powersetCard k I, Y.image code ∈ powersetCard k (Ico 0 M) := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hY
    rw [mem_powersetCard, card_image_of_injOn (hc.mono (by exact_mod_cast h1))]
    exact ⟨by rw [← range_eq_Ico, ← hcM]; exact image_subset_image h1, h2⟩
  have h1 : avg n m G ≤ avg n m (fun σ => f (σ • (A ∩ I))) := by
    refine avg_mono fun σ hσ => ?_
    have e : σ • (A ∩ I) = σ • A ∩ I := by rw [smul_inter', smul_side hI hσ]
    simp only [f]
    split
    · exact hG1 σ hσ
    · next h =>
      refine hG σ hσ fun y hy => ?_
      by_contra h2; push Not at h2
      refine h (mem_hits.mpr ⟨hsub _ (mem_powersetCard.mpr ⟨e ▸ inter_subset_right, card_smul' _ _⟩), y, by simp [hy], ?_⟩)
      have e2 : ((σ • (A ∩ I)).image code ∩ Ico 0 y).card = ((σ • A ∩ I).filter fun x => code x < y).card := by
        rw [e, ← card_image_of_injOn (f := code) (s := (σ • A ∩ I).filter fun x => code x < y)
          (hc.mono (by intro x hx; exact (mem_inter.mp (mem_filter.mp hx).1).2))]
        congr 1; ext z; simp only [mem_inter, mem_image, mem_Ico, mem_filter]
        constructor
        · rintro ⟨⟨x, h3, rfl⟩, _, h4⟩; exact ⟨x, ⟨h3, h4⟩, rfl⟩
        · rintro ⟨x, ⟨h3, h4⟩, rfl⟩; exact ⟨⟨x, h3, rfl⟩, Nat.zero_le _, h4⟩
      show E y _
      rw [zero_add, e2]; exact h2
  refine h1.trans ?_
  rw [avg_side hI inter_subset_right, expect_eq_sum_div_card, card_powersetCard, hIM]
  have h2 : ∑ Y ∈ powersetCard (A ∩ I).card I, f Y ≤ (hits M E 0 0 k).card := by
    simp only [f]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    refine card_le_card_of_injOn (fun Y => Y.image code) (fun Y hY => (mem_filter.mp hY).2) ?_
    intro Y hY Z hZ h
    have hY' := (mem_powersetCard.mp (mem_filter.mp hY).1).1
    have hZ' := (mem_powersetCard.mp (mem_filter.mp hZ).1).1
    have : ∀ {Y Z : Finset (Fin n)}, Y ⊆ I → Z ⊆ I → Y.image code = Z.image code → Y ⊆ Z := fun {Y Z} hY hZ h x hx => by
      obtain ⟨z, h3, h4⟩ := mem_image.mp (h ▸ mem_image_of_mem code hx)
      exact hc (hZ h3) (hY hx) h4 ▸ h3
    exact subset_antisymm (this hY' hZ' h) (this hZ' hY' h.symm)
  have hk : k ≤ M := hIM ▸ card_le_card inter_subset_right
  have h3 := crossing (M := M) (k := k) hs ha hα hα1 hθ hθ1 hM0
  have h4 : (0 : ℝ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_iff₀ h4]
  exact h2.trans (h3.trans_eq (mul_comm _ _))

/-- inside, counted from the cut backwards -/
theorem inside_code (hm : m ≤ n) : Set.InjOn (fun x : Fin n => m - 1 - x.val) (inside n m) ∧
    (inside n m).image (fun x => m - 1 - x.val) = range m := by
  constructor
  · intro x hx y hy h
    rw [mem_coe, mem_inside] at hx hy; simp only at h; exact Fin.ext (by omega)
  · ext z; simp only [mem_image, mem_inside, mem_range]
    exact ⟨by rintro ⟨x, h, rfl⟩; omega, fun h => ⟨⟨m - 1 - z, by omega⟩, by simp only; omega, by simp only; omega⟩⟩

/-- outside, counted from the cut forwards -/
theorem outside_code (hm : m ≤ n) : Set.InjOn (fun x : Fin n => x.val - m) ((inside n m)ᶜ : Finset (Fin n)) ∧
    ((inside n m)ᶜ).image (fun x => x.val - m) = range (n - m) := by
  constructor
  · intro x hx y hy h
    rw [mem_coe, mem_compl, mem_inside] at hx hy; simp only at h; exact Fin.ext (by omega)
  · ext z; simp only [mem_image, mem_compl, mem_inside, mem_range]
    exact ⟨by rintro ⟨x, h, rfl⟩; omega, fun h => ⟨⟨m + z, by omega⟩, by simp only; omega, by simp only; omega⟩⟩

end Last
