module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.Last.Pair

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowCompare

/-- The §2.8 inequality, written on a population cut into two large parts.
A uniform permutation preserving the cut gives the uniform orbit of the
fixed disjoint pair. The functions may have any values in [0,1]. -/
theorem exclusive_on_cut {n m : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hm : 18432 ≤ m) (hn : 18432 ≤ n - m)
    (ak : 5 * (A ∩ Last.inside n m).card ≤ m)
    (al : 5 * (A \ Last.inside n m).card ≤ n - m)
    (bk : 5 * (B ∩ Last.inside n m).card ≤ m)
    (bl : 5 * (B \ Last.inside n m).card ≤ n - m)
    (f g : Finset (Fin n) → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    Last.avg n m (fun σ => f (σ • A) * g (σ • B)) ≤
      2 * (Last.avg n m (fun σ => f (σ • A))) ^ (3 / 4 : ℝ) *
        (Last.avg n m (fun σ => g (σ • B))) ^ (1 / 2 : ℝ) := by
  let p := Last.avg n m (fun σ => f (σ • A))
  let q := Last.avg n m (fun σ => g (σ • B))
  have hp : 0 ≤ p := Last.avg_nonneg fun σ _ => (hf (σ • A)).1
  have hq : 0 ≤ q := Last.avg_nonneg fun σ _ => (hg (σ • B)).1
  have h := Last.pair_bound hAB hm hn (by omega) (by omega) (by omega) (by omega) f g hf hg
  change _ ^ 4 ≤ 16 * p ^ 3 * q ^ 2 at h
  have hp4 : (p ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = p ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  have hq4 : (q ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = q ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  change _ ≤ 2 * p ^ (3 / 4 : ℝ) * q ^ (1 / 2 : ℝ)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  simpa only [mul_pow, hp4, hq4, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using h


private theorem disjoint_cut_orbit {n m : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (F : Finset (Fin n) × Finset (Fin n) → ℝ) :
    Last.avg n m (fun σ => F (σ • A, σ • B)) =
      𝔼 XY ∈ (Last.slice n m A.card (A ∩ Last.inside n m).card ×ˢ
        Last.slice n m B.card (B ∩ Last.inside n m).card).filter
          (fun XY => Disjoint XY.1 XY.2), F XY := by
  classical
  have ha : A ∈ Last.slice n m A.card (A ∩ Last.inside n m).card :=
    Last.mem_slice.mpr ⟨rfl, rfl⟩
  have hb : B ∈ Last.slice n m B.card (B ∩ Last.inside n m).card :=
    Last.mem_slice.mpr ⟨rfl, rfl⟩
  apply Last.avg_orbit (a := (A, B))
  · intro σ hσ XY hXY
    obtain ⟨hs, hd⟩ := mem_filter.mp hXY
    obtain ⟨hx, hy⟩ := mem_product.mp hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Last.smul_slice hσ hx, Last.smul_slice hσ hy⟩,
      by
        change Disjoint (σ • XY.1) (σ • XY.2)
        rw [Last.smul_eq, Last.smul_eq]
        exact (disjoint_image σ.injective).2 hd⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hAB⟩
  · rintro ⟨X,Y⟩ hXY
    obtain ⟨hs, hd⟩ := mem_filter.mp hXY
    obtain ⟨hx, hy⟩ := mem_product.mp hs
    let a (i : Bool) := if i then B else A
    let b (i : Bool) := if i then Y else X
    obtain ⟨σ,hσ,hmap⟩ := Last.exists_perm_sets a b
      (by intro i j hij; cases i <;> cases j <;> simp_all [a, disjoint_comm])
      (by intro i j hij; cases i <;> cases j <;> simp_all [b, disjoint_comm])
      (by
        intro i
        cases i
        · simpa [a, b] using (Last.mem_slice.mp hx).2.symm
        · simpa [a, b] using (Last.mem_slice.mp hy).2.symm)
      (by
        intro i
        cases i
        · simpa [a, b, Last.card_sdiff_inside ha] using (Last.card_sdiff_inside hx).symm
        · simpa [a, b, Last.card_sdiff_inside hb] using (Last.card_sdiff_inside hy).symm)
    exact ⟨σ, hσ, Prod.ext (hmap false) (hmap true)⟩

/-- The exclusive-colour bound for a uniform disjoint pair on two large
parts, with the parts specified by a cut in the label order. -/
theorem exclusive_disjoint_cut {n m : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hm : 18432 ≤ m) (hn : 18432 ≤ n - m)
    (ak : 5 * (A ∩ Last.inside n m).card ≤ m)
    (al : 5 * (A \ Last.inside n m).card ≤ n - m)
    (bk : 5 * (B ∩ Last.inside n m).card ≤ m)
    (bl : 5 * (B \ Last.inside n m).card ≤ n - m)
    (f g : Finset (Fin n) → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    let S := Last.slice n m A.card (A ∩ Last.inside n m).card
    let T := Last.slice n m B.card (B ∩ Last.inside n m).card
    (𝔼 XY ∈ (S ×ˢ T).filter (fun XY => Disjoint XY.1 XY.2), f XY.1 * g XY.2) ≤
      2 * (𝔼 X ∈ S, f X) ^ (3/4 : ℝ) * (𝔼 Y ∈ T, g Y) ^ (1/2 : ℝ) := by
  have h := exclusive_on_cut hAB hm hn ak al bk bl f g hf hg
  rw [Last.avg_slice (Last.mem_slice.mpr ⟨rfl, rfl⟩) f,
    Last.avg_slice (Last.mem_slice.mpr ⟨rfl, rfl⟩) g] at h
  have he := disjoint_cut_orbit (m := m) A B hAB (fun XY => f XY.1 * g XY.2)
  simp only at he
  rw [he] at h
  exact h

end WindowCompare
