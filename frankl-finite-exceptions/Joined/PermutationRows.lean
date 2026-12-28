module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Joined.Last.Pair
public import Joined.PermutationVariance
public import Joined.Window.Defs

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowCompare

private theorem all_permutations (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π ∈ Last.sides n 0 := by
  simp [Last.mem_sides]

private theorem full_permutation_average {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    Last.avg n 0 f = 𝔼 π, f π := by
  rw [Last.avg_eq]
  let e : Last.sides n 0 ≃ Equiv.Perm (Fin n) :=
    ⟨Subtype.val, fun π => ⟨π, all_permutations n π⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

private theorem card_of_disjoint_row {n d q : ℕ} {X : Fin q → Window.Row n}
    (hX : X ∈ Window.disjointRows n d q) (i : Fin q) : (X i).card = d :=
  (mem_powersetCard.mp ((mem_filter.mp hX).2.1 i)).2

theorem disjoint_row_orbit {n d q : ℕ} {B : Fin q → Window.Row n}
    (hB : B ∈ Window.disjointRows n d q) (f : (Fin q → Window.Row n) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • B)) = 𝔼 X ∈ Window.disjointRows n d q, f X := by
  classical
  rw [← full_permutation_average]
  apply Last.avg_orbit (a := B) _ hB _ f
  · intro π _ X hX
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i
      change π • X i ∈ Window.slice n d
      rw [Last.smul_eq]
      exact mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_image_of_injective _ π.injective, card_of_disjoint_row hX]⟩
    · intro i j hij
      change Disjoint (π • X i) (π • X j)
      simpa only [Last.smul_eq, disjoint_image π.injective] using (mem_filter.mp hX).2.2 i j hij
  · intro X hX
    have hi : Last.inside n 0 = ∅ := by ext x; simp
    obtain ⟨π, hπ, hmap⟩ := Last.exists_perm_sets (m := 0) B X
      (mem_filter.mp hB).2.2 (mem_filter.mp hX).2.2
      (by simp [hi])
      (fun i => by simp [hi, card_of_disjoint_row hB, card_of_disjoint_row hX])
    exact ⟨π, hπ, funext hmap⟩

def rowPosition {n d q : ℕ} (h : q * d ≤ n) (i : Fin q) : Fin d ↪ Fin n :=
  ⟨fun j => Fin.castLE h (finProdFinEquiv (i, j)), fun _ _ hij =>
    congrArg Prod.snd (finProdFinEquiv.injective (Fin.castLE_injective h hij))⟩

def positionRows {n d q : ℕ} (h : q * d ≤ n) (i : Fin q) : Window.Row n :=
  univ.map (rowPosition h i)

theorem position_rows_mem {n d q : ℕ} (h : q * d ≤ n) :
    positionRows h ∈ Window.disjointRows n d q := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp [positionRows]⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨u, _, hu⟩ := mem_map.mp hxi
    obtain ⟨v, _, hv⟩ := mem_map.mp hxj
    have he : (i, u) = (j, v) :=
      finProdFinEquiv.injective ((Fin.castLEEmb h).injective (hu.trans hv.symm))
    exact hij (congrArg Prod.fst he)

noncomputable def rowCoefficients {n q : ℕ} (B : Fin q → Window.Row n)
    (a : Fin q → ℝ) (x : Fin n) : ℝ :=
  ∑ i, if x ∈ B i then a i else 0

theorem row_coefficients_bound {n d q : ℕ} {B : Fin q → Window.Row n}
    (hB : B ∈ Window.disjointRows n d q) (a : Fin q → ℝ) {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ i, |a i| ≤ A) (x : Fin n) :
    |rowCoefficients B a x| ≤ A := by
  classical
  by_cases hx : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := hx
    have hh (j : Fin q) (hj : j ≠ i) : x ∉ B j :=
      fun h => disjoint_left.mp ((mem_filter.mp hB).2.2 j i hj) h hi
    unfold rowCoefficients
    rw [sum_eq_single i (fun j _ hj => if_neg (hh j hj)) (by simp), if_pos hi]
    exact hA i
  · simpa [rowCoefficients, not_exists.mp hx] using hA₀

theorem permutation_score_rows {n q : ℕ} (B : Fin q → Window.Row n)
    (a : Fin q → ℝ) (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permutationScore (rowCoefficients B a) b π = ∑ i, a i * Window.score b ((π • B) i) := by
  simp only [permutationScore, rowCoefficients, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ x, (if x ∈ B i then a i else 0) * b (π x)) = a i * Window.score b (π • B i)
  rw [Window.score, Last.smul_eq, sum_image (fun x _ y _ h => π.injective h), mul_sum]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

end WindowCompare
