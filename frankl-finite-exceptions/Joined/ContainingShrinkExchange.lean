module

public import Joined.AvoidingAdditionMixture
public import Joined.FieldDeletionSwaps
public import Joined.HiddenPartTower
public import Joined.HiddenPartUniformDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A uniform containing aggregate of size k+1 is obtained by adding
one uniformly sampled unused label to the size-k containing aggregate. -/
theorem containing_grow_one {n k : ℕ} (X : Row n) (hX : X.card ≤ k) (hk : k < n)
    (F : Row n → ℝ) :
    (𝔼 A ∈ (slice n k).filter (X ⊆ ·), 𝔼 y ∈ Aᶜ, F (insert y A)) =
      𝔼 B ∈ (slice n (k+1)).filter (X ⊆ ·), F B := by
  classical
  rw [expect_supersets_by_extensions X rfl hX,expect_supersets_by_extensions X rfl (by omega)]
  have hD : k-X.card < Xᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  have hNext : k+1-X.card = k-X.card+1 := by omega
  rw [hNext]
  have H (A : Row n) :
      (𝔼 y ∈ (X ∪ A)ᶜ, F (insert y (X ∪ A))) =
      𝔼 y ∈ Xᶜ \ A, F (X ∪ insert y A) := by
    have hSet : (X ∪ A)ᶜ = Xᶜ \ A := by ext y; simp
    rw [hSet]
    exact expect_congr rfl fun y _ => congrArg F (by ext z; simp)
  simp only [H]
  exact expect_grow_population Xᶜ hD (fun A => F (X ∪ A))

private theorem delete_after_add_exchange {n : ℕ} (A : Row n) (hA : Aᶜ.Nonempty)
    (F : Row n → ℝ) :
    (𝔼 y ∈ Aᶜ, 𝔼 x ∈ insert y A, F ((insert y A).erase x)) =
      (F A+∑ x ∈ A, 𝔼 y ∈ Aᶜ, F (rightShift A x y))/((A.card : ℝ)+1) := by
  have H (y : Fin n) (hy : y ∈ Aᶜ) :
      (𝔼 x ∈ insert y A, F ((insert y A).erase x)) =
      (F A+∑ x ∈ A, F (rightShift A x y))/((A.card : ℝ)+1) := by
    have hy' : y ∉ A := mem_compl.mp hy
    rw [expect_eq_sum_div_card,sum_insert hy',erase_insert hy',card_insert_of_notMem hy',
      Nat.cast_add,Nat.cast_one]
    congr 1
    apply congrArg (fun t : ℝ => F A+t)
    exact sum_congr rfl fun x hx => by
      have hxy : x ≠ y := fun h => hy' (h ▸ hx)
      rw [erase_insert_of_ne hxy.symm]
      rfl
  rw [expect_congr rfl H,← expect_div,expect_add_distrib,expect_const hA,expect_sum_comm]

/-- Shrinking a uniform containing aggregate by one label has exactly
the lazy exchange kernel on its preceding ideal containing law. -/
theorem containing_shrink_exchange {n k : ℕ} (X : Row n) (hX : X.card ≤ k) (hk : k < n)
    (F : Row n → ℝ) :
    (𝔼 B ∈ (slice n (k+1)).filter (X ⊆ ·), 𝔼 x ∈ B, F (B.erase x)) =
    𝔼 A ∈ (slice n k).filter (X ⊆ ·),
      (F A+∑ x ∈ A, 𝔼 y ∈ Aᶜ, F (rightShift A x y))/((k : ℝ)+1) := by
  rw [← containing_grow_one X hX hk (fun B => 𝔼 x ∈ B, F (B.erase x))]
  apply expect_congr rfl
  intro A hA
  have hCard := (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hNA : Aᶜ.Nonempty := by rw [← card_pos,card_compl,Fintype.card_fin,hCard]; omega
  rw [delete_after_add_exchange A hNA F,hCard]

/-- In one slice degree the relative error of the ideal containment
law after a shrinking step is precisely the lazy exchange multiplier. -/
theorem containing_shrink_degree_error {n k j : ℕ} (X : Row n)
    (hX : X.card ≤ k) (hk₀ : 0 < k) (hk : k < n)
    (F : Row n → ℝ) (hF : Last.Level (univ : Row n) k j F) :
    (𝔼 B ∈ (slice n (k+1)).filter (X ⊆ ·), 𝔼 x ∈ B, F (B.erase x)) -
      (𝔼 A ∈ (slice n k).filter (X ⊆ ·), F A) =
      (-((j : ℝ)*(n-j+1)/(((k : ℝ)+1)*(n-k))))*
        (𝔼 A ∈ (slice n k).filter (X ⊆ ·), F A) := by
  rw [containing_shrink_exchange X hX hk F]
  have h (A : Row n) (hA : A ∈ (slice n k).filter (X ⊆ ·)) :
      (F A+∑ x ∈ A, 𝔼 y ∈ Aᶜ, F (rightShift A x y))/((k : ℝ)+1) =
      (1-((j : ℝ)*(n-j+1)/(((k : ℝ)+1)*(n-k))))*F A := by
    have hE := Last.level_b hk₀ (by simpa using hk) hF A (mem_filter.mp hA).1
    have hCard := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have he : Aᶜ.card = n-k := by rw [card_compl,Fintype.card_fin,hCard]
    change (∑ x ∈ A, ∑ y ∈ Aᶜ, F (rightShift A x y)) /
      ((A.card : ℝ)*(Aᶜ.card : ℝ)) =
      (1-(j : ℝ)*(((univ : Row n).card : ℝ)-j+1) /
        ((k : ℝ)*(((univ : Row n).card : ℝ)-k)))*F A at hE
    rw [hCard,he,card_univ,Fintype.card_fin] at hE
    have hK : (k : ℝ) ≠ 0 := by exact_mod_cast hk₀.ne'
    have hN : ((n-k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-k ≠ 0 by omega)
    have H := (div_eq_iff (mul_ne_zero hK hN)).mp hE
    simp only [expect_eq_sum_div_card,he,← sum_div,H,Nat.cast_sub hk.le]
    have hN' : (n : ℝ)-(k : ℝ) ≠ 0 := by rwa [← Nat.cast_sub hk.le]
    field_simp
    ring
  rw [expect_congr rfl h,← mul_expect]
  ring

end WindowRanks
