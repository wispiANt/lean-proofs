module

public import Joined.PartitionConditionalBounds
public import Joined.PartitionProductAssociation

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_single_hit {V : Finset ℕ} {k x : ℕ} (hx : x ∈ V)
    (hk : k ≤ V.card) :
    avg V k (fun P => if x ∈ P then (1 : ℝ) else 0) = k / (V.card : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp [avg_zero]
  have hv : k-1 ≤ (V.erase x).card := by rw [card_erase_of_mem hx]; omega
  have hs := avg_split (a := k-1) hx (show k-1+1 ≤ V.card by rwa [Nat.sub_add_cancel hk₀])
    (fun A => if x ∈ A then (1 : ℝ) else 0)
  rw [Nat.sub_add_cancel hk₀, Nat.cast_sub hk₀, Nat.cast_one, sub_add_cancel] at hs
  have hfirst : avg (V.erase x) (k-1) (fun A => if x ∈ insert x A then (1 : ℝ) else 0) = 1 := by
    simp only [mem_insert_self, ite_true, avg_const hv]
  have hsecond : avg (V.erase x) k (fun A => if x ∈ A then (1 : ℝ) else 0) = 0 := by
    rw [avg_congr (g := fun _ => 0)]
    · simp [avg]
    · exact fun A hA _ => ite_eq_right (fun h => (mem_erase.mp (hA h)).1 rfl)
  simpa only [hfirst,hsecond,mul_one,mul_zero,add_zero] using hs

theorem partition_double_hit {V : Finset ℕ} {k x y : ℕ} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : y ≠ x) (hk : k ≤ V.card) :
    avg V k (fun P => if x ∈ P ∧ y ∈ P then (1 : ℝ) else 0) =
      (k / (V.card : ℝ)) * ((k-1 : ℕ) / ((V.erase x).card : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp [avg_zero]
  have hv : k-1 ≤ (V.erase x).card := by rw [card_erase_of_mem hx]; omega
  have hs := avg_split (a := k-1) hx (show k-1+1 ≤ V.card by rwa [Nat.sub_add_cancel hk₀])
    (fun A => if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0)
  rw [Nat.sub_add_cancel hk₀, Nat.cast_sub hk₀, Nat.cast_one, sub_add_cancel] at hs
  have hfirst : avg (V.erase x) (k-1)
      (fun A => if x ∈ insert x A ∧ y ∈ insert x A then (1 : ℝ) else 0) =
      avg (V.erase x) (k-1) (fun A => if y ∈ A then 1 else 0) := by
    apply avg_congr
    simp [hxy]
  have hsecond : avg (V.erase x) k (fun A => if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) = 0 := by
    rw [avg_congr (g := fun _ => 0)]
    · simp [avg]
    · intro A hA _
      have hn : x ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
      simp [hn]
  rw [hfirst, hsecond, partition_single_hit (mem_erase.mpr ⟨hxy,hy⟩) hv, mul_zero, add_zero] at hs
  exact hs

/-- If the starting link is at most η, the probability that the same label
survives but its link exceeds 2η is controlled by the conditional variance. -/
theorem partition_link_bad_probability {V W : Finset ℕ} {h k l y : ℕ} {η : ℝ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hy : y ∈ V) (hη : 0 < η) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (hlink : avg (V.erase y) (k-1) (fun A => avg W l (F (insert y A))) ≤ η) :
    let φ (P Q : Finset ℕ) :=
      avg (sdiff (V.erase y) P) (k-1) (fun A => avg (sdiff W Q) l (F (insert y A)))
    ((h : ℝ)-3)^2 * (η^2 * partitionMean V W k l (fun P Q =>
      if y ∉ P ∧ 2*η < φ P Q then (1 : ℝ) else 0)) ≤ 4*η := by
  let b := avg (V.erase y) (k-1) (fun A => avg W l (F (insert y A)))
  let φ (P Q : Finset ℕ) :=
    avg (sdiff (V.erase y) P) (k-1) (fun A => avg (sdiff W Q) l (F (insert y A)))
  have hbnd := partition_link_density_after_survival hV hW hh hk hl hy F hF₀ hF₁
  change ((↑h : ℝ)-3)^2 * partitionMean V W k l (fun P Q => if y ∈ P then 0 else (φ P Q-b)^2) ≤ 4*b at hbnd
  have hpoint (P Q : Finset ℕ) :
      η^2 * (if y ∉ P ∧ 2*η < φ P Q then 1 else 0) ≤
        (if y ∈ P then 0 else (φ P Q-b)^2) := by
    by_cases hm : y ∈ P
    · simp [hm]
    · simp only [hm, not_false_eq_true, true_and, ite_false]
      split
      · rename_i hφ
        simp only [mul_one]
        exact pow_le_pow_left₀ hη.le (by change b ≤ η at hlink; linarith) 2
      · simpa using sq_nonneg (φ P Q - b)
  change ((↑h : ℝ)-3)^2 * (η^2 * _) ≤ _
  rw [← partitionMean_mul]
  exact (mul_le_mul_of_nonneg_left (partitionMean_mono hpoint) (sq_nonneg _)).trans
    (hbnd.trans (mul_le_mul_of_nonneg_left hlink (by norm_num)))

end WindowCompare
