module

public import FixedProof.LayerDirection
public import FixedProof.Last.Cutoff

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The uniform-slice mean decomposes into rank weights and the
uniform chain mean at each rank. -/
theorem weight_sum_slice {n m d : ℕ} (hdm : d + m ≤ n) (g : Finset (Fin n) → ℝ) :
    (∑ a ∈ range (d + 1), weight n d m a * avg n m (fun σ => g (chain m d σ a))) =
      Locate.E d g := by
  have hm : m ≤ n := by omega
  rw [uniform_slice_layers (m := m)]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ d := by have := mem_range.mp ha; omega
  by_cases am : a ≤ m
  · have hstart := start_mem_slice (a := a) hm am ha' (by omega)
    have eq : avg n m (fun σ => g (chain m d σ a)) = 𝔼 X ∈ slice n m d a, g X := by
      simpa only [chain_eq] using avg_slice hstart g
    have nonempty : (slice n m d a).Nonempty := ⟨_, hstart⟩
    have card0 : ((slice n m d a).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nonempty).ne'
    have eqWeight : weight n d m a = (slice n m d a).card / (n.choose d : ℝ) := by
      unfold weight
      rw [ite_eq_left ha', card_slice hm ha', Nat.cast_mul]
    rw [eq, eqWeight, expect_eq_sum_div_card]
    field_simp
  · have empty : slice n m d a = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun X hx => am ?_
      calc
        a = (X ∩ inside n m).card := (mem_slice.mp hx).2.symm
        _ ≤ (inside n m).card := card_le_card inter_subset_right
        _ = m := card_inside hm
    rw [empty, sum_empty, zero_div, weight_zero (Or.inl (lt_of_not_ge am)), zero_mul]

/-- Every nonnegative statistic on the uniform slice dominates the
total of the weighted chain statistics on an admissible signed clip. -/
theorem weight_sum_clip_le_slice {n m d K B L : ℕ} (hdm : d + m ≤ n)
    (hB : B ≤ K) (hL : K + L ≤ d) (g : Finset (Fin n) → ℝ) (hg : ∀ X, 0 ≤ g X) :
    (∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), weight n d m (rank K j) *
      avg n m (fun σ => g (chain m d σ (rank K j)))) ≤ Locate.E d g := by
  let J := Ioc (-(B : ℤ)) (L : ℤ)
  let R := range (d + 1)
  let f (a : ℕ) := weight n d m a * avg n m (fun σ => g (chain m d σ a))
  have hfit (j : ℤ) (hj : j ∈ J) : (rank K j : ℤ) = K + j := by
    obtain ⟨_, _⟩ := mem_Ioc.mp hj
    unfold rank
    omega
  have hb : (∑ j ∈ J, f (rank K j)) ≤ ∑ a ∈ R, f a := by
    apply sum_le_sum_of_injOn (rank K)
    · intro j hj k hk eq
      have ej := hfit j hj
      have ek := hfit k hk
      omega
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      have h := hfit j hj
      have hi := (mem_Ioc.mp hj).2
      exact mem_range.mpr (by omega)
    · exact fun _ _ => le_rfl
    · exact fun a _ _ => mul_nonneg (weight_nonneg _ _ _ _) (avg_nonneg fun _ _ => hg _)
  exact hb.trans_eq (weight_sum_slice hdm g)

/-- Averaging a weighted residual charge on good chains preserves the
original-family defect budget. On the exceptional chains only their
weighted residual is needed. -/
theorem residual_average_of_charge {n m d K B L : ℕ} (hdm : d + m ≤ n)
    (hB : B ≤ K) (hL : K + L ≤ d)
    (defect : Finset (Fin n) → ℝ) (hd : ∀ X, 0 ≤ defect X)
    (good : Equiv.Perm (Fin n) → Prop) [DecidablePred good]
    (E V : Equiv.Perm (Fin n) → ℝ) (hV : ∀ σ, 0 ≤ V σ)
    {C : ℝ} (hC : 0 ≤ C)
    (point : ∀ σ ∈ sides n m, good σ →
      E σ ≤ V σ + C * ∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ),
        weight n d m (rank K j) * defect (chain m d σ (rank K j))) :
    avg n m E ≤ avg n m V + C * Locate.E d defect +
      avg n m (fun σ => if good σ then 0 else E σ) := by
  let g (j : ℤ) (σ : Equiv.Perm (Fin n)) := weight n d m (rank K j) * defect (chain m d σ (rank K j))
  have g0 (σ : Equiv.Perm (Fin n)) (j : ℤ) : 0 ≤ g j σ :=
    mul_nonneg (weight_nonneg _ _ _ _) (hd _)
  calc
    _ ≤ avg n m (fun σ => V σ + C * (∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), g j σ) +
        if good σ then 0 else E σ) := by
      refine avg_mono fun σ hσ => ?_
      by_cases h : good σ
      · rw [ite_eq_left h, add_zero]
        exact point σ hσ h
      · rw [ite_eq_right h]
        exact le_add_of_nonneg_left (add_nonneg (hV σ) (mul_nonneg hC (sum_nonneg fun j _ => g0 σ j)))
    _ ≤ _ := by
      rw [avg_add, avg_add, avg_mul, avg_sum]
      simp only [g, avg_mul]
      gcongr
      exact weight_sum_clip_le_slice hdm hB hL defect hd

end Last
