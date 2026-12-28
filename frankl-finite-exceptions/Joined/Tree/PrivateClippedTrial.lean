module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Joined.Tree.PrivateReadNesting
public import Joined.Tree.PrivateThresholds

@[expose] public section

open Finset Window

namespace WindowTree

/-- The private cutoff exists on precisely the same integer clip
as the ordinary cutoff. Nested inside and outside reads give
monotonicity without conditioning on which reserve labels occur. -/
theorem private_clipped_read_antitone {n K g M L : ℕ} (I O : Row n)
    (hd : Disjoint I O) (hs : ∀ x ∈ I, ∀ y ∈ O, x < y)
    (F : Family n) (hF : Shifted F) (hK : M ≤ K) (hg : L ≤ g)
    (A B : ℕ → Row n) (ha : Monotone A) (hb : Monotone B)
    (hI : ∀ k, A k ⊆ I) (hO : ∀ l, B l ⊆ O)
    (hcard : ∀ z ∈ Icc (-(M : ℤ)) (L : ℤ),
      (A ((K : ℤ)+z).toNat).card = ((K : ℤ)+z).toNat ∧
      (B ((g : ℤ)-z).toNat).card = ((g : ℤ)-z).toNat) :
    let P (z : ℤ) := clippedPartition F I 1 (K+g) (K-M) (K+L)
      (A ((K : ℤ)+z).toNat ∪ B ((g : ℤ)-z).toNat)
    ∀ x y, -(M : ℤ) ≤ x → x ≤ y → y ≤ L → P y → P x := by
  intro P
  apply nested_from_steps
  intro z hzl hzh hp
  have h₁ : z ∈ Icc (-(M : ℤ)) (L : ℤ) := mem_Icc.mpr ⟨hzl.le,hzh⟩
  have h₂ : z-1 ∈ Icc (-(M : ℤ)) (L : ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have he := hcard z h₁
  have he' := hcard (z-1) h₂
  exact private_nested_adjacent_passing hF I O hd hs
    (A ((K : ℤ)+z).toNat) (A ((K : ℤ)+(z-1)).toNat)
    (B ((g : ℤ)-z).toNat) (B ((g : ℤ)-(z-1)).toNat)
    (hI _) (hO _) (ha (by omega)) (hb (by omega)) (by omega) (by omega) (by omega) hp

/-- Two genuine last-passing cutoffs give a threshold
characterized by their feasible private splits. The bottom
sentinel is included in both rows. -/
theorem private_trial_continuation_sum (M L : ℕ) (P Q : ℤ → Prop) (z : ℤ)
    (hz : -(M : ℤ)-M ≤ z)
    (hP : ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L → P j → P i)
    (hQ : ∀ i j, -(M : ℤ) < i → i ≤ j → j ≤ L → Q j → Q i) :
    z ≤ lastPassing (-(M : ℤ)) (L : ℤ) P+lastPassing (-(M : ℤ)) (L : ℤ) Q ↔
      ∃ i ∈ Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M)),
        (i = -(M : ℤ) ∨ P i) ∧ (z-i = -(M : ℤ) ∨ Q (z-i)) := by
  have h := cutoff_sum_iff_passing_split (-(M : ℤ)) (L : ℤ) (-(M : ℤ)) (L : ℤ) z
    (by omega) (by omega) (by omega) P Q hP hQ
  rw [h]
  constructor
  · rintro ⟨i,hi,j,hj,he,hPi,hQj⟩
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    refine ⟨i,mem_Icc.mpr ⟨max_le hi₁ (by omega),le_min hi₂ (by omega)⟩,hPi,?_⟩
    rwa [show z-i = j by omega]
  · rintro ⟨i,hi,hPi,hQj⟩
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    refine ⟨i,mem_Icc.mpr ⟨(le_max_left (-(M : ℤ)) (z-L)).trans hi₁,
      hi₂.trans (min_le_left (L : ℤ) (z+M))⟩,z-i,mem_Icc.mpr ⟨?_,?_⟩,by omega,hPi,hQj⟩
    · have := hi₂.trans (min_le_right (L : ℤ) (z+M))
      omega
    · have := (le_max_right (-(M : ℤ)) (z-L)).trans hi₁
      omega

end WindowTree
