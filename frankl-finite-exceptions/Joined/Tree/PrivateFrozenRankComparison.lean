module

public import Joined.Tree.FrozenPrivatePositions

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Compare both private reads with the corresponding frozen split.
The left block starts at zero and the right block ends at the
aggregate boundary. Both rank errors are bounded before the stops
are selected. -/
theorem private_frozen_position_pair {m N K g M L : ℕ}
    (z i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) (L : ℤ)) (hj : z-i ∈ Icc (-(M : ℤ)) (L : ℤ))
    (hclip : L ≤ M) (hK : 8*M ≤ K) (hg : 8*M ≤ g) (hk : 0 < K) (hl : 0 < g)
    (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hI : 2*K+4*M ≤ m) (hO : 2*g+4*M ≤ N)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hδ : ρ*m ≤ (m : ℝ)-(K+M : ℕ)) (hε : η*N ≤ (N : ℝ)-(g+M : ℕ))
    (f : Row m → Row N → ℝ)
    (hbound : ∀ k l, ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hshift₁ : ∀ k l, ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ X, ∀ y ∉ X, x < y →
      f X Y ≤ f (rightShift X x y) Y)
    (hshift₂ : ∀ k l, ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ x ∈ Y, ∀ y ∉ Y, x < y →
      f X Y ≤ f X (rightShift Y x y)) :
    let KI := ((K : ℤ)+i).toNat
    let gI := ((g : ℤ)-i).toNat
    let KJ := ((K : ℤ)+(z-i)).toNat
    let gJ := ((g : ℤ)-(z-i)).toNat
    let left (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
      f (π.1 • privatePositionBlock m 0 (2*K) K KI) (π.2 • privatePositionBlock N 0 (2*g) g gI)
    let right (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
      f (π.1 • privateSuffixPositionBlock m (2*K) (2*K+M) K KJ)
        (π.2 • privateSuffixPositionBlock N (2*g) (2*g+M) g gJ)
    let frozenLeft (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
      f (orderInterval π.1.toEmbedding 0 KI) (orderInterval π.2.toEmbedding 0 gI)
    let frozenRight (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
      f (orderInterval π.1.toEmbedding KI KJ) (orderInterval π.2.toEmbedding gI gJ)
    (Finset.expect (Finset.univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
      (fun π => |left π-frozenLeft π|+|right π-frozenRight π|)) ≤
      5*(M : ℝ) * (2*Real.sqrt 2/(ρ*Real.sqrt (K-M : ℕ)) + 2*Real.sqrt 2/(η*Real.sqrt (g-M : ℕ))) := by
  intro KI gI KJ gJ left right frozenLeft frozenRight
  obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hML : (L : ℤ) ≤ M := by exact_mod_cast hclip
  have hK' : (8 : ℤ)*M ≤ K := by exact_mod_cast hK
  have hg' : (8 : ℤ)*M ≤ g := by exact_mod_cast hg
  have hKI : K-M ≤ KI ∧ KI ≤ K+M ∧ 0 < KI := by dsimp only [KI]; omega
  have hgI : g-M ≤ gI ∧ gI ≤ g+M ∧ 0 < gI := by dsimp only [gI]; omega
  have hKJ : K-M ≤ KJ ∧ KJ ≤ K+M ∧ 0 < KJ := by dsimp only [KJ]; omega
  have hgJ : g-M ≤ gJ ∧ gJ ≤ g+M ∧ 0 < gJ := by dsimp only [gJ]; omega
  have hroom (n k : ℕ) (hkn : k ≤ n) : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hleft := private_two_part_fixed_rank_test (m := m) (N := N) (k := KI) (l := gI)
    0 0 (2*K) (2*g) 0 0 K g (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hm hN hKI.2.2 hgI.2.2 ρ η hρ hη
    (by linarith only [hδ,hroom (K+M) KI hKI.2.1]) (by linarith only [hε,hroom (g+M) gI hgI.2.1])
    f (hbound _ _) (hshift₁ _ _) (hshift₂ _ _)
  have hright := private_suffix_two_part_rank_test (m := m) (N := N) (k := KJ) (l := gJ)
    (2*K) (2*g) (2*K+M) (2*g+M) (KI+KJ) (gI+gJ) K g
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hm hN hKJ.2.2 hgJ.2.2 ρ η hρ hη
    (by linarith only [hδ,hroom (K+M) KJ hKJ.2.1]) (by linarith only [hε,hroom (g+M) gJ hgJ.2.1])
    f (hbound _ _) (hshift₁ _ _) (hshift₂ _ _)
  let U := 2*Real.sqrt 2/(ρ*Real.sqrt (K-M : ℕ))
  let V := 2*Real.sqrt 2/(η*Real.sqrt (g-M : ℕ))
  have hcoef (p : ℝ) (hp : 0 < p) (n k a b : ℕ) (hk : 0 < k) (hbase : 0 < a) (hfit : a ≤ k)
      (hbound : n ≤ b) :
      (n : ℝ)*(2*Real.sqrt 2/(p*Real.sqrt k)) ≤ (b : ℝ)*(2*Real.sqrt 2/(p*Real.sqrt a)) := by
    refine (mul_le_mul_of_nonneg_right (hroom _ _ hbound) (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hroom _ _ hfit)) hp.le)
  have h₁ := hcoef ρ hρ (KI-K+((0-0)+(0-0))) KI (K-M) M hKI.2.2 (by omega) hKI.1 (by omega)
  have h₂ := hcoef η hη (gI-g+((0-0)+(0-0))) gI (g-M) M hgI.2.2 (by omega) hgI.1 (by omega)
  have h₃ := hcoef ρ hρ (2*(KJ-K)+(2*K-(KI+KJ)+(KI+KJ-2*K))) KJ (K-M) (4*M)
    hKJ.2.2 (by omega) hKJ.1 (by omega)
  have h₄ := hcoef η hη (2*(gJ-g)+(2*g-(gI+gJ)+(gI+gJ-2*g))) gJ (g-M) (4*M)
    hgJ.2.2 (by omega) hgJ.1 (by omega)
  have hrs : KI+KJ-KJ = KI := Nat.add_sub_cancel _ _
  have hrt : gI+gJ-gJ = gI := Nat.add_sub_cancel _ _
  rw [hrs,hrt] at hright
  have h₀ := add_le_add (hleft.trans (add_le_add h₁ h₂)) (hright.trans (add_le_add h₃ h₄))
  rw [expect_add_distrib]
  change _ ≤ 5*(M : ℝ)*(U+V)
  change _ ≤ (M : ℝ)*U + (M : ℝ)*V + (((4*M : ℕ) : ℝ)*U+((4*M : ℕ) : ℝ)*V) at h₀
  refine h₀.trans_eq ?_
  push_cast
  ring

end WindowTree
