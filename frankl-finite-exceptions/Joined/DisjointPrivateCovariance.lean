module

public import Joined.DisjointPrivateResize
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The two independent central-row continuations can be compared
to a disjoint draw at their final ranks by resizing one row at a
time. The remaining conditional test is bounded by one. -/
theorem disjoint_private_rank_covariance_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ}
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (i j : ℤ) (hi : |i| ≤ (M : ℤ)) (hj : |j| ≤ (M : ℤ))
      (F G : Row b.m → Row b.N → ℝ)
      (hF : ∀ U V, |F U V| ≤ 1) (hG : ∀ X Y, |G X Y| ≤ 1),
    let k (z : ℤ) := ((b.K : ℤ)+z).toNat
    let l (z : ℤ) := ((b.g : ℤ)-z).toNat
    let P := disjointPrefixResize b.K b.g (k i) (l i) F
    let Q := disjointPrefixResize b.K b.g (k j) (l j) G
    |disjointRankMean b.K b.g b.K b.g (fun U V X Y => P U V*Q X Y)-
      disjointRankMean (k i) (l i) (k j) (l j) (fun U V X Y => F U V*G X Y)| ≤
      C*(M : ℝ)/min b.K b.g := by
  obtain ⟨K₀,C,hC,H⟩ := disjoint_rank_private_resize_bound
  refine ⟨K₀,3*C,by positivity,?_⟩
  intro a b M hKM hgM hKi hgi hK₀ i j hi hj F G hF hG k l P Q
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  have hki : (k i : ℤ) = (b.K : ℤ)+i := Int.toNat_of_nonneg (by omega)
  have hli : (l i : ℤ) = (b.g : ℤ)-i := Int.toNat_of_nonneg (by omega)
  have hkj : (k j : ℤ) = (b.K : ℤ)+j := Int.toNat_of_nonneg (by omega)
  have hlj : (l j : ℤ) = (b.g : ℤ)-j := Int.toNat_of_nonneg (by omega)
  let A := disjointRankMean b.K b.g b.K b.g (fun U V X Y => P U V*Q X Y)
  let B := disjointRankMean b.K b.g (k j) (l j) (fun U V X Y => P U V*G X Y)
  let D := disjointRankMean (k i) (l i) (k j) (l j) (fun U V X Y => F U V*G X Y)
  have h₁ := H b.m b.N b.K b.g b.K b.g (k j) (l j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) P G
    (disjoint_prefix_resize_abs F hF) hG
  have hNear₁ : |A-B| ≤ C*(M : ℝ)/min b.K b.g := by
    refine h₁.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : ((max b.K (k j)-min b.K (k j) : ℕ) : ℝ) ≤ M := by
      exact_mod_cast (show max b.K (k j)-min b.K (k j) ≤ M by omega)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right h hC.le
  have h₂ := H b.m b.N (k j) (l j) b.K b.g (k i) (l i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) G F hG hF
  have hNear₂ : |B-D| ≤ 2*C*(M : ℝ)/min b.K b.g := by
    unfold B D
    rw [disjoint_rank_mean_symm (by omega : b.K ≤ b.m) (by omega : b.g ≤ b.N)
      (by omega : k j ≤ b.m) (by omega : l j ≤ b.N),
      disjoint_rank_mean_symm (by omega : k i ≤ b.m) (by omega : l i ≤ b.N)
      (by omega : k j ≤ b.m) (by omega : l j ≤ b.N)]
    simp only [mul_comm (P _ _) (G _ _),mul_comm (F _ _) (G _ _)]
    refine h₂.trans ?_
    have h := (show max b.K (k i)-min b.K (k i) ≤ M by omega)
    have hReal : (((max b.K (k i)-min b.K (k i) : ℕ) : ℝ)*C) ≤ (M : ℝ)*C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hC.le
    have hMin : (0 : ℝ) < ((min b.K b.g : ℕ) : ℝ) := by exact_mod_cast (show 0 < min b.K b.g by omega)
    have hMin' : (0 : ℝ) < ((min (k j) (l j) : ℕ) : ℝ) := by exact_mod_cast (show 0 < min (k j) (l j) by omega)
    have hDen : ((min b.K b.g : ℕ) : ℝ) ≤ 2*((min (k j) (l j) : ℕ) : ℝ) := by
      exact_mod_cast (show min b.K b.g ≤ 2*min (k j) (l j) by omega)
    refine (div_le_div_of_nonneg_right hReal hMin'.le).trans ?_
    apply (div_le_div_iff₀ hMin' hMin).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hDen
      (show 0 ≤ (M : ℝ)*C by positivity)]
  change |A-D| ≤ _
  calc
    _ ≤ |A-B|+|B-D| := abs_sub_le _ _ _
    _ ≤ C*(M : ℝ)/min b.K b.g+2*C*(M : ℝ)/min b.K b.g := add_le_add hNear₁ hNear₂
    _ = _ := by ring

end WindowRanks
