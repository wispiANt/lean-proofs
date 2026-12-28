module

public import Joined.FrozenSplitVarianceLaw

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- The two-part aggregate conditional split is the product of the two
uniform subset choices within the two parts. -/
theorem disjoint_product_union_disintegration {n m k l k' l' : ℕ}
    (f : Row n → Row m → Row n → Row m → ℝ) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l,
      𝔼 U' ∈ Uᶜ.powersetCard k', 𝔼 V' ∈ Vᶜ.powersetCard l', f U V U' V') =
    𝔼 A ∈ slice n (k+k'), 𝔼 B ∈ slice m (l+l'),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f U V (A \ U) (B \ V) := by
  classical
  have hV (U U' : Row n) :
      (𝔼 V ∈ slice m l, 𝔼 V' ∈ Vᶜ.powersetCard l', f U V U' V') =
      𝔼 B ∈ slice m (l+l'), 𝔼 V ∈ B.powersetCard l, f U V U' (B \ V) :=
    disjoint_union_disintegration (fun V V' => f U V U' V')
  calc
    _ = 𝔼 U ∈ slice n k, 𝔼 U' ∈ Uᶜ.powersetCard k',
        𝔼 V ∈ slice m l, 𝔼 V' ∈ Vᶜ.powersetCard l', f U V U' V' := by
      exact expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = 𝔼 U ∈ slice n k, 𝔼 U' ∈ Uᶜ.powersetCard k',
        𝔼 B ∈ slice m (l+l'), 𝔼 V ∈ B.powersetCard l, f U V U' (B \ V) := by
      simp only [hV]
    _ = 𝔼 B ∈ slice m (l+l'), 𝔼 U ∈ slice n k, 𝔼 U' ∈ Uᶜ.powersetCard k',
        𝔼 V ∈ B.powersetCard l, f U V U' (B \ V) := by
      have h (U : Row n) :
          (𝔼 U' ∈ Uᶜ.powersetCard k',
            𝔼 B ∈ slice m (l+l'), 𝔼 V ∈ B.powersetCard l, f U V U' (B \ V)) =
          𝔼 B ∈ slice m (l+l'), 𝔼 U' ∈ Uᶜ.powersetCard k',
            𝔼 V ∈ B.powersetCard l, f U V U' (B \ V) := expect_comm _ _ _
      simp only [h]
      exact expect_comm _ _ _
    _ = 𝔼 B ∈ slice m (l+l'), 𝔼 A ∈ slice n (k+k'),
        𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f U V (A \ U) (B \ V) := by
      exact expect_congr rfl fun B _ =>
        disjoint_union_disintegration (fun U U' => 𝔼 V ∈ B.powersetCard l, f U V U' (B \ V))
    _ = _ := expect_comm _ _ _

/-- Freezing the union of two central rows gives the equal-size
conditional splits used in the projection variance. -/
theorem frozen_split_product_disintegration {n m k l : ℕ}
    (f : Row n → Row m → Row n → Row m → ℝ) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l,
      𝔼 U' ∈ Uᶜ.powersetCard k, 𝔼 V' ∈ Vᶜ.powersetCard l, f U V U' V') =
    𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f U V (A \ U) (B \ V) := by
  exact disjoint_product_union_disintegration f

/-- Disjoint split correlation in a pure bidegree has the product of the
two disjointness multipliers. -/
theorem frozen_split_bidegree_cross {n m k l i j : ℕ} (hk : k+k ≤ n) (hl : l+l ≤ m)
    (f : Row n → Row m → ℝ)
    (hi : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => f U V))
    (hj : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (f U)) :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f U V * f (A \ U) (B \ V)) =
      (((-1 : ℝ)^i*Last.fall n k k i)*((-1 : ℝ)^j*Last.fall m l l j))*
        (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (f U V)^2) := by
  rw [← frozen_split_product_disintegration (fun U V U' V' => f U V*f U' V')]
  have h (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      (𝔼 U' ∈ Uᶜ.powersetCard k, 𝔼 V' ∈ Vᶜ.powersetCard l, f U V*f U' V') =
      (((-1 : ℝ)^i*Last.fall n k k i)*((-1 : ℝ)^j*Last.fall m l l j))*(f U V)^2 := by
    have key := Last.level_e (I := (univ : Row n)) (I' := (univ : Row m))
      (by simpa using hk) (by simpa using hl) hi hj U hU V hV
    simp only [show univ \ U = Uᶜ from rfl,show univ \ V = Vᶜ from rfl,
      card_univ,Fintype.card_fin] at key
    simp only [← mul_expect,key]
    ring
  have hOuter (U : Row n) (hU : U ∈ slice n k) :
      (𝔼 V ∈ slice m l, 𝔼 U' ∈ Uᶜ.powersetCard k, 𝔼 V' ∈ Vᶜ.powersetCard l, f U V*f U' V') =
       𝔼 V ∈ slice m l,
       (((-1 : ℝ)^i*Last.fall n k k i)*((-1 : ℝ)^j*Last.fall m l l j))*(f U V)^2 :=
    expect_congr rfl (h U hU)
  rw [expect_congr rfl hOuter]
  simp only [← mul_expect]

end WindowRanks
