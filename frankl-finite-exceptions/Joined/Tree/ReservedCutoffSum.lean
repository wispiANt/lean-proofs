module

public import Joined.Tree.PrivateClippedTrial
public import Joined.Tree.ReservedActualTrial

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowTree

/-- The sum of the two actual reserved last-passing cutoffs. -/
noncomputable def reservedCutoffSum {m N n : ℕ} (A : CompletedOrderData m N n)
    (p : OrderPair m N) : ℤ :=
  let test (X : Row m) (Y : Row N) := clippedPartition A.family (univ.map A.inside)
    1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (X.map A.inside ∪ Y.map A.outside)
  let left (i : ℤ) := test (p.1 • privatePositionBlock m 0 (2*A.K) A.K ((A.K : ℤ)+i).toNat)
    (p.2 • privatePositionBlock N 0 (2*A.g) A.g ((A.g : ℤ)-i).toNat)
  let right (i : ℤ) := test (p.1 • privateSuffixPositionBlock m (2*A.K) (2*A.K+A.M) A.K ((A.K : ℤ)+i).toNat)
    (p.2 • privateSuffixPositionBlock N (2*A.g) (2*A.g+A.M) A.g ((A.g : ℤ)-i).toNat)
  lastPassing (-(A.M : ℤ)) A.L left + lastPassing (-(A.M : ℤ)) A.L right

/-- The two reserved cutoffs have the original clip bounds. -/
theorem reserved_cutoff_sum_in_clip {m N n : ℕ} (A : CompletedOrderData m N n) (p : OrderPair m N) :
    reservedCutoffSum A p ∈ Icc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L) := by
  unfold reservedCutoffSum
  dsimp only
  exact mem_Icc.mpr ⟨by
    have h := lastPassing_bounds (show -(A.M : ℤ) ≤ A.L by omega)
    rw [sub_eq_add_neg]
    exact add_le_add (h _).1 (h _).1,by
    have h := lastPassing_bounds (show -(A.M : ℤ) ≤ A.L by omega)
    exact add_le_add (h _).2 (h _).2⟩

private theorem reserved_position_card {m k M u : ℕ} (hK : M ≤ k)
    (hroom : 2*k+4*M ≤ m) (hu : k-M ≤ u ∧ u ≤ k+M) :
    (privatePositionBlock m 0 (2*k) k u).card = u ∧
      (privateSuffixPositionBlock m (2*k) (2*k+M) k u).card = u := by
  have h₁ := private_block_read_distance (m := m) 0 (2*k) k u 0
    (by omega) (by omega) (by omega) (by omega)
  have h₂ := private_suffix_read_distance (m := m) (2*k) (2*k+M) k u (2*k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨(mem_powersetCard.mp h₁.1).2,(mem_powersetCard.mp h₂.1).2⟩

set_option maxHeartbeats 900000 in
/-- The reserved threshold tests exactly the sum of the two actual
clipped cutoffs, including their bottom sentinels. -/
theorem reserved_cutoff_sum_threshold {m N n : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) (hclip : A.L ≤ A.M) (hK : A.M ≤ A.K) (hg : A.M ≤ A.g)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N)
    (p : OrderPair m N) (z : ℤ) (hz : -(A.M : ℤ)-A.M ≤ z) :
    let test (X : Row m) (Y : Row N) := clippedPartition A.family (univ.map A.inside)
      1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (X.map A.inside ∪ Y.map A.outside)
    z ≤ reservedCutoffSum A p ↔ reservedPairPassing A.K A.g A.M A.L test p z := by
  intro test
  let I := univ.map A.inside
  let O := univ.map A.outside
  let X (u : ℕ) := (p.1 • privatePositionBlock m 0 (2*A.K) A.K u).map A.inside
  let Y (u : ℕ) := (p.2 • privatePositionBlock N 0 (2*A.g) A.g u).map A.outside
  let X' (u : ℕ) := (p.1 • privateSuffixPositionBlock m (2*A.K) (2*A.K+A.M) A.K u).map A.inside
  let Y' (u : ℕ) := (p.2 • privateSuffixPositionBlock N (2*A.g) (2*A.g+A.M) A.g u).map A.outside
  have mono (S : ℕ → Row m) (h : Monotone S) :
      Monotone (fun u => (p.1 • S u).map A.inside) :=
    fun _ _ huv => map_subset_map.mpr (smul_finset_subset_smul_finset (h huv))
  have mono' (S : ℕ → Row N) (h : Monotone S) :
      Monotone (fun u => (p.2 • S u).map A.outside) :=
    fun _ _ huv => map_subset_map.mpr (smul_finset_subset_smul_finset (h huv))
  have hX : Monotone X := mono _ private_prefix_read_mono
  have hY : Monotone Y := mono' _ private_prefix_read_mono
  have hX' : Monotone X' := mono _ (private_suffix_read_mono (by omega))
  have hY' : Monotone Y' := mono' _ (private_suffix_read_mono (by omega))
  have hcard (o : ℤ) (ho : o ∈ Icc (-(A.M : ℤ)) (A.L : ℤ)) :
      let k := ((A.K : ℤ)+o).toNat
      let l := ((A.g : ℤ)-o).toNat
      (X k).card = k ∧ (Y l).card = l ∧ (X' k).card = k ∧ (Y' l).card = l := by
    intro k l
    obtain ⟨hb,ht⟩ := mem_Icc.mp ho
    have hk : A.K-A.M ≤ k ∧ k ≤ A.K+A.M := by dsimp [k]; omega
    have hl : A.g-A.M ≤ l ∧ l ≤ A.g+A.M := by dsimp [l]; omega
    obtain ⟨hka,hkb⟩ := reserved_position_card hK hI hk
    obtain ⟨hla,hlb⟩ := reserved_position_card hg hO hl
    simp only [X,Y,X',Y',card_map,card_smul_finset,hka,hla,hkb,hlb,and_self]
  let P (o : ℤ) := clippedPartition A.family I 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
    (X ((A.K : ℤ)+o).toNat ∪ Y ((A.g : ℤ)-o).toNat)
  let Q (o : ℤ) := clippedPartition A.family I 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
    (X' ((A.K : ℤ)+o).toNat ∪ Y' ((A.g : ℤ)-o).toNat)
  have hn := private_clipped_read_antitone I O hd hsep A.family hF hK (hclip.trans hg)
    X Y hX hY (fun _ => map_subset_map.mpr (subset_univ _)) (fun _ => map_subset_map.mpr (subset_univ _))
    (fun z hz => ⟨(hcard z hz).1,(hcard z hz).2.1⟩)
  have hn' := private_clipped_read_antitone I O hd hsep A.family hF hK (hclip.trans hg)
    X' Y' hX' hY' (fun _ => map_subset_map.mpr (subset_univ _)) (fun _ => map_subset_map.mpr (subset_univ _))
    (fun z hz => (hcard z hz).2.2)
  exact private_trial_continuation_sum A.M A.L P Q z hz
    (fun i j hi hij hj => hn i j hi.le hij hj) (fun i j hi hij hj => hn' i j hi.le hij hj)

end WindowTree
