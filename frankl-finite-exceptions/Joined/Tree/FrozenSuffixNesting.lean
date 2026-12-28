module

public import Joined.Tree.OppositeOrder
public import Joined.Tree.PrivateReadNesting

@[expose] public section

open Finset Window

namespace WindowTree

private theorem order_suffix_interval_at_end {m n : ℕ} (σ : Fin m ↪ Fin n)
    (start len : ℕ) (h : start+len = m) : orderInterval σ start len = orderSuffix σ len := by
  unfold orderInterval orderSuffix
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  have hj := j.isLt
  omega

private theorem order_suffix_mono {m n : ℕ} (σ : Fin m ↪ Fin n) :
    Monotone (orderSuffix σ) := by
  intro a b hab
  unfold orderSuffix
  refine map_subset_map.mpr ?_
  intro x hx
  obtain ⟨_,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,(Nat.sub_le_sub_left hab m).trans hh⟩

private theorem order_suffix_le_part {m n : ℕ} (σ : Fin m ↪ Fin n) (s : ℕ) :
    orderSuffix σ s ⊆ univ.map σ := map_subset_map.mpr (filter_subset _ _)

set_option maxHeartbeats 750000 in
/-- In a frozen aggregate, increasing the first split makes the
partner test easier. Its two parts are opposite suffix reads
at a common endpoint, and the artificial bottom is preserved. -/
theorem actual_frozen_partner_nested {n K g M L : ℕ} (z : ℤ)
    (σ : Fin (2*(K : ℤ)+z).toNat ↪ Fin n) (τ : Fin (2*(g : ℤ)-z).toNat ↪ Fin n)
    (I O : Row n) (hI : univ.map σ ⊆ I) (hO : univ.map τ ⊆ O)
    (hd : Disjoint I O) (hs : ∀ x ∈ I, ∀ y ∈ O, x < y) (F : Family n) (hF : Shifted F)
    (hK : M ≤ K) (hg : L ≤ g) :
    let test := clippedPartition F I 1 (K+g) (K-M) (K+L)
    ∀ i j, max (-(M : ℤ)) (z-L) ≤ i → i ≤ j → j ≤ min (L : ℤ) (z+M) →
      (z-i = -(M : ℤ) ∨
        test (chainBlock σ τ ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i))) →
      (z-j = -(M : ℤ) ∨
        test (chainBlock σ τ ((K : ℤ)+j).toNat ((g : ℤ)-j).toNat K g (z-j))) := by
  intro test
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min (L : ℤ) (z+M)
  let X (i : ℤ) := orderSuffix σ ((K : ℤ)+i).toNat
  let Y (i : ℤ) := orderSuffix τ ((g : ℤ)-i).toNat
  have hfit (u : ℤ) (hu : u ∈ Icc lo hi) :
      -(M : ℤ) ≤ u ∧ u ≤ L ∧ -(M : ℤ) ≤ z-u ∧ z-u ≤ L := by
    obtain ⟨hl,hh⟩ := mem_Icc.mp hu
    have hp := (le_max_left (-(M : ℤ)) (z-L)).trans hl
    have hq := (le_max_right (-(M : ℤ)) (z-L)).trans hl
    have hr := hh.trans (min_le_left (L : ℤ) (z+M))
    have ht := hh.trans (min_le_right (L : ℤ) (z+M))
    omega
  have hneg (u : ℤ) (hu : u ∈ Icc lo hi) : z-u ∈ Icc lo hi := by
    obtain ⟨ha,hb,hc,hd⟩ := hfit u hu
    exact mem_Icc.mpr ⟨max_le hc (by omega),le_min hd (by omega)⟩
  have hend (u : ℤ) (hu : u ∈ Icc lo hi) :
      ((K : ℤ)+u).toNat+((K : ℤ)+(z-u)).toNat = (2*(K : ℤ)+z).toNat ∧
      ((g : ℤ)-u).toNat+((g : ℤ)-(z-u)).toNat = (2*(g : ℤ)-z).toNat := by
    obtain ⟨ha,hb,hc,hd⟩ := hfit u hu
    constructor <;> omega
  have hread (u : ℤ) (hu : u ∈ Icc lo hi) :
      chainBlock σ τ ((K : ℤ)+u).toNat ((g : ℤ)-u).toNat K g (z-u) = X (z-u) ∪ Y (z-u) := by
    unfold chainBlock X Y
    rw [order_suffix_interval_at_end _ _ _ (hend u hu).1,order_suffix_interval_at_end _ _ _ (hend u hu).2]
  have hcard (u : ℤ) (hu : u ∈ Icc lo hi) :
      (X u).card = ((K : ℤ)+u).toNat ∧ (Y u).card = ((g : ℤ)-u).toNat := by
    have he := hend u hu
    dsimp only [X,Y]
    rw [orderSuffix_eq_reversed_prefix,orderSuffix_eq_reversed_prefix]
    exact ⟨orderPrefix_card _ (by omega),orderPrefix_card _ (by omega)⟩
  have hnest : ∀ u v, lo ≤ u → u ≤ v → v ≤ hi → test (X v∪Y v) → test (X u∪Y u) := by
    apply nested_from_steps
    intro u hu hhi hp
    have h₁ := mem_Icc.mpr ⟨hu.le,hhi⟩
    have h₂ : u-1 ∈ Icc lo hi := mem_Icc.mpr ⟨by omega,by omega⟩
    have hc₁ := hcard u h₁
    have hc₂ := hcard (u-1) h₂
    have hl := (hfit (u-1) h₂).1
    have hh := (hfit u h₁).2.1
    have hleft : X (u-1) ⊆ X u := order_suffix_mono σ (by omega)
    have hright : Y u ⊆ Y (u-1) := order_suffix_mono τ (by omega)
    exact private_nested_adjacent_passing hF I O hd hs (X u) (X (u-1)) (Y u) (Y (u-1))
      ((order_suffix_le_part σ _).trans hI) ((order_suffix_le_part τ _).trans hO)
      hleft hright (by omega) (by omega) (by omega) hp
  intro i j hli hij hjh hp
  have hi₀ : i ∈ Icc lo hi := mem_Icc.mpr ⟨hli,hij.trans hjh⟩
  have hj : j ∈ Icc lo hi := mem_Icc.mpr ⟨hli.trans hij,hjh⟩
  rcases hp with he | hp
  · exact Or.inl (by have := (hfit j hj).2.2.1; omega)
  · rw [hread i hi₀] at hp
    rw [hread j hj]
    exact Or.inr (hnest _ _ (mem_Icc.mp (hneg j hj)).1 (by omega) (mem_Icc.mp (hneg i hi₀)).2 hp)

end WindowTree
