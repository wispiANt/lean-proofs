module

public import Joined.Tree.BlockNesting
public import Joined.Tree.DesignatedTests

@[expose] public section

open Finset Window

namespace WindowTree

/-- The completed-group test remains nested along the actual free
order after a prescribed set is restored at every rank. -/
theorem designated_chainBlock_nesting {m N n rows d upper budget K g : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hD : Shifted D) (F : Row n)
    (hF : Disjoint ((univ.map σ) ∪ (univ.map τ)) F)
    (s u : ℕ) (lo hi : ℤ)
    (hsize : ∀ z ∈ Ioc lo hi, 0 ≤ (K : ℤ)+z ∧ (s : ℤ)+K+z ≤ m ∧
      0 ≤ (g : ℤ)-z ∧ (u : ℤ)+g-z ≤ N) :
    let pass z := upperRankRepair D (univ.map σ) rows d upper budget
      (chainBlock σ τ s u K g z ∪ F)
    ∀ z t, lo < z → z ≤ t → t ≤ hi → pass t → pass z := by
  intro pass z t hz hzt hthi
  have hstep (i : ℤ) (hli : lo < i) (hih : i ≤ hi)
      (hpass : i = lo ∨ pass i) : i-1 = lo ∨ pass (i-1) := by
    by_cases h : i-1 = lo
    · exact Or.inl h
    · have hi₀ := hsize (i-1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have hi₁ := hsize i (mem_Ioc.mpr ⟨hli,hih⟩)
      obtain ⟨x,hx,y,hy,hx',hy',h⟩ := chainBlock_adjacent_exchange σ τ hd s u K g i
        hi₀.1 hi₁.2.1 hi₁.2.2.1 hi₀.2.2.2
      have hxF : x ∉ F := fun hm => disjoint_left.mp hF (mem_union_left _ hx) hm
      have hyF : y ∉ F := fun hm => disjoint_left.mp hF (mem_union_right _ hy) hm
      apply Or.inr
      change upperRankRepair D (univ.map σ) rows d upper budget (chainBlock σ τ s u K g (i-1) ∪ F)
      rw [h]
      obtain hp := hpass.resolve_left (by omega)
      exact designated_group_test_shift (K := upper) (L := 0) hD hx' hy' hxF hyF
        (hsep x hx y hy) (fun _ => hx) (by simpa using hp)
  have h := nested_from_steps lo hi (fun z => z = lo ∨ pass z) hstep z t hz.le hzt hthi
  exact fun ht => (h (Or.inr ht)).resolve_left (by omega)

/-- A non-root merge restores the prescribed labels after the free
blocks are joined. Its real repair budget is the sum of the budgets
of the two children, even if the two free outside sizes differ. -/
theorem designated_greedy_block_certificate {m N n a b d upper J q : ℕ}
    {D : Family n} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (F G : Row n)
    (hFG : Disjoint F G)
    (hfree : Disjoint ((univ.map σ) ∪ (univ.map τ)) (F ∪ G))
    (K₁ g₁ K₂ g₂ : ℕ) (z₁ z₂ : ℤ)
    (hi₁ : 0 ≤ (K₁ : ℤ)+z₁) (ho₁ : 0 ≤ (g₁ : ℤ)-z₁)
    (hi₂ : 0 ≤ (K₂ : ℤ)+z₂) (ho₂ : 0 ≤ (g₂ : ℤ)-z₂) :
    let P := chainPool σ τ K₁ g₁ z₁
    let Q := chainBlock σ τ ((K₁ : ℤ)+z₁).toNat ((g₁ : ℤ)-z₁).toNat K₂ g₂ z₂
    upperRankRepair D (univ.map σ) a d upper (J*a/q) (P ∪ F) →
    upperRankRepair D (univ.map σ) b d upper (J*b/q) (Q ∪ G) →
    upperRankRepair D (univ.map σ) (a+b) d upper (J*(a+b)/q)
      (chainPool σ τ (K₁+K₂) (g₁+g₂) (z₁+z₂) ∪ (F ∪ G)) := by
  intro P Q hP hQ
  obtain ⟨hPQ,hjoin⟩ := chainBlock_join σ τ hd K₁ g₁ K₂ g₂ z₁ z₂ hi₁ ho₁ hi₂ ho₂
  have hsub : P ∪ Q ⊆ (univ.map σ) ∪ (univ.map τ) := by
    rw [hjoin]
    exact union_subset_union (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  have hdis := designated_blocks_disjoint P Q F G hPQ hFG (hfree.mono_left hsub)
  have h := upperRankRepair_merge hdis hP hQ
  rw [union_union_union_comm,hjoin] at h
  obtain ⟨T,R,hT,hU,hRows,hR,hbudget⟩ := h
  refine ⟨T,R,hT,hU,hRows,hR,hbudget.trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.div_add_div_le_add_div

end WindowTree
