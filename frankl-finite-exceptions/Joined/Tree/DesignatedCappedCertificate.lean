module

public import Joined.Tree.DesignatedCappedBlock
public import Joined.Tree.GroupSizes

@[expose] public section

open Finset Window

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- The actual conditional greedy sum either certifies the parent
with both recipient sets restored or lies below the repair rank. -/
theorem designated_capped_greedy_certificate {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (R S : Row n) (hRS : Disjoint R S)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hclip : 20*A.L ≤ A.M) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (π : GreedyOrderPair m N) :
    let σ := π.2.1.toEmbedding.trans A.inside
    let τ := π.2.2.toEmbedding.trans A.outside
    let x := designatedCappedBlock A R a cap₁ π.1.1 π.2 0 0
    let s := (((a*A.K : ℕ) : ℤ)+x).toNat
    let u := (((a*A.g-R.card : ℕ) : ℤ)-x).toNat
    let y := designatedCappedBlock A S b cap₂ π.1.2 π.2 s u
    x+y ∈ Icc (A.lo (a+b)) (A.hi (a+b)) ∧
      (A.test (a+b) (chainPool σ τ ((a+b)*A.K) ((a+b)*A.g-(R∪S).card) (x+y) ∪ (R∪S)) ∨
       x+y ≤ A.mid (a+b)) := by
  intro σ τ x s u y
  obtain ⟨hx₀,hx₁⟩ := designated_capped_block_bounds A R a cap₁ π.1.1 π.2 0 0
  obtain ⟨hy₀,hy₁⟩ := designated_capped_block_bounds A S b cap₂ π.1.2 π.2 s u
  have hx : x ∈ Icc (A.lo a) (A.hi a) := mem_Icc.mpr ⟨hx₀,hx₁⟩
  have hy : y ∈ Icc (A.lo b) (A.hi b) := mem_Icc.mpr ⟨hy₀,hy₁⟩
  have hlo : A.lo (a+b) = A.lo a+A.lo b := by dsimp only [CompletedOrderData.lo]; push_cast; ring
  have hhi : A.hi (a+b) = A.hi a+A.hi b := by dsimp only [CompletedOrderData.hi]; push_cast; ring
  refine ⟨mem_Icc.mpr ⟨hlo.symm ▸ add_le_add hx₀ hy₀,hhi.symm ▸ add_le_add hx₁ hy₁⟩,?_⟩
  by_cases hx' : x = A.lo a
  · refine Or.inr ((add_le_add hx'.le hy₁).trans ?_)
    dsimp only [CompletedOrderData.lo,CompletedOrderData.hi,CompletedOrderData.mid]
    push_cast
    exact artificial_merge_offset (by exact_mod_cast ha) (by positivity) (by exact_mod_cast hclip) (by exact_mod_cast hba)
  by_cases hy' : y = A.lo b
  · refine Or.inr ((add_le_add hx₁ hy'.le).trans ?_)
    dsimp only [CompletedOrderData.lo,CompletedOrderData.hi,CompletedOrderData.mid]
    push_cast
    linarith only [artificial_merge_offset (a := (b : ℤ)) (b := (a : ℤ)) (L := A.L) (M := A.M)
      (by exact_mod_cast hb) (by positivity) (by exact_mod_cast hclip) (by exact_mod_cast hab)]
  have hx' := mem_Ioc.mpr ⟨lt_of_le_of_ne hx₀ (Ne.symm hx'),hx₁⟩
  have hy' := mem_Ioc.mpr ⟨lt_of_le_of_ne hy₀ (Ne.symm hy'),hy₁⟩
  obtain ⟨fit₁,_,fit₂⟩ := designated_capped_block_room A R S hrows (by omega) hMK hMg hI hO hrg hR hS
  have hX := (designated_capped_block_survival A R a cap₁ π.1.1 π.2 0 0 x hx' hd hsep
    (hfree.mono_right subset_union_left) hD (fun t hT => fit₁ t (mem_Icc.mpr ⟨(mem_Ioc.mp hT).1.le,(mem_Ioc.mp hT).2⟩))).mp le_rfl
  have hY := (designated_capped_block_survival A S b cap₂ π.1.2 π.2 s u y hy' hd hsep
    (hfree.mono_right subset_union_right) hD (fun t hT => fit₂ x hx t (mem_Icc.mpr ⟨(mem_Ioc.mp hT).1.le,(mem_Ioc.mp hT).2⟩))).mp le_rfl
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hfree' : Disjoint (univ.map σ ∪ univ.map τ) (R∪S) := by rwa [hσ,hτ]
  have h₁ := fit₁ x hx
  have h₂ := fit₂ x hx y hy
  have hjoin := designated_greedy_block_certificate (a := a) (b := b) (d := A.K+A.g)
    (upper := A.K+A.L) (J := A.J) (q := A.q) (D := A.family) σ τ hd' R S hRS hfree'
    (a*A.K) (a*A.g-R.card) (b*A.K) (b*A.g-S.card) x y h₁.1 h₁.2.2.1 h₂.1 h₂.2.2.1
  rw [hσ] at hjoin
  have hX' := hX.2
  have hY' := hY.2
  simp only [CompletedOrderData.test,embedParts,orderInterval,orderPrefix,chainBlock,chainPool,← map_map,σ,τ,s,u,
    Nat.zero_le,true_and,zero_add] at hjoin hX' hY'
  have hh := hjoin hX' hY'
  apply Or.inl
  have hG : a*A.g-R.card+(b*A.g-S.card) = (a+b)*A.g-(R∪S).card := by
    rw [card_union_of_disjoint hRS,Nat.add_mul]
    omega
  simpa only [CompletedOrderData.test,chainPool,σ,τ,hG,← Nat.add_mul,orderPrefix,map_map] using hh

end WindowTree
