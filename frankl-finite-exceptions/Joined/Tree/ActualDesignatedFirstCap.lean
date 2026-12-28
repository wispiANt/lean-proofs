module

public import Joined.Tree.ActualDesignatedClippedJoin
public import Joined.Tree.DesignatedFirstCap

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- At the first completed designated group the clipped greedy read
either certifies the repair test or is below its repair rank. -/
theorem actual_designated_first_certificate {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (R : Fin a → Row n) (S : Fin b → Row n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R ∪ univ.biUnion S))
    (hdis : Disjoint (univ.biUnion R) (univ.biUnion S))
    (hR' : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hS' : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hRt : ∀ i, (R i).card ≤ A.g+A.M) (hSt : ∀ i, (S i).card ≤ A.g+A.M)
    (hpos : 0 < a+b) (hclip : (2*((a+b : ℕ) : ℤ)-1)*A.L ≤ A.M)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*(univ.biUnion R).card ≤ a*A.g) (hS : 4*(univ.biUnion S).card ≤ b*A.g)
    (π : OrderPair m N) :
    let c := designatedClippedGreedy A R S π
    let z := c.1+c.2
    let T := univ.biUnion R ∪ univ.biUnion S
    z ∈ Set.Icc (A.lo (a+b)) (A.hi (a+b)) ∧
      (A.test (a+b) (designatedCompletedPool A T (a+b) π z) ∨ z ≤ A.mid (a+b)) := by
  intro c z T
  obtain ⟨hc,hpass⟩ := actual_designated_clipped_join A R S hd hsep hD hfree hdis hR' hS'
    hRt hSt hrows hLM hMK hMg hI hO hrg hR hS π
  refine ⟨mem_Icc.mp hc,?_⟩
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hM : A.M ≤ A.K := by omega
  have hIt : Disjoint T (univ.map A.inside) := hfree.symm.mono_right subset_union_left
  have hh : univ.biUnion (Fin.append R S) = T := appended_recipient_sets R S
  unfold designatedClippedTest at hpass
  rw [hh] at hpass
  change designatedClippedPartition A.family (univ.map A.inside) (A.K+A.g) (A.K-A.M)
    (A.K+A.L) (Fin.append R S) (designatedCompletedPool A T (a+b) π z) at hpass
  obtain ⟨F,hF,hFd,hFt⟩ := hpass
  have hclipPass : clippedPartition A.family (univ.map A.inside) (a+b) (A.K+A.g)
      (A.K-A.M) (A.K+A.L) (designatedCompletedPool A T (a+b) π z) :=
    ⟨F,hF,hFd,fun i => (hFt i).2⟩
  rcases clippedPartition_completed_or_low (budget := A.J*(a+b)/A.q) hclipPass with h | h
  · exact Or.inl h
  · right
    have h₁ := (mem_Icc.mp hc).1
    have h₂ := (mem_Icc.mp hc).2
    change A.lo (a+b) ≤ z at h₁
    change z ≤ A.hi (a+b) at h₂
    simp only [CompletedOrderData.lo,CompletedOrderData.hi] at h₁ h₂
    have hab : (0 : ℤ) ≤ (a : ℤ)+b := by positivity
    have hM' : (A.M : ℤ) ≤ A.K := by exact_mod_cast hM
    have hn : (0 : ℤ) ≤ (((a+b)*A.K : ℕ) : ℤ)+z := by
      push_cast at h₁ ⊢
      nlinarith only [h₁,mul_le_mul_of_nonneg_left hM' hab]
    have hi : (((a+b)*A.K : ℕ) : ℤ)+z ≤ m := by
      have hI' : (r : ℤ)*A.K ≤ m := by exact_mod_cast hI
      have hrows' : (5 : ℤ)*((a+b : ℕ) : ℤ) ≤ 3*r := by exact_mod_cast hrows
      have hL' : (8 : ℤ)*A.L ≤ A.K := by exact_mod_cast (show 8*A.L ≤ A.K by omega)
      push_cast at h₂ hrows' ⊢
      nlinarith only [h₂,hI',mul_le_mul_of_nonneg_right hrows' (Int.natCast_nonneg A.K),
        mul_le_mul_of_nonneg_left hL' hab,mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg A.K)]
    let g := (a+b)*A.g-T.card
    have hbound : 0+(((a+b)*A.K : ℕ) + z : ℤ).toNat ≤ m := by omega
    have hcount := chainBlock_inside_card (K := (a+b)*A.K) (g := g) σ τ hd' 0 0 z hbound
    rw [chainBlock_zero,hσ] at hcount
    change ((chainPool σ τ ((a+b)*A.K) g z ∪ T) ∩ univ.map A.inside).card ≤ _ at h
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hIt,union_empty,hcount] at h
    apply Int.ofNat_le.mpr at h
    rw [Int.toNat_of_nonneg hn] at h
    change z ≤ -((a+b : ℕ) : ℤ)*A.L
    push_cast [Int.ofNat_sub hM, Int.ofNat_sub (show 1 ≤ a+b by omega)] at h hclip ⊢
    nlinarith only [h,hclip]

/-- Capping the first completed designated group charges just its
actual failure probability at the repair rank. -/
theorem actual_designated_first_cap {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (R : Fin a → Row n) (S : Fin b → Row n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R ∪ univ.biUnion S))
    (hdis : Disjoint (univ.biUnion R) (univ.biUnion S))
    (hR' : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hS' : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hRt : ∀ i, (R i).card ≤ A.g+A.M) (hSt : ∀ i, (S i).card ≤ A.g+A.M)
    (hpos : 0 < a+b) (hclip : (2*((a+b : ℕ) : ℤ)-1)*A.L ≤ A.M)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L < A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*(univ.biUnion R).card ≤ a*A.g) (hS : 4*(univ.biUnion S).card ≤ b*A.g)
    (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let T := univ.biUnion R ∪ univ.biUnion S
    ∃ cap : AdjacentRankCap,
      (𝔼 π, (((designatedClippedGreedy A R S π).1+(designatedClippedGreedy A R S π).2 : ℤ) : ℝ)) ≤
        designatedSignedMean A T (a+b) cap+2*(a+b)*A.M*designatedFailure A T (a+b) ∧
      designatedRisk A T (a+b) cap c h ≤ (1+c)*(((a+b : ℕ) : ℝ)*(A.M+A.L))^2 := by
  intro T
  simpa only [Nat.cast_add] using designated_first_cap_from_greedy A T (a+b)
    (fun π => (designatedClippedGreedy A R S π).1+(designatedClippedGreedy A R S π).2)
    hpos hLM c h hc hh (actual_designated_first_certificate A R S hd hsep hD hfree hdis
      hR' hS' hRt hSt hpos hclip hrows hLM.le hMK hMg hI hO hrg hR hS)

end WindowTree
