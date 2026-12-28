module

public import Joined.Tree.DesignatedClippedGreedy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

theorem appended_recipient_sets {n a b : ℕ} (R : Fin a → Row n) (S : Fin b → Row n) :
    univ.biUnion (Fin.append R S) = univ.biUnion R ∪ univ.biUnion S := by
  ext x
  simp only [mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    exact Fin.addCases (m := a) (n := b) (motive := fun i => x ∈ Fin.append R S i → _)
      (fun j hj => Or.inl ⟨j,by simpa using hj⟩)
      (fun j hj => Or.inr ⟨j,by simpa using hj⟩) i hi
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Fin.castAdd b i,by simpa using hi⟩
    · exact ⟨Fin.natAdd a i,by simpa using hi⟩

set_option maxHeartbeats 750000 in
/-- The greedy partition below completion certifies the joined
pool with every repeat assigned to its original recipient. -/
theorem actual_designated_clipped_join {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (R : Fin a → Row n) (S : Fin b → Row n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R ∪ univ.biUnion S))
    (hdis : Disjoint (univ.biUnion R) (univ.biUnion S))
    (hR' : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hS' : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hRt : ∀ i, (R i).card ≤ A.g+A.M) (hSt : ∀ i, (S i).card ≤ A.g+A.M)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*(univ.biUnion R).card ≤ a*A.g) (hS : 4*(univ.biUnion S).card ≤ b*A.g)
    (π : OrderPair m N) :
    let c := designatedClippedGreedy A R S π
    let T := Fin.append R S
    c.1+c.2 ∈ Icc (A.lo (a+b)) (A.hi (a+b)) ∧
      designatedClippedTest A T (chainPool (π.1.toEmbedding.trans A.inside)
        (π.2.toEmbedding.trans A.outside) ((a+b)*A.K) ((a+b)*A.g-(univ.biUnion T).card) (c.1+c.2)) := by
  intro c T
  let F := univ.biUnion R
  let G := univ.biUnion S
  let g₁ := a*A.g-F.card
  let g₂ := b*A.g-G.card
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hs : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
  have hf : Disjoint (univ.map σ ∪ univ.map τ) (F ∪ G) := by rwa [hσ,hτ]
  have hF : Disjoint (univ.map σ ∪ univ.map τ) F := hf.mono_right subset_union_left
  have hG : Disjoint (univ.map σ ∪ univ.map τ) G := hf.mono_right subset_union_right
  have hfirst : F.card ≤ a*A.g := by
    change 4*F.card ≤ a*A.g at hR
    omega
  have hsecond : G.card ≤ b*A.g := by
    change 4*G.card ≤ b*A.g at hS
    omega
  have hM : A.M ≤ A.K := by omega
  obtain ⟨fit₁,_,fit₂⟩ := designated_capped_block_room A F G hrows hLM hMK hMg hI hO hrg hR hS
  let P z := designatedClippedTest A R (chainPool σ τ (a*A.K) g₁ z)
  let s := (((a*A.K : ℕ) : ℤ)+c.1).toNat
  let u := ((g₁ : ℤ)-c.1).toNat
  let Q z := designatedClippedTest A S (chainBlock σ τ s u (b*A.K) g₂ z)
  have hclip (k : ℕ) : A.lo k ≤ A.hi k := completed_clip_ordered A k
  have hnest₁ z t (hz : A.lo a < z) (hzt : z ≤ t) (ht : t ≤ A.hi a) (hp : P t) : P z := by
    have hh := designated_clipped_chain_nesting σ τ hd' hs R hF hD hM 0 0 fit₁ z t hz.le hzt ht
    simp only [hσ,chainBlock_zero] at hh
    exact hh hp
  have hleft := capped_chain_success (A.lo a) (A.hi a) (A.hi a) (hclip a) (hclip a) P hnest₁
  change c.1 ∈ Icc (A.lo a) (A.hi a) ∧ (c.1 = A.lo a ∨ P c.1) at hleft
  have hnest₂ z t (hz : A.lo b < z) (hzt : z ≤ t) (ht : t ≤ A.hi b) (hp : Q t) : Q z := by
    have hh := designated_clipped_chain_nesting σ τ hd' hs S hG hD hM s u (fit₂ _ hleft.1) z t hz.le hzt ht
    rw [hσ] at hh
    exact hh hp
  have hright := capped_chain_success (A.lo b) (A.hi b) (A.hi b) (hclip b) (hclip b) Q hnest₂
  change c.2 ∈ Icc (A.lo b) (A.hi b) ∧ (c.2 = A.lo b ∨ Q c.2) at hright
  have bottom (j : ℕ) (H : Fin j → Row n) (L : Row n) (h : univ.biUnion H = L)
      (f : Disjoint (univ.map σ ∪ univ.map τ) (univ.biUnion H))
      (hm : Pairwise (fun i j => Disjoint (H i) (H j))) (hmt : ∀ i, (H i).card ≤ A.g+A.M)
      (hcount : L.card ≤ j*A.g) (s₀ u₀ : ℕ)
      (hs₀ : (s₀ : ℤ)+(j*A.K : ℕ)+A.lo j ≤ m)
      (hu₀ : (u₀ : ℤ)+(j*A.g-L.card : ℕ)-A.lo j ≤ N) :
      designatedClippedTest A H (chainBlock σ τ s₀ u₀ (j*A.K) (j*A.g-L.card) (A.lo j)) := by
    have hcount' : L.card ≤ j*(A.g+A.M) := hcount.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    have hsi : s₀+j*(A.K-A.M) ≤ m := by
      apply Int.ofNat_le.mp
      dsimp only [CompletedOrderData.lo] at hs₀
      push_cast [Int.ofNat_sub hM] at hs₀ ⊢
      linarith only [hs₀]
    have huo : u₀+(j*(A.g+A.M)-L.card) ≤ N := by
      apply Int.ofNat_le.mp
      dsimp only [CompletedOrderData.lo] at hu₀
      push_cast [Int.ofNat_sub hcount,Int.ofNat_sub hcount'] at hu₀ ⊢
      linarith only [hu₀]
    have hh := designated_clipped_chain_bottom A.family σ τ hd' hM s₀ u₀ H f hm hmt
      (h.symm ▸ hcount) hsi (h.symm ▸ huo) (L := A.L)
    rw [hσ,h] at hh
    simpa only [designatedClippedTest,CompletedOrderData.lo,h] using hh
  have hPass₁ : P c.1 := by
    rcases hleft.2 with he | hp
    · rw [he]
      have hh := fit₁ (A.lo a) (mem_Icc.mpr ⟨le_rfl,hclip a⟩)
      have hbot := bottom a R F rfl hF hR' hRt hfirst 0 0 hh.2.1 hh.2.2.2
      rw [chainBlock_zero] at hbot
      exact hbot
    · exact hp
  have hPass₂ : Q c.2 := by
    rcases hright.2 with he | hp
    · rw [he]
      have hh := fit₂ c.1 hleft.1 (A.lo b) (mem_Icc.mpr ⟨le_rfl,hclip b⟩)
      exact bottom b S G rfl hG hS' hSt hsecond s u hh.2.1 hh.2.2.2
    · exact hp
  have hfit₁ := fit₁ _ hleft.1
  have hfit₂ := fit₂ _ hleft.1 _ hright.1
  obtain ⟨hPQ,hjoin⟩ := chainBlock_join σ τ hd' (a*A.K) g₁ (b*A.K) g₂ c.1 c.2
    hfit₁.1 hfit₁.2.2.1 hfit₂.1 hfit₂.2.2.1
  refine ⟨?_,?_⟩
  · have ha := mem_Icc.mp hleft.1
    have hb := mem_Icc.mp hright.1
    simp only [CompletedOrderData.lo,CompletedOrderData.hi,Nat.cast_add] at ha hb ⊢
    exact mem_Icc.mpr ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
  · have hsub : chainPool σ τ (a*A.K) g₁ c.1 ∪ chainBlock σ τ s u (b*A.K) g₂ c.2 ⊆
        univ.map σ ∪ univ.map τ := by
      rw [hjoin]
      exact union_subset_union (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
    have hcert := designated_clipped_partition_union
      (designated_blocks_disjoint _ _ F G hPQ hdis (hf.mono_left hsub)) hPass₁ hPass₂
    rw [union_union_union_comm,hjoin] at hcert
    have hcount : g₁+g₂ = (a+b)*A.g-(univ.biUnion T).card := by
      rw [show univ.biUnion T = F ∪ G from appended_recipient_sets R S,card_union_of_disjoint hdis,
        Nat.add_mul]
      change (a*A.g-F.card)+(b*A.g-G.card) = a*A.g+b*A.g-(F.card+G.card)
      omega
    rw [← Nat.add_mul,hcount] at hcert
    have hh : univ.biUnion T = F∪G := appended_recipient_sets R S
    unfold designatedClippedTest
    rw [hh]
    simpa only [hh] using hcert

end WindowTree
