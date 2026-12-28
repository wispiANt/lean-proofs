module

public import Joined.Tree.CompletedRankMarginal
public import Joined.Tree.DesignatedBlocks
public import Joined.Tree.DesignatedRankRoom

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

/-- Above the bottom, the private guard and the restored repair test
are the two conditions for a conditional completed-rank success. -/
def designatedCappedTest (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (z : ℤ) (X : Row m) (Y : Row N) : Prop :=
  z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧
    A.test b (embedParts A.inside A.outside (X,Y) ∪ R)

theorem designatedCappedTest_iff (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (z : ℤ) (X : Row m) (Y : Row N) :
    designatedCappedTest A R b cap coin z X Y ↔
      z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧
        A.test b (embedParts A.inside A.outside (X,Y) ∪ R) := Iff.rfl

/-- The conditional cutoff is read on free labels only, with the
recipient set restored at each rank before the repair test. -/
noncomputable def designatedCappedBlock
    (A : CompletedOrderData m N n) (R : Row n) (b : ℕ) (cap : AdjacentRankCap) (coin : Bool)
    (π : OrderPair m N) (s u : ℕ) : ℤ :=
  min (lastPassing (A.lo b) (A.hi b) (fun z => A.test b
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g-R.card) z ∪ R))) (A.lo b+cap.cutoff+(if coin then 1 else 0))

/-- A designated cutoff, including its automatic bottom and private
cap, remains in the same offset interval as the unmarked cutoff. -/
theorem designated_capped_block_bounds (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (π : OrderPair m N) (s u : ℕ) :
    A.lo b ≤ designatedCappedBlock A R b cap coin π s u ∧
      designatedCappedBlock A R b cap coin π s u ≤ A.hi b := by
  unfold designatedCappedBlock
  have h := lastPassing_bounds (completed_clip_ordered A b) (fun z => A.test b
    (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g-R.card) z ∪ R))
  exact ⟨le_min h.1 (by cases coin <;> simp <;> omega), (min_le_left ..).trans h.2⟩

/-- Above the bottom, survival is equivalent to the capped repair test
of the two actual free intervals and the fixed recipient set. -/
theorem designated_capped_block_survival
    (A : CompletedOrderData m N n) (R : Row n) (b : ℕ) (cap : AdjacentRankCap) (coin : Bool)
    (π : OrderPair m N) (s u : ℕ) (z : ℤ) (hz : z ∈ Ioc (A.lo b) (A.hi b))
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hR : Disjoint (univ.map A.inside ∪ univ.map A.outside) R) (hD : Shifted A.family)
    (hsize : ∀ t ∈ Ioc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K : ℕ) : ℤ)+t ∧ (s : ℤ)+((b*A.K : ℕ) : ℤ)+t ≤ m ∧
        0 ≤ ((b*A.g-R.card : ℕ) : ℤ)-t ∧ (u : ℤ)+((b*A.g-R.card : ℕ) : ℤ)-t ≤ N) :
    z ≤ designatedCappedBlock A R b cap coin π s u ↔
      z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧
      A.test b (embedParts A.inside A.outside
        (orderInterval π.1.toEmbedding s (((b*A.K : ℕ) : ℤ)+z).toNat,
         orderInterval π.2.toEmbedding u (((b*A.g-R.card : ℕ) : ℤ)-z).toNat) ∪ R) := by
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hsep' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
  have hR' : Disjoint (univ.map σ ∪ univ.map τ) R := by rwa [hσ,hτ]
  have hn := designated_chainBlock_nesting (rows := b) (d := A.K+A.g) (upper := A.K+A.L)
    (budget := A.J*b/A.q) (K := b*A.K) (g := b*A.g-R.card) σ τ hd' hsep' hD R hR' s u (A.lo b) (A.hi b) hsize
  simp only [hσ] at hn
  unfold designatedCappedBlock CompletedOrderData.test
  rw [le_min_iff,lastPassing_survival _ hz hn,and_comm]
  simp only [chainBlock,orderInterval,embedParts,← map_map,σ,τ]

/-- The fixed-rank room gives both zero starts and every feasible second
start for the designated child cutoffs. -/
theorem designated_capped_block_room {r a b : ℕ} (A : CompletedOrderData m N n) (R S : Row n)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g) :
    let s (z : ℤ) := (((a*A.K : ℕ) : ℤ)+z).toNat
    let u (z : ℤ) := (((a*A.g-R.card : ℕ) : ℤ)-z).toNat
    let fit (t : ℕ) (F : Row n) (x y : ℕ) := ∀ z ∈ Icc (A.lo t) (A.hi t),
      0 ≤ ((t*A.K : ℕ) : ℤ)+z ∧ (x : ℤ)+((t*A.K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ ((t*A.g-F.card : ℕ) : ℤ)-z ∧ (y : ℤ)+((t*A.g-F.card : ℕ) : ℤ)-z ≤ N
    fit a R 0 0 ∧ fit b S 0 0 ∧ ∀ z ∈ Icc (A.lo a) (A.hi a), fit b S (s z) (u z) := by
  intro s u fit
  have hbot (t : ℕ) : A.lo t ∈ Icc (A.lo t) (A.hi t) := mem_Icc.mpr ⟨le_rfl,completed_clip_ordered A t⟩
  have inside := greedy_room_of_group_size r a b A.K A.g A.L A.M m N hrows hLM hMK hMg hI hO
  have outside := designated_merger_outside_room r a b A.g A.L A.M N R.card S.card hrows hLM hMg hO hrg hR hS
  have fit₁ : fit a R 0 0 := by
    intro z hz
    obtain ⟨hi,_,hj,_,hIm,_⟩ := inside z (A.lo b) hz (hbot b)
    obtain ⟨ho,hp,hN⟩ := outside z (A.lo b) hz (hbot b)
    change u z+1+(((b*A.g-S.card : ℕ) : ℤ)-A.lo b).toNat ≤ N at hN
    rw [Int.toNat_of_nonneg hi] at hIm
    have hN' : (u z : ℤ) ≤ N := by exact_mod_cast (show u z ≤ N by omega)
    rw [Int.toNat_of_nonneg ho] at hN'
    exact ⟨hi,by simp only [Nat.cast_zero,zero_add]; linarith only [hj,hIm],ho,by simpa only [Nat.cast_zero,zero_add]⟩
  have fit₂ (z : ℤ) (hz : z ∈ Icc (A.lo a) (A.hi a)) : fit b S (s z) (u z) := by
    intro w hw
    obtain ⟨_,_,hi,_,hIm,_⟩ := inside z w hz hw
    obtain ⟨_,ho,hN⟩ := outside z w hz hw
    change u z+1+(((b*A.g-S.card : ℕ) : ℤ)-w).toNat ≤ N at hN
    have hh : (u z : ℤ)+((((b*A.g-S.card : ℕ) : ℤ)-w).toNat : ℤ) ≤ N := by
      exact_mod_cast (show u z+(((b*A.g-S.card : ℕ) : ℤ)-w).toNat ≤ N by omega)
    rw [Int.toNat_of_nonneg ho] at hh
    exact ⟨hi,hIm,ho,by linarith only [hh]⟩
  refine ⟨fit₁,?_,fit₂⟩
  intro w hw
  obtain ⟨hi,hIm,ho,hN⟩ := fit₂ (A.lo a) (hbot a) w hw
  exact ⟨hi,by simp only [Nat.cast_zero,zero_add]; linarith only [hIm,Int.natCast_nonneg (s (A.lo a))],
    ho,by simp only [Nat.cast_zero,zero_add]; linarith only [hN,Int.natCast_nonneg (u (A.lo a))]⟩

end WindowTree
