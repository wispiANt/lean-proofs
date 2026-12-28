module

public import Joined.Tree.CompletedBlockLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

theorem completed_clip_ordered (A : CompletedOrderData m N n) (b : ℕ) :
    A.lo b ≤ A.hi b := by
  change -(b : ℤ)*A.M ≤ (b : ℤ)*A.L
  exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega) :
    -(b : ℤ)*(A.M : ℤ) ≤ 0).trans (by positivity)

/-- Both zero-start experiments and every fixed rank start on the second
child have sufficient room for the entire clip. -/
theorem completed_capped_room {r a b : ℕ} (A : CompletedOrderData m N n)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) :
    let s (z : ℤ) := (((a*A.K : ℕ) : ℤ)+z).toNat
    let u (z : ℤ) := (((a*A.g : ℕ) : ℤ)-z).toNat
    let fit (k s₀ u₀ : ℕ) := ∀ z ∈ Icc (A.lo k) (A.hi k),
      0 ≤ ((k*A.K : ℕ) : ℤ)+z ∧ (s₀ : ℤ)+((k*A.K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ ((k*A.g : ℕ) : ℤ)-z ∧ (u₀ : ℤ)+((k*A.g : ℕ) : ℤ)-z ≤ N
    fit a 0 0 ∧ fit b 0 0 ∧ ∀ z ∈ Icc (A.lo a) (A.hi a), fit b (s z) (u z) := by
  intro s u fit
  let room := greedy_room_of_group_size r a b A.K A.g A.L A.M m N hrows hLM hMK hMg hI hO
  have ha : A.lo a ∈ Icc (A.lo a) (A.hi a) := mem_Icc.mpr ⟨le_rfl,completed_clip_ordered A a⟩
  have hb : A.lo b ∈ Icc (A.lo b) (A.hi b) := mem_Icc.mpr ⟨le_rfl,completed_clip_ordered A b⟩
  have fit₁ : fit a 0 0 := by
    intro z hz
    obtain ⟨hi,ho,hi',ho',hI',hO'⟩ := room z (A.lo b) hz hb
    rw [Int.toNat_of_nonneg hi] at hI'
    rw [Int.toNat_of_nonneg ho] at hO'
    exact ⟨hi,by norm_num only [Nat.cast_zero,zero_add]; linarith only [hi',hI'],ho,by norm_num only [Nat.cast_zero,zero_add]; linarith only [ho',hO']⟩
  have fit₂ (z : ℤ) (hz : z ∈ Icc (A.lo a) (A.hi a)) : fit b (s z) (u z) := by
    intro w hw
    obtain ⟨_,_,hi,ho,hI',hO'⟩ := room z w hz hw
    exact ⟨hi,hI',ho,hO'⟩
  refine ⟨fit₁,?_,fit₂⟩
  intro w hw
  obtain ⟨hi,hI',ho,hO'⟩ := fit₂ (A.lo a) ha w hw
  exact ⟨hi,by norm_num only [Nat.cast_zero,zero_add]; linarith only [Int.natCast_nonneg (s (A.lo a)),hI'],ho,
    by norm_num only [Nat.cast_zero,zero_add]; linarith only [Int.natCast_nonneg (u (A.lo a)),hO']⟩

/-- The order and size conditions are sufficient for nesting of every
completed-block test used at a fixed start. -/
theorem completed_capped_nesting (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (π : OrderPair m N) (b s u : ℕ)
    (hsize : ∀ z ∈ Icc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K : ℕ) : ℤ)+z ∧ (s : ℤ)+((b*A.K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ ((b*A.g : ℕ) : ℤ)-z ∧ (u : ℤ)+((b*A.g : ℕ) : ℤ)-z ≤ N) :
    let test t := A.test b (chainBlock (π.1.toEmbedding.trans A.inside)
      (π.2.toEmbedding.trans A.outside) s u (b*A.K) (b*A.g) t)
    ∀ z t, A.lo b < z → z ≤ t → t ≤ A.hi b → test t → test z := by
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels A.inside π.1
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels A.outside π.2
  have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
  have hsep' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hσ,hτ]
  have h := completed_chainBlock_nesting σ τ hd' hsep' hD s u (b*A.K) (b*A.g)
    (A.lo b) (A.hi b) (rows := b) (d := A.K+A.g) (upper := A.K+A.L) (budget := A.J*b/A.q)
    (fun z hz => hsize z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩))
  dsimp only at h
  rw [hσ] at h
  exact h

end WindowTree
