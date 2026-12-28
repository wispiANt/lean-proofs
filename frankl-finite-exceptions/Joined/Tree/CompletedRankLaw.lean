module

public import Joined.Tree.CompletedCapProducts
public import Joined.Tree.CompletedRankGeometry

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

def CompletedOrderData.cappedTest (A : CompletedOrderData m N n) (b : ℕ)
    (cap : AdjacentRankCap) (coin : Bool) (z : ℤ) (X : Row m) (Y : Row N) : Prop :=
  z ≤ A.lo b+cap.cutoff+(if coin then 1 else 0) ∧ A.test b (embedParts A.inside A.outside (X,Y))

/-- Survival of the capped block can be read from the two permutation
intervals on the reduced ground set. -/
theorem completed_rank_test_iff
    (A : CompletedOrderData m N n) (b : ℕ) (cap : AdjacentRankCap) (coin : Bool)
    (π : OrderPair m N) (s u : ℕ) (z : ℤ) (hz : z ∈ Ioc (A.lo b) (A.hi b))
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hsize : ∀ t ∈ Icc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K : ℕ) : ℤ)+t ∧ (s : ℤ)+((b*A.K : ℕ) : ℤ)+t ≤ m ∧
        0 ≤ ((b*A.g : ℕ) : ℤ)-t ∧ (u : ℤ)+((b*A.g : ℕ) : ℤ)-t ≤ N) :
    z ≤ A.cappedBlock b cap coin π s u ↔ A.cappedTest b cap coin z
      (orderInterval π.1.toEmbedding s (((b*A.K : ℕ) : ℤ)+z).toNat)
      (orderInterval π.2.toEmbedding u (((b*A.g : ℕ) : ℤ)-z).toNat) := by
  rw [completed_capped_block_survival A b cap coin π s u z hz
    (completed_capped_nesting A hd hsep hD π b s u hsize)]
  simp only [CompletedOrderData.cappedTest,chainBlock,orderInterval,embedParts,← map_map]

/-- At a non-bottom rank the actual randomized joint survival is the
mixture of the two rank tests on neighboring order blocks. -/
theorem completed_rank_joint_law {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (cap₁ cap₂ : AdjacentRankCap) (z w : ℤ)
    (hz : z ∈ Ioc (A.lo a) (A.hi a)) (hw : w ∈ Ioc (A.lo b) (A.hi b)) (j : ℕ) (hj : j ≤ 1) :
    let s (t : ℤ) := (((a*A.K : ℕ) : ℤ)+t).toNat
    let u (t : ℤ) := (((a*A.g : ℕ) : ℤ)-t).toNat
    let x := s z
    let y := (((b*A.K : ℕ) : ℤ)+w).toNat
    let v := (((b*A.g : ℕ) : ℤ)-w).toNat
    let f (c : Bool) (X : Row m) (Y : Row N) := if A.cappedTest a cap₁ c z X Y then (1 : ℝ) else 0
    let g (c : Bool) (X : Row m) (Y : Row N) := if A.cappedTest b cap₂ c w X Y then (1 : ℝ) else 0
    (∑ p : GreedyOrderPair m N, if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ A.cappedBlock b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j))
      then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
    ∑ c₁, ∑ c₂, capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
        f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding (u z)) *
        g c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u z+j) v)) := by
  intro s u x y v f g
  obtain ⟨fit₁,_,fit₂⟩ := completed_capped_room A hrows hLM hMK hMg hI hO
  have hz' : z-(j : ℤ) ∈ Icc (A.lo a) (A.hi a) := by
    have h := mem_Ioc.mp hz
    rw [mem_Icc]
    omega
  have hs : s (z-(j : ℤ)) = x-j := by
    dsimp [s,x]
    omega
  have hu : u (z-(j : ℤ)) = u z+j := by
    have h := (fit₁ z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)).2.2.1
    dsimp [u]
    omega
  have hx (c : Bool) (p : OrderPair m N) :=
    completed_rank_test_iff A a cap₁ c p 0 0 z hz hd hsep hD fit₁
  have hy (c : Bool) (p : OrderPair m N) :=
    completed_rank_test_iff A b cap₂ c p (s (z-j)) (u (z-j)) w hw hd hsep hD (fit₂ _ hz')
  let F (p : GreedyOrderPair m N) :=
    if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ A.cappedBlock b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j)) then (1 : ℝ) else 0
  have he (p : GreedyOrderPair m N) :
      (if z ≤ A.cappedBlock a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ A.cappedBlock b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j))
      then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
        pairedCapWeight cap₁.weight cap₂.weight p*F p := by dsimp [F]; split <;> simp
  simp_rw [he]
  rw [pairedCapWeight_expect]
  refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => congrArg (fun t => capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*t) ?_
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
  dsimp only [F]
  simp only [hx c₁ (π,τ),hy c₂ (π,τ)]
  simp only [hs,hu]
  let U := orderPrefix π.toEmbedding x
  let V := orderPrefix τ.toEmbedding (u z)
  let U' := orderInterval π.toEmbedding (x-j) y
  let V' := orderInterval τ.toEmbedding (u z+j) v
  have h1 : orderInterval π.toEmbedding 0 x = U := by
    simp [U,orderInterval,orderPrefix]
  have h2 : orderInterval τ.toEmbedding 0 (u z) = V := by
    simp [V,orderInterval,orderPrefix]
  change (if A.cappedTest a cap₁ c₁ z (orderInterval π.toEmbedding 0 x)
      (orderInterval τ.toEmbedding 0 (u z)) ∧ A.cappedTest b cap₂ c₂ w U' V'
      then (1 : ℝ) else 0) = f c₁ U V * g c₂ U' V'
  simp only [h1,h2,f,g]
  by_cases hp : A.cappedTest a cap₁ c₁ z U V <;>
    by_cases hq : A.cappedTest b cap₂ c₂ w U' V' <;> simp [hp,hq]

end WindowTree
