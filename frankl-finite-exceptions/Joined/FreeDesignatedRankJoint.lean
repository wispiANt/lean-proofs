module

public import Joined.FreeCappedBlock

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise
namespace WindowTree
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000


attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

set_option maxHeartbeats 850000 in
/-- The actual conditional cutoff survival events at neighboring starts
have the weighted free-rank law, including the two recipient sets and
both private cap coins. -/
theorem artificial_rank_joint_law {r a b : ℕ} (A : ArtificialOrder m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (R S : Row n)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (z w : ℤ)
    (hz : z ∈ Ioc (A.lo a) (A.hi a)) (hw : w ∈ Ioc (A.lo b) (A.hi b)) (j : ℕ) (hj : j ≤ 1) :
    let s (t : ℤ) := (((a*A.K : ℕ) : ℤ)+t).toNat
    let u (t : ℤ) := (((a*A.g-R.card : ℕ) : ℤ)-t).toNat
    let x := s z
    let y := (((b*A.K : ℕ) : ℤ)+w).toNat
    let v := (((b*A.g-S.card : ℕ) : ℤ)-w).toNat
    let f (c : Bool) (X : Row m) (Y : Row N) := if artificialCappedTest A R a cap₁ c z X Y then (1 : ℝ) else 0
    let g (c : Bool) (X : Row m) (Y : Row N) := if artificialCappedTest A S b cap₂ c w X Y then (1 : ℝ) else 0
    (∑ p : GreedyOrderPair m N, if z ≤ artificialCappedBlock A R a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ artificialCappedBlock A S b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j))
      then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
    ∑ c₁, ∑ c₂, capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
        f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding (u z)) *
        g c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u z+j) v)) := by
  intro s u x y v f g
  obtain ⟨fit₁,_,fit₂⟩ := artificial_capped_block_room A R S hrows hLM hMK hMg hI hO hrg hR hS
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
    artificial_capped_block_survival A R a cap₁ c p 0 0 z hz hd hsep
      (hfree.mono_right subset_union_left) hD
      (fun t ht => fit₁ t (mem_Icc.mpr ⟨(mem_Ioc.mp ht).1.le,(mem_Ioc.mp ht).2⟩))
  have hy (c : Bool) (p : OrderPair m N) :=
    artificial_capped_block_survival A S b cap₂ c p (s (z-j)) (u (z-j)) w hw hd hsep
      (hfree.mono_right subset_union_right) hD
      (fun t ht => fit₂ _ hz' t (mem_Icc.mpr ⟨(mem_Ioc.mp ht).1.le,(mem_Ioc.mp ht).2⟩))
  let F (p : GreedyOrderPair m N) :=
    if z ≤ artificialCappedBlock A R a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ artificialCappedBlock A S b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j)) then (1 : ℝ) else 0
  have he (p : GreedyOrderPair m N) :
      (if z ≤ artificialCappedBlock A R a cap₁ p.1.1 p.2 0 0 ∧
      w ≤ artificialCappedBlock A S b cap₂ p.1.2 p.2 (s (z-j)) (u (z-j))
      then pairedCapWeight cap₁.weight cap₂.weight p else 0) =
        pairedCapWeight cap₁.weight cap₂.weight p*F p := by dsimp [F]; split <;> simp
  simp_rw [he]
  rw [pairedCapWeight_expect]
  refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => congrArg (fun t => capCoinWeight cap₁.weight c₁*capCoinWeight cap₂.weight c₂*t) ?_
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
  dsimp only [F]
  simp only [hx c₁ (π,τ),hy c₂ (π,τ)]
  simp only [← artificialCappedTest_iff,hs,hu]
  let U := orderPrefix π.toEmbedding x
  let V := orderPrefix τ.toEmbedding (u z)
  let U' := orderInterval π.toEmbedding (x-j) y
  let V' := orderInterval τ.toEmbedding (u z+j) v
  have h1 : orderInterval π.toEmbedding 0 x = U := by
    simp [U,orderInterval,orderPrefix]
  have h2 : orderInterval τ.toEmbedding 0 (u z) = V := by
    simp [V,orderInterval,orderPrefix]
  change (if artificialCappedTest A R a cap₁ c₁ z (orderInterval π.toEmbedding 0 x)
      (orderInterval τ.toEmbedding 0 (u z)) ∧ artificialCappedTest A S b cap₂ c₂ w U' V'
      then (1 : ℝ) else 0) = f c₁ U V * g c₂ U' V'
  simp only [h1,h2,f,g]
  by_cases hp : artificialCappedTest A R a cap₁ c₁ z U V <;>
    by_cases hq : artificialCappedTest A S b cap₂ c₂ w U' V' <;> simp [hp,hq]



end WindowTree
