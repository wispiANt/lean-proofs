module

public import Joined.Tree.CompletedNodeLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The local node estimate of §25.2 from the two greedy estimates
of §24.2, on the actual signed cutoffs and private cap law.
The same parent cap satisfies the mean and moment inequalities. -/
theorem completed_node_estimate {m N n r a b : ℕ}
    (A : CompletedOrderData m N n) (hD : Shifted A.family)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (cap₁ cap₂ : AdjacentRankCap) (c h e : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let w := pairedCapWeight cap₁.weight cap₂.weight
    let G := A.greedy a b cap₁ cap₂
    let g := fun x => (G x : ℝ)
    A.signedMean a cap₁ + A.signedMean b cap₂ ≤ (∑ x ∈ S, w x*g x)+e →
    (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
      (13/10)*(A.risk a cap₁ c h+A.risk b cap₂ c h) →
    ∃ cap : AdjacentRankCap,
      A.signedMean a cap₁ + A.signedMean b cap₂ ≤
        A.signedMean (a+b) cap + e + 2*(a+b)*A.M*A.failure (a+b) ∧
      A.risk (a+b) cap c h ≤ (3/2)*(A.risk a cap₁ c h+A.risk b cap₂ c h) +
        120*(1+c)*((a+b : ℕ) : ℝ)^2*(A.M : ℝ)^2*(A.failure (a+b))^(2/h : ℝ) := by
  intro S w G g hmean hrisk
  let lo := A.lo (a+b)
  let hi := A.hi (a+b)
  let p := A.failure (a+b)
  let B := ((encodeCutoff lo hi-1 : ℕ) : ℝ)
  let X (x : GreedyOrderPair m N) := A.encodedCutoff (a+b) x.2
  let F (x : GreedyOrderPair m N) := (encodeCutoff lo (G x) : ℝ)
  have hθ := cap₁.normalized
  have hη := cap₂.normalized
  obtain ⟨hw,hn⟩ := greedy_cap_experiment_weights m N cap₁.weight cap₂.weight hθ hη
  change (∀ x ∈ S, 0 ≤ w x) at hw
  change (∑ x ∈ S, w x) = 1 at hn
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact expect_nonneg (fun _ _ => by split <;> norm_num)
    · exact (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
        (Fintype.expect_const 1)
  have hB : B ≤ 2*((a+b : ℕ) : ℝ)*A.M := by
    have hlm : (A.L : ℤ) ≤ A.M := by omega
    have hrows' : (0 : ℤ) ≤ (a : ℤ)+b := by positivity
    have hgap : 0 ≤ hi-lo := by
      dsimp [hi,lo,CompletedOrderData.lo,CompletedOrderData.hi]
      rw [neg_mul,sub_neg_eq_add]
      positivity
    have h' : hi-lo ≤ 2*((a+b : ℕ) : ℤ)*A.M := by
      dsimp [hi,lo,CompletedOrderData.lo,CompletedOrderData.hi]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hlm hrows']
    have he := Int.toNat_of_nonneg hgap
    have hh : (((encodeCutoff lo hi-1 : ℕ) : ℤ)) ≤ 2*((a+b : ℕ) : ℤ)*A.M := by
      simp only [encodeCutoff,Nat.add_sub_cancel,he]
      exact h'
    dsimp only [B]
    exact_mod_cast hh
  have hLower (x : GreedyOrderPair m N) : lo ≤ G x := by
    let lo₁ := A.lo a
    let lo₂ := A.lo b
    have lohi₁ : lo₁ ≤ A.hi a := le_trans
      (show lo₁ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ A.hi a from mul_nonneg (by positivity) (by positivity))
    have lohi₂ : lo₂ ≤ A.hi b := le_trans
      (show lo₂ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ A.hi b from mul_nonneg (by positivity) (by positivity))
    have hc₁ : lo₁ ≤ lo₁+(cap₁.cutoff : ℤ)+(if x.1.1 then 1 else 0) := by split <;> omega
    have hc₂ : lo₂ ≤ lo₂+(cap₂.cutoff : ℤ)+(if x.1.2 then 1 else 0) := by split <;> omega
    have hx₁ := le_min (lastPassing_bounds lohi₁
      (fun z => A.test a (chainPool (x.2.1.toEmbedding.trans A.inside)
        (x.2.2.toEmbedding.trans A.outside) (a*A.K) (a*A.g) z))).1 hc₁
    have hx₂ (s u : ℕ) := le_min (lastPassing_bounds lohi₂
      (fun z => A.test b (chainBlock (x.2.1.toEmbedding.trans A.inside)
        (x.2.2.toEmbedding.trans A.outside) s u (b*A.K) (b*A.g) z))).1 hc₂
    have he : lo = lo₁+lo₂ := by dsimp [lo,lo₁,lo₂,CompletedOrderData.lo]; push_cast; ring
    rw [he]
    exact add_le_add hx₁ (hx₂ _ _)
  have hencode (x : GreedyOrderPair m N) : F x = g x + (1-(lo : ℝ)) := by
    have hx := Int.toNat_of_nonneg (sub_nonneg.mpr (hLower x))
    dsimp [F,g,encodeCutoff]
    rw [Nat.cast_add,Nat.cast_one, ← Int.cast_natCast, hx]
    push_cast
    ring
  have hmeanG : (∑ x ∈ S, w x*F x) = (∑ x ∈ S, w x*g x) + (1-(lo : ℝ)) := by
    simp only [hencode,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  have hpowerG (p : ℝ) : centeredPowerNorm S w p F = centeredPowerNorm S w p g := by
    simp only [show F = fun x => g x + (1-(lo : ℝ)) from funext hencode]
    exact centered_power_norm_translate S w g (1-(lo : ℝ)) p hn
  have hfail : (∑ x ∈ S.filter (fun x => ¬A.test (a+b) (A.pool (a+b) x.2 (A.mid (a+b)))), w x) = p := by
    rw [sum_filter]
    have he (x : GreedyOrderPair m N) :
        (if ¬A.test (a+b) (A.pool (a+b) x.2 (A.mid (a+b))) then w x else 0) =
          w x*(if ¬A.test (a+b) (A.pool (a+b) x.2 (A.mid (a+b))) then 1 else 0) := by
      split_ifs <;> simp
    simp only [he]
    refine (greedy_cap_order_marginal m N cap₁.weight cap₂.weight hθ hη
      (fun π => if ¬A.test (a+b) (A.pool (a+b) π (A.mid (a+b))) then (1 : ℝ) else 0)).trans ?_
    dsimp only [p,CompletedOrderData.failure]
    exact expect_congr rfl (fun π _ => by split_ifs <;> rfl)
  have hcap := uniform_greedy_completed_cap (d := A.K+A.g) (J := A.J) (q := A.q) hD A.inside A.outside hd hsep
    ha hb hL hclip hab hba hrows hMK hMg hI hO cap₁.cutoff cap₂.cutoff
    cap₁.weight cap₂.weight hθ hη
  obtain ⟨k,θ,hθ',_,hm,hp'⟩ := hcap
  let cap : AdjacentRankCap := ⟨k,θ,hθ'⟩
  let μ := (1-θ)*(∑ x ∈ S, w x*(min (X x) (k+1) : ℕ)) +
    θ*(∑ x ∈ S, w x*(min (X x) (k+2) : ℕ))
  have hcInd (p : ℝ) := completedNode_cap_independence A (a+b) cap cap₁ cap₂ p
  have hμ : μ = A.encodedMean (a+b) cap := (hcInd h).1
  have hσ (p : ℝ) : cappedCenteredPower S w X k θ p μ = A.cappedVariance (a+b) cap p :=
    (hcInd p).2
  have hcost : (∑ x ∈ S, w x*F x) ≤ μ+B*p := by
    change (∑ x ∈ S, w x*F x) ≤ μ+B*
      (∑ x ∈ S.filter (fun x => ¬A.test (a+b) (A.pool (a+b) x.2 (A.mid (a+b)))), w x) at hm
    rwa [hfail] at hm
  have hnon : 0 ≤ p := hp.1
  have hM' : (0 : ℝ) ≤ A.M := by positivity
  refine ⟨cap,?_ ,?_⟩
  · have hbnd := mul_le_mul_of_nonneg_right hB hp.1
    rw [hmeanG,hμ] at hcost
    dsimp only [CompletedOrderData.signedMean] at hmean ⊢
    change _ ≤ _ + (lo : ℝ)-1 + e + _
    push_cast at hbnd ⊢
    linarith only [hmean,hcost,hbnd]
  · have hpr (u : ℝ) (hu : 1 ≤ u) :
        (cappedCenteredPower S w X k θ u μ)^(1/u) ≤
          centeredPowerNorm S w u F + 4*((a+b : ℕ) : ℝ)*A.M*p^(1/u) := by
      have hv := hp' u hu
      change _ ≤ centeredPowerNorm S w u F + 2*B*
        ((∑ x ∈ S.filter (fun x => ¬A.test (a+b) (A.pool (a+b) x.2 (A.mid (a+b)))), w x)^(1/u)) at hv
      rw [hfail] at hv
      refine hv.trans (add_le_add_right ?_ _)
      have hp₀ := Real.rpow_nonneg hp.1 (1/u)
      have hh := mul_le_mul_of_nonneg_right hB hp₀
      nlinarith only [hh]
    have hQ := capped_merger_risk S w X F k θ μ c ((a+b : ℕ) : ℝ) A.M p h
      (A.risk a cap₁ c h) (A.risk b cap₂ c h) hθ' hw hc (by positivity) hM' hp hh
      (by simpa only [hpowerG] using hrisk) hpr
    simpa only [CompletedOrderData.risk,hσ,Nat.cast_ofNat,Real.rpow_eq_pow] using hQ

end WindowTree
