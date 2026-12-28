module

public import Joined.Tree.DesignatedCapStatistics

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The actual conditional node satisfies the signed mean and energy
recursions with the same parent cap. The error is charged to failure
on the designated repair pool. -/
theorem designated_node_estimate {m N n r a b : ℕ}
    (A : CompletedOrderData m N n) (hD : Shifted A.family)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (R T : Row n) (hRT : Disjoint R T)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪T))
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hT : 4*T.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (c h e : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let w := pairedCapWeight cap₁.weight cap₂.weight
    let G (π : GreedyOrderPair m N) :=
      let x := designatedCappedBlock A R a cap₁ π.1.1 π.2 0 0
      x+designatedCappedBlock A T b cap₂ π.1.2 π.2
        (((a*A.K : ℕ) : ℤ)+x).toNat (((a*A.g-R.card : ℕ) : ℤ)-x).toNat
    let g := fun x => (G x : ℝ)
    designatedSignedMean A R a cap₁ + designatedSignedMean A T b cap₂ ≤ (∑ x ∈ S, w x*g x)+e →
    (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
      (13/10)*(designatedRisk A R a cap₁ c h+designatedRisk A T b cap₂ c h) →
    ∃ cap : AdjacentRankCap,
      designatedSignedMean A R a cap₁ + designatedSignedMean A T b cap₂ ≤
        designatedSignedMean A (R∪T) (a+b) cap + e + 2*(a+b)*A.M*designatedFailure A (R∪T) (a+b) ∧
      designatedRisk A (R∪T) (a+b) cap c h ≤ (3/2)*(designatedRisk A R a cap₁ c h+designatedRisk A T b cap₂ c h) +
        120*(1+c)*((a+b : ℕ) : ℝ)^2*(A.M : ℝ)^2*(designatedFailure A (R∪T) (a+b))^(2/h : ℝ) := by
  intro S w G g hmean hrisk
  let lo := A.lo (a+b)
  let hi := A.hi (a+b)
  let p := designatedFailure A (R∪T) (a+b)
  let B := ((encodeCutoff lo hi-1 : ℕ) : ℝ)
  let X (x : GreedyOrderPair m N) := designatedEncodedCutoff A (R∪T) (a+b) x.2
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
  have hcert (π : GreedyOrderPair m N) : G π ∈ Set.Icc lo hi ∧
      (A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) π.2 (G π)) ∨ G π ≤ A.mid (a+b)) := by
    have ht := designated_capped_greedy_certificate A hD hd hsep R T hRT hfree ha hb hclip hab hba
      hrows hMK hMg hI hO hrg hR hT cap₁ cap₂ π
    exact ⟨mem_Icc.mp ht.1,ht.2⟩
  have hLower (π : GreedyOrderPair m N) : lo ≤ G π := (hcert π).1.1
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
  have hfail : (∑ x ∈ S.filter (fun x => ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) x.2 (A.mid (a+b)))), w x) = p := by
    rw [sum_filter]
    have he (x : GreedyOrderPair m N) :
        (if ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) x.2 (A.mid (a+b))) then w x else 0) =
          w x*(if ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) x.2 (A.mid (a+b))) then 1 else 0) := by
      split_ifs <;> simp
    simp only [he]
    refine (greedy_cap_order_marginal m N cap₁.weight cap₂.weight hθ hη
      (fun π => if ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) π (A.mid (a+b))) then (1 : ℝ) else 0)).trans ?_
    dsimp only [p,designatedFailure]
    exact expect_congr rfl (fun π _ => by split_ifs <;> rfl)
  have hlo : lo < A.mid (a+b) := by
    change -((a+b : ℕ) : ℤ)*A.M < -((a+b : ℕ) : ℤ)*A.L
    exact mul_lt_mul_of_neg_left (by exact_mod_cast (show A.L < A.M by omega))
      (neg_lt_zero.mpr (by exact_mod_cast (show 0 < a+b by omega)))
  have hhi : A.mid (a+b) ≤ hi := by
    change -((a+b : ℕ) : ℤ)*A.L ≤ ((a+b : ℕ) : ℤ)*A.L
    have hh : 0 ≤ (((a+b : ℕ) : ℤ)*A.L) := by positivity
    linarith
  have hcap := completed_chain_moment_cap S w lo (A.mid (a+b)) hi hlo hhi
    (fun π : GreedyOrderPair m N => designatedCompletedPool A (R∪T) (a+b) π.2)
    (A.test (a+b)) G hw hn (fun π _ => (hcert π).1) (fun π _ => (hcert π).2)
  obtain ⟨k,θ,hθ',_,hm,hp'⟩ := hcap
  let cap : AdjacentRankCap := ⟨k,θ,hθ'⟩
  let μ := (1-θ)*(∑ x ∈ S, w x*(min (X x) (k+1) : ℕ)) +
    θ*(∑ x ∈ S, w x*(min (X x) (k+2) : ℕ))
  have hcInd (p : ℝ) := designated_cap_independence A (R∪T) (a+b) cap cap₁ cap₂ p
  have hμ : μ = designatedEncodedMean A (R∪T) (a+b) cap := (hcInd h).1
  have hσ (p : ℝ) : cappedCenteredPower S w X k θ p μ = designatedCappedVariance A (R∪T) (a+b) cap p :=
    (hcInd p).2
  have hcost : (∑ x ∈ S, w x*F x) ≤ μ+B*p := by
    change (∑ x ∈ S, w x*F x) ≤ μ+B*
      (∑ x ∈ S.filter (fun x => ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) x.2 (A.mid (a+b)))), w x) at hm
    rwa [hfail] at hm
  have hnon : 0 ≤ p := hp.1
  have hM' : (0 : ℝ) ≤ A.M := by positivity
  refine ⟨cap,?_ ,?_⟩
  · have hbnd := mul_le_mul_of_nonneg_right hB hp.1
    rw [hmeanG,hμ] at hcost
    dsimp only [designatedSignedMean] at hmean ⊢
    change _ ≤ _ + (lo : ℝ)-1 + e + _
    push_cast at hbnd ⊢
    linarith only [hmean,hcost,hbnd]
  · have hpr (u : ℝ) (hu : 1 ≤ u) :
        (cappedCenteredPower S w X k θ u μ)^(1/u) ≤
          centeredPowerNorm S w u F + 4*((a+b : ℕ) : ℝ)*A.M*p^(1/u) := by
      have hv := hp' u hu
      change _ ≤ centeredPowerNorm S w u F + 2*B*
        ((∑ x ∈ S.filter (fun x => ¬A.test (a+b) (designatedCompletedPool A (R∪T) (a+b) x.2 (A.mid (a+b)))), w x)^(1/u)) at hv
      rw [hfail] at hv
      refine hv.trans (add_le_add_right ?_ _)
      have hp₀ := Real.rpow_nonneg hp.1 (1/u)
      have hh := mul_le_mul_of_nonneg_right hB hp₀
      nlinarith only [hh]
    have hQ := capped_merger_risk S w X F k θ μ c ((a+b : ℕ) : ℝ) A.M p h
      (designatedRisk A R a cap₁ c h) (designatedRisk A T b cap₂ c h) hθ' hw hc (by positivity) hM' hp hh
      (by simpa only [hpowerG] using hrisk) hpr
    simpa only [designatedRisk,hσ,Nat.cast_ofNat,Real.rpow_eq_pow] using hQ

end WindowTree
