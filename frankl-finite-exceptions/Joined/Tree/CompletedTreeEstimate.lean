module

public import Joined.Tree.CompletedMeanCharge
public import Joined.Tree.CompletedRootLaw
public import Joined.Tree.CompletedSubtree

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

/-- Root charges and failures at infeasible completed sizes are
absent from the branch budget. -/
noncomputable def completedBranchFailure {m N n : ℕ} (A : CompletedOrderData m N n)
    (r b : ℕ) : ℝ :=
  if A.q ≤ b ∧ 5*b ≤ 3*r then A.failure b else 0

/-- From the first-group mean law and the two §24.2 greedy estimates,
assemble the actual bounded-cap tree. The root reads the two resulting
caps from opposite ends, and uses the admissibility contradiction. -/
theorem actual_capped_group_tree {a : Parameters} {m N deleted z₀ : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
    (hshift : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hq : 20 ≤ A.q) (hr : A.q*A.q ≤ a.r) (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N)
    (hparts : (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*A.K) (hg : N+z₀ ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hzt : z₀+deleted ≤ a.t) (hbudget : z₀ = A.J*a.r/A.q+1)
    (hrow : A.K+A.g = a.d)
    (c h μ gain base charge C B : ℝ) (hc : 0 < c) (hh : 2 ≤ h) (hC : 0 ≤ C)
    (hgain : 0 ≤ gain) (hbase : 0 ≤ base) (hcharge : 0 ≤ charge)
    (E : ℝ) (hE : C*(2*(base+2*charge))/c/A.K ≤ E)
    (hleaf : ∀ k, A.q ≤ k → k ≤ A.q+1 → 5*k ≤ 3*a.r →
      ∃ cap : AdjacentRankCap, μ*k+gain*((k/2 : ℕ) : ℝ) ≤ A.signedMean k cap+
        (E*(k : ℝ)^(-83/200 : ℝ)+2*A.M*A.failure k)*k ∧ A.risk k cap c h ≤ base*k)
    (hrepair : ∀ b, A.q ≤ b → 5*b ≤ 3*a.r →
      120*(1+c)*(b : ℝ)^2*(A.M : ℝ)^2*(A.failure b)^(2/h : ℝ) ≤ charge*b)
    (hmerge : ∀ l r, A.q ≤ l → A.q ≤ r → l ≤ 4*r → r ≤ 4*l → 5*(l+r) ≤ 3*a.r →
      ∀ cap₁ cap₂ : AdjacentRankCap,
      let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
      let w := pairedCapWeight cap₁.weight cap₂.weight
      let g := fun x => (A.greedy l r cap₁ cap₂ x : ℝ)
      let s₁ := A.cappedVariance l cap₁ h ^ (1/h : ℝ)
      let s₂ := A.cappedVariance r cap₂ h ^ (1/h : ℝ)
      A.signedMean l cap₁+A.signedMean r cap₂ ≤ (∑ x ∈ S, w x*g x)+
        C*s₁*s₂/(((l+r : ℕ) : ℝ)*A.K) ∧
      (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
        (13/10)*(A.risk l cap₁ c h+A.risk r cap₂ c h)) :
    let t := groupedIntervalShape A.q (a.r%A.q) 0 (a.r/A.q) (a.r/A.q)
    maximumBranchCharge (fun u => E*(u.rows : ℝ)^(-83/200 : ℝ)+2*A.M*completedBranchFailure A a.r u.rows) t ≤ B →
    μ+gain/3 ≤ (A.J : ℝ)/A.q+1/(a.r : ℝ)+B := by
  intro t hbranch
  let err (b : ℕ) := E*(b : ℝ)^(-83/200 : ℝ)
  let cost (u : MergeShape) := err u.rows+2*A.M*completedBranchFailure A a.r u.rows
  let rawCost (u : MergeShape) := err u.rows+2*A.M*A.failure u.rows
  have hq' : 0 < A.q := by omega
  have hcount : 0 < a.r/A.q := hq'.trans_le ((Nat.le_div_iff_mul_le hq').mpr hr)
  have hK : 0 < A.K := by omega
  have hfit := grouped_depth_fit A.q (a.r%A.q) 0 (a.r/A.q) (a.r/A.q) hq' hcount (by omega)
  have hGrowth := groupedIntervalShape_growth A.q (a.r%A.q) 0 (a.r/A.q) (a.r/A.q) (by omega) hcount
  obtain ⟨l,s,ht,hlfit,hsfit⟩ := grouped_root_subtrees_fit hq hr
  change t = .split l s at ht
  change CompletedDepthFit A.q t at hfit
  change GroupBranchGrowth A.q t at hGrowth
  rw [ht] at hfit hGrowth
  obtain ⟨hld,hsd⟩ := hfit.2
  have htrows : t.rows = a.r :=
    (groupedIntervalShape_rows _ _ _ _ _ hq' hcount).trans (groupIntervalRows_all hq' hr)
  have hsum : l.rows+s.rows = a.r := by rwa [ht] at htrows
  have hr₁ : l.rows ≤ 4*s.rows := by have := hGrowth.1; omega
  have hr₂ : s.rows ≤ 4*l.rows := by have := hGrowth.2.1; omega
  have hsize (v : MergeShape) (hv : CompletedNodesFit A.q a.r v) : 5*v.rows ≤ 3*a.r := by
    cases v with
    | leaf _ => exact hv.2
    | split _ _ => exact hv.2.1
  have hcost : 0 ≤ cost (.split l s) := by
    have hE' : 0 ≤ E := (by positivity : 0 ≤ C*(2*(base+2*charge))/c/A.K).trans hE
    change 0 ≤ err (l.rows+s.rows)+2*A.M*completedBranchFailure A a.r (l.rows+s.rows)
    unfold err completedBranchFailure
    have hroot : ¬(A.q ≤ l.rows+s.rows ∧ 5*(l.rows+s.rows) ≤ 3*a.r) := by
      have hr' : 0 < a.r := (Nat.mul_pos hq' hq').trans_le hr
      omega
    rw [ite_eq_right hroot]
    positivity
  have hsub (v : MergeShape) (hv : CompletedNodesFit A.q a.r v) (hdepth : CompletedDepthFit A.q v) :
      ∃ cap : AdjacentRankCap,
        μ*v.rows+gain*groupedLeafSum (fun k => (((k+1)/2 : ℕ) : ℝ)) v ≤
          A.signedMean v.rows cap+
            v.capBudget (fun u => cost u*u.rows)+
            groupedLeafSum (fun k => cost (.leaf k)*(.leaf k : MergeShape).rows) v := by
    have hlocal : ∀ l s, CompletedDepthFit A.q (.split l s) →
        let a₁ := l.rows
        let b := s.rows
        A.q ≤ a₁ → A.q ≤ b → a₁ ≤ 4*b → b ≤ 4*a₁ → 5*(a₁+b) ≤ 3*a.r →
        ∀ cap₁ cap₂ : AdjacentRankCap,
        A.risk a₁ cap₁ c h ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*a₁ →
        A.risk b cap₂ c h ≤ ((base+2*charge)*(3/2 : ℝ)^s.height-2*charge)*b →
        let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
        let w := pairedCapWeight cap₁.weight cap₂.weight
        let g := fun x => (A.greedy a₁ b cap₁ cap₂ x : ℝ)
        A.signedMean a₁ cap₁+A.signedMean b cap₂ ≤ (∑ x ∈ S, w x*g x)+err (a₁+b)*((a₁+b : ℕ) : ℝ) ∧
        (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
          (13/10)*(A.risk a₁ cap₁ c h+A.risk b cap₂ c h) := by
      intro l' s' hf a' b' hql hqs hab hba hrows cap₁ cap₂ hR₁ hR₂
      obtain ⟨hm,hrisk⟩ := hmerge a' b' hql hqs hab hba hrows cap₁ cap₂
      refine ⟨hm.trans (add_le_add le_rfl ?_),hrisk⟩
      have hdepth' (v : MergeShape) (hh : CompletedDepthFit A.q v) :
          2^v.height ≤ 2*v.rows := by cases v with | leaf _ => exact hh.2.2 | split _ _ => exact hh.1
      have h := completed_mean_charge_of_depth A l' s' cap₁ cap₂ c h C base charge hc hC hK hbase hcharge
        (hq'.trans_le hql) (hq'.trans_le hqs) (hdepth' _ hf.2.1) (hdepth' _ hf.2.2) hR₁ hR₂
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE ?_) (by positivity))
      exact Real.rpow_nonneg (by positivity) _
    obtain ⟨cap,hm,_⟩ := actual_completed_subtree_when A hshift hd hsep hL hclip hq' hMK hMg hI hO
      c h μ gain base charge hc.le hh hbase hcharge (fun k => ((k/2 : ℕ) : ℝ))
      (fun k => (err k+2*A.M*A.failure k)*k) (fun k => err k*k) (CompletedDepthFit A.q)
      (fun l s hf => hf.2) (fun k hf hqk hk => hleaf (k+1) hqk hf.2.1 hk) hrepair
      hlocal v ⟨hv,hdepth⟩
    refine ⟨cap,hm.trans_eq ?_⟩
    have hcongr := completed_node_charges_congr A.q a.r v hv
      (fun u => rawCost u*u.rows) (fun u => cost u*u.rows)
      (fun u hq' hr' => by simp only [rawCost,cost,completedBranchFailure,ite_eq_left (And.intro hq' hr')])
    have he : (fun u : MergeShape => err u.rows*u.rows+2*u.rows*A.M*A.failure u.rows) =
        fun u => rawCost u*u.rows := by
      funext u
      dsimp [rawCost]
      ring
    rw [he,hcongr.1]
    exact congrArg (fun x => A.signedMean v.rows cap+v.capBudget (fun u => cost u*u.rows)+x) hcongr.2
  obtain ⟨cap₁,hm₁⟩ := hsub l hlfit hld
  obtain ⟨cap₂,hm₂⟩ := hsub s hsfit hsd
  have hb : A.J*l.rows/A.q+A.J*s.rows/A.q < z₀ :=
    (root_budget hq').trans_le (by rw [hsum,hbudget])
  have hroot := completed_randomized_root_deleted A hD hshift hd hsep hparts hwidth hg hz₀ hzt
    hsum hb hrow (hsize l hlfit) (hsize s hsfit) hr₁ hr₂ (by omega) hMK hMg hI hO cap₁ cap₂
  have hroot' : A.signedMean l.rows cap₁+A.signedMean s.rows cap₂ ≤ ((A.J*a.r/A.q : ℕ) : ℝ)+1 := by
    rw [hbudget,Nat.cast_add,Nat.cast_one] at hroot
    linarith only [hroot]
  exact completed_caps_root_bound A hq hr l s ht cap₁ cap₂ μ gain B hgain cost hcost
    (by rwa [← ht]) hm₁ hm₂ hroot'

end WindowTree
