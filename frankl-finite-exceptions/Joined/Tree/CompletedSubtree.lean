module

public import Joined.Tree.CapTreeConstruction
public import Joined.Tree.CompletedNodeEstimate
public import Joined.Tree.GroupSubtrees

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

/-- A completed subtree has actual capped root law. Its repair losses
are charged to its nodes, and the same cap satisfies the moment bound.
The greedy mean and risk estimates are the local §24.2 inputs. -/
theorem actual_completed_subtree_when {m N n r : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M) (hq : 0 < A.q)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (c h μ gain base charge : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h)
    (hb : 0 ≤ base) (hcharge : 0 ≤ charge)
    (pairs leafCost err : ℕ → ℝ)
    (fits : MergeShape → Prop)
    (hchildren : ∀ l s, fits (.split l s) → fits l ∧ fits s)
    (hleaf : ∀ k, fits (.leaf k) → A.q ≤ k+1 → 5*(k+1) ≤ 3*r → ∃ cap : AdjacentRankCap,
      μ*((k+1 : ℕ) : ℝ)+gain*pairs (k+1) ≤ A.signedMean (k+1) cap+leafCost (k+1) ∧
      A.risk (k+1) cap c h ≤ base*((k+1 : ℕ) : ℝ))
    (hrepair : ∀ b, A.q ≤ b → 5*b ≤ 3*r →
      120*(1+c)*(b : ℝ)^2*(A.M : ℝ)^2*(A.failure b)^(2/h : ℝ) ≤ charge*b)
    (hmerge : ∀ l s, fits (.split l s) →
      let a := l.rows
      let b := s.rows
      A.q ≤ a → A.q ≤ b → a ≤ 4*b → b ≤ 4*a → 5*(a+b) ≤ 3*r →
      ∀ cap₁ cap₂ : AdjacentRankCap,
      A.risk a cap₁ c h ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*a →
      A.risk b cap₂ c h ≤ ((base+2*charge)*(3/2 : ℝ)^s.height-2*charge)*b →
      let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
      let w := pairedCapWeight cap₁.weight cap₂.weight
      let g := fun x => (A.greedy a b cap₁ cap₂ x : ℝ)
      A.signedMean a cap₁+A.signedMean b cap₂ ≤ (∑ x ∈ S, w x*g x)+err (a+b) ∧
      (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
        (13/10)*(A.risk a cap₁ c h+A.risk b cap₂ c h))
    (t : MergeShape) (hf : CompletedNodesFit A.q r t ∧ fits t) :
    ∃ cap : AdjacentRankCap,
      μ*t.rows+gain*groupedLeafSum (fun extra => pairs (extra+1)) t ≤
        A.signedMean t.rows cap+
          t.capBudget (fun u => err u.rows+2*u.rows*A.M*A.failure u.rows)+
          groupedLeafSum (fun extra => leafCost (extra+1)) t ∧
      A.risk t.rows cap c h ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  let valid (t : MergeShape) (s : ℕ × AdjacentRankCap) := s.1 = t.rows
  let mean (s : ℕ × AdjacentRankCap) := A.signedMean s.1 s.2
  let moment (s : ℕ × AdjacentRankCap) := A.risk s.1 s.2 c h
  let fits' (u : MergeShape) := CompletedNodesFit A.q r u ∧ fits u
  have hchildren' (l r' : MergeShape) (hf' : fits' (.split l r')) :
      fits' l ∧ fits' r' := by
    obtain ⟨hL,hR⟩ := hf'.1.2.2.2.2
    obtain ⟨hl,hr⟩ := hchildren l r' hf'.2
    exact ⟨⟨hL,hl⟩,⟨hR,hr⟩⟩
  have hfit (t : MergeShape) (hf' : CompletedNodesFit A.q r t) : A.q ≤ t.rows :=
    by cases t <;> exact hf'.1
  have hleaf' (extra : ℕ) (hf' : fits' (.leaf extra)) :
      ∃ s : ℕ × AdjacentRankCap, valid (.leaf extra) s ∧
        μ*(.leaf extra : MergeShape).rows+gain*pairs (extra+1) ≤ mean s+leafCost (extra+1) ∧
        moment s ≤ base*(.leaf extra : MergeShape).rows := by
    obtain ⟨cap,hmean,hRisk⟩ := hleaf extra hf'.2 hf'.1.1 hf'.1.2
    exact ⟨(extra+1,cap),rfl,hmean,hRisk⟩
  have hstep (l r' : MergeShape) (s u : ℕ × AdjacentRankCap)
      (hs : fits' (.split l r')) (hls : valid l s) (hrs : valid r' u)
      (hRl : moment s ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows)
      (hRr : moment u ≤ ((base+2*charge)*(3/2 : ℝ)^r'.height-2*charge)*r'.rows) :
      ∃ v : ℕ × AdjacentRankCap, valid (.split l r') v ∧
        mean s+mean u ≤ mean v+ (err (.split l r' : MergeShape).rows+
          2*(.split l r' : MergeShape).rows*A.M*A.failure (.split l r' : MergeShape).rows) ∧
        moment v ≤ (3/2)*(moment s+moment u)+charge*(.split l r' : MergeShape).rows := by
    let a := l.rows
    let b := r'.rows
    obtain ⟨hq',hrows,hab,hba,hleft,hright⟩ := hs.1
    have haq := hfit l hleft
    have hbq := hfit r' hright
    change s.1 = a at hls
    change u.1 = b at hrs
    dsimp only [moment] at hRl hRr
    rw [hls] at hRl
    rw [hrs] at hRr
    obtain ⟨hm,hrisk⟩ := hmerge l r' hs.2 haq hbq hab hba hrows s.2 u.2 hRl hRr
    obtain ⟨v,hmean,hRisk⟩ := completed_node_estimate A hD hd hsep
      (hq.trans_le haq) (hq.trans_le hbq) hL hclip hab hba hrows hMK hMg hI hO
      s.2 u.2 c h (err (a+b)) hc hh hm hrisk
    have hrep := hrepair (a+b) hq' hrows
    refine ⟨(a+b,v),rfl,?_,?_⟩
    · change A.signedMean s.1 s.2+A.signedMean u.1 u.2 ≤ A.signedMean (a+b) v+
        (err (a+b)+2*((a+b : ℕ) : ℝ)*A.M*A.failure (a+b))
      rw [hls,hrs,← add_assoc]
      push_cast
      exact hmean
    · dsimp only [moment,MergeShape.rows]
      rw [hls,hrs]
      exact hRisk.trans (add_le_add_right hrep _)
  obtain ⟨s,hs,hm,hR⟩ := construct_capped_tree_when_controlled t fits' hf hchildren'
    valid mean moment (fun u => err u.rows+2*u.rows*A.M*A.failure u.rows)
    (fun extra => pairs (extra+1)) (fun extra => leafCost (extra+1))
    μ gain base charge hb hcharge hleaf' hstep
  change s.1 = t.rows at hs
  exact ⟨s.2,by simpa only [mean,hs] using hm,by simpa only [moment,hs] using hR⟩

/-- The capped subtree estimate when the local merger bounds hold
for every pair of caps. -/
theorem actual_completed_subtree {m N n r : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M) (hq : 0 < A.q)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (c h μ gain base charge : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h)
    (hb : 0 ≤ base) (hcharge : 0 ≤ charge)
    (pairs leafCost err : ℕ → ℝ)
    (hleaf : ∀ b, A.q ≤ b → 5*b ≤ 3*r → ∃ cap : AdjacentRankCap,
      μ*b+gain*pairs b ≤ A.signedMean b cap+leafCost b ∧
      A.risk b cap c h ≤ base*b)
    (hrepair : ∀ b, A.q ≤ b → 5*b ≤ 3*r →
      120*(1+c)*(b : ℝ)^2*(A.M : ℝ)^2*(A.failure b)^(2/h : ℝ) ≤ charge*b)
    (hmerge : ∀ a b, A.q ≤ a → A.q ≤ b → a ≤ 4*b → b ≤ 4*a → 5*(a+b) ≤ 3*r →
      ∀ cap₁ cap₂ : AdjacentRankCap,
      let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
      let w := pairedCapWeight cap₁.weight cap₂.weight
      let g := fun x => (A.greedy a b cap₁ cap₂ x : ℝ)
      A.signedMean a cap₁+A.signedMean b cap₂ ≤ (∑ x ∈ S, w x*g x)+err (a+b) ∧
      (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
        (13/10)*(A.risk a cap₁ c h+A.risk b cap₂ c h))
    (t : MergeShape) (hf : CompletedNodesFit A.q r t) :
    ∃ cap : AdjacentRankCap,
      μ*t.rows+gain*groupedLeafSum (fun extra => pairs (extra+1)) t ≤
        A.signedMean t.rows cap+
          t.capBudget (fun u => err u.rows+2*u.rows*A.M*A.failure u.rows)+
          groupedLeafSum (fun extra => leafCost (extra+1)) t ∧
      A.risk t.rows cap c h ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows := by
  exact actual_completed_subtree_when A hD hd hsep hL hclip hq hMK hMg hI hO
    c h μ gain base charge hc hh hb hcharge pairs leafCost err (fun _ => True) (fun _ _ _ => ⟨trivial,trivial⟩)
    (fun k _ => hleaf (k+1)) hrepair
    (fun l s _ ha hb' hab hba hs cap₁ cap₂ _ _ => hmerge l.rows s.rows ha hb' hab hba hs cap₁ cap₂)
    t ⟨hf,trivial⟩

end WindowTree

namespace WindowTree

/-- At the root there is no greedy merge. Summing the estimates of
the two capped child laws gives the row mean and pair gain, with
all errors charged along completed branches. -/
theorem completed_caps_root_bound {m N n r q J : ℕ} (A : CompletedOrderData m N n)
    (hq : 20 ≤ q) (hr : q*q ≤ r) (l s : MergeShape)
    (hshape : groupedIntervalShape q (r%q) 0 (r/q) (r/q) = .split l s)
    (cap₁ cap₂ : AdjacentRankCap) (μ gain B : ℝ) (hgain : 0 ≤ gain)
    (charge : MergeShape → ℝ) (hnonneg : 0 ≤ charge (.split l s))
    (hbranch : maximumBranchCharge charge (.split l s) ≤ B)
    (hleft : μ*l.rows+gain*groupedLeafSum (fun extra => (((extra+1)/2 : ℕ) : ℝ)) l ≤
      A.signedMean l.rows cap₁+
        l.capBudget (fun u => charge u*u.rows)+
        groupedLeafSum (fun k => charge (.leaf k)*(.leaf k : MergeShape).rows) l)
    (hright : μ*s.rows+gain*groupedLeafSum (fun extra => (((extra+1)/2 : ℕ) : ℝ)) s ≤
      A.signedMean s.rows cap₂+
        s.capBudget (fun u => charge u*u.rows)+
        groupedLeafSum (fun k => charge (.leaf k)*(.leaf k : MergeShape).rows) s)
    (hroot : A.signedMean l.rows cap₁+A.signedMean s.rows cap₂ ≤ ((J*r/q : ℕ) : ℝ)+1) :
    μ+gain/3 ≤ (J : ℝ)/q+1/(r : ℝ)+B := by
  let t := MergeShape.split l s
  let pairs (k : ℕ) : ℝ := ((k+1)/2 : ℕ)
  let cost (u : MergeShape) := charge u*u.rows
  have hq' : 0 < q := by omega
  have hr' : 0 < r := (Nat.mul_pos hq' hq').trans_le hr
  have hcnt : 0 < r/q := hq'.trans_le ((Nat.le_div_iff_mul_le hq').mpr hr)
  have hrows : t.rows = r := by
    change (.split l s : MergeShape).rows = r
    rw [← hshape,groupedIntervalShape_rows _ _ _ _ _ hq' hcnt,groupIntervalRows_all hq' hr]
  have hp : (r : ℝ) ≤ 3*groupedLeafSum pairs t := by
    rw [← hrows]
    dsimp only [t]
    rw [← hshape]
    exact groupedIntervalShape_pairs q (r%q) 0 (r/q) (r/q) (by omega) hcnt le_rfl
  have hcost := (bound_weighted_node_charges t charge).trans
    (mul_le_mul_of_nonneg_right hbranch (Nat.cast_nonneg t.rows))
  have hsum : μ*r+gain*groupedLeafSum pairs t ≤ ((J*r/q : ℕ) : ℝ)+1+B*r := by
    have ht : l.rows+s.rows = r := hrows
    have ht' : (l.rows : ℝ)+(s.rows : ℝ) = r := by exact_mod_cast ht
    rw [hrows] at hcost
    change l.capBudget cost+s.capBudget cost+cost t+
      (groupedLeafSum (fun k => cost (.leaf k)) l+groupedLeafSum (fun k => cost (.leaf k)) s) ≤
        B*r at hcost
    have hc : 0 ≤ cost t := mul_nonneg hnonneg (Nat.cast_nonneg t.rows)
    change μ*r+gain*(groupedLeafSum pairs l+groupedLeafSum pairs s) ≤ _
    linarith only [hleft,hright,hroot,hcost,hc,congrArg (μ * ·) ht']
  have hdiv : ((J*r/q : ℕ) : ℝ) ≤ (J : ℝ)/q*r := by
    have h : ((J*r/q : ℕ) : ℝ)*q ≤ (J : ℝ)*r := by exact_mod_cast Nat.div_mul_le_self (J*r) q
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hq')).mpr h
  have hyr : (r : ℝ)*(gain/3) ≤ gain*groupedLeafSum pairs t := by
    linarith only [mul_le_mul_of_nonneg_right hp hgain]
  have hr'' : (0 : ℝ) < r := Nat.cast_pos.mpr hr'
  apply le_of_mul_le_mul_right _ hr''
  simp only [add_mul,div_mul_cancel₀ _ hr''.ne']
  linarith only [hsum,hyr,hdiv]

end WindowTree
