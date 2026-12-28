module

public import Joined.NodeFinalWindow
public import Joined.NodeShortGrowth
public import Joined.NodeShortInputs

@[expose] public section

open WindowShort
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 12000000

open scoped Pointwise in
open Filter Topology in
theorem node_recovery_window {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (hp : PrecisionBound s K p)
    (hS : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99/100:ℝ) ≤ (p i).scale) :
    ∃ A₀ H₁ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ H₁ ∧ 1 ≤ C ∧
    ∀ (q J : ℕ) (β δ d T₀ : ℝ), 128 ≤ q → 4 ≤ J → q%2 = 0 →
    0 < β → β ≤ 1 → 0 < δ → δ < 1/20 → 1 ≤ T₀ →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ i in atTop,
    let a := s.params i
    let b := Split.pure a (K i)
    let m := b.m
    let N := b.N
    let n := a.n
    let r := a.r
    let K := b.K
    let g := b.g
    let I := initialSegment n m
    let P := b.P
    let c := (p i).coeff
    let h₀ := (p i).intercept
    let S := (p i).scale
    let B := s.family i
    let L := ⌊P^(11/10:ℝ)⌋₊
    let H := 10*q*L
    let ε := δ/(100*q)
    let z := J*r/q+1
    let D := P^(1/100:ℝ)
    let B₀ := (p i).budget b
    ∃ (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n),
      univ.map φ = I ∧ univ.map ψ = Iᶜ ∧ StrictMono φ ∧ StrictMono ψ ∧
    NodeScore I c ∧ Shifted B ∧ (∑ i ∈ I, c i = 0) ∧ (∑ i ∈ Iᶜ, c i = 0) ∧
      (∀ x, |c x| ≤ C) ∧ (∑ x, c x^2) ≤ r*S^2 ∧
    ∀ {s k l : ℕ} (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N),
    M ⊆ A → T ⊆ univ.map label →
    T = (univ.filter fun j : Fin s => j.val < T.card).map label →
    A.card+z = a.t → N+s+z = r*g → Aᶜ.card = k → (univ.map label)ᶜ.card = l →
    ∀ (w : Fin m → ℝ) (v : Fin N → ℝ),
    NodeWeights r K M.card S β w (fun x => c (φ x)) →
    NodeWeights r g T.card S β v (fun x => c (ψ x)) →
    let W₁ := 4*3*D*g/P^2
    NodeLeafScales k l r K g L H P S W₁ (4*D) (2*3) d ∧
    let root : RowVertex := (range r,r/q)
    ∃ internal leaves left right, NodeLayout q (r%2) root internal leaves left right ∧
      (∀ f : ℕ → ℝ, (∑ j ∈ leaves, ∑ x ∈ j.1, f x) = ∑ x ∈ range r, f x) ∧
    ∃ (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n),
      (∀ π, StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ) ∧
      (∀ ρ, StrictMono (τ ρ) ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ) ∧
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let Q := nodeRecipients label (left root).1 (right root).1
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (i : RowVertex) (x : Ω) := (x.2 • Q i.1).map ψ
    let O (x : Ω) := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
    let avg (f : Ω → ℝ) := ∑ x, nodeDesignMass F G x*f x
    let slots (V : Finset ℕ) (x : Ω) := (x.2 • Q V).map ψ
    let z₁ (i : ℕ) := (Q {i}).card
    (∀ x, 0 ≤ nodeDesignMass F G x) ∧ (∑ x, nodeDesignMass F G x) = 1 ∧
    (∀ i ∈ leaves,
      NodeLeafPools (fun x : Ω => σ x.1) (fun x => τ x.2) I slots i.1 z₁ g r W₁ ∧
      NodeLeafBias (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 c K g L H h₀ ε P (2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*C)))) ∧
      NodeLeafMoments (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 z₁ K g L H (modifiedRows I c K h₀ δ ε P B) (2*H₁+1) S) ∧
    ∀ goal : RowVertex → ℝ,
    (∀ i ∈ leaves, let t : ℝ := if i.1.card = 3 then 16 else 3
      let W := if i.1.card = 3 then P else S
      ∃ p : Ω → AdjacentRankCap,
        goal i ≤ avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => (z:ℝ))) ∧
        avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => |(z:ℝ)|^t)) ≤ T₀*W^t) →
    (∑ i ∈ leaves, goal i)/r ≤ (J:ℝ)/q +
      480*A₀*Real.exp ((6:ℝ)+1)*B₀/(δ^2*(q:ℝ)^(J-3)) + ξ*B₀ := by
  obtain ⟨A₀,H₁,hA₀,hH₁,hinputs⟩ := node_short_inputs hs hCase hLoc hp hS
  obtain ⟨hscale,hgrowth⟩ := node_short_growth hs hCase hLoc hp hS
  obtain ⟨C,hC,hfacts⟩ := precision_scoreFacts hp
  refine ⟨A₀,H₁,C,hA₀,hH₁,hC,?_⟩
  intro q J β δ d T₀ hq hJ heven hβ hb hδ hδ' hT ξ hξ
  let b₀ i := Split.pure (s.params i) (K i)
  let P₀ i := (b₀ i).P
  let S₀ i := (p i).scale
  let D₀ i := P₀ i^(1/100:ℝ)
  let B₁ i := (p i).budget (b₀ i)
  have hdata : ∀ᶠ i in atTop, P₀ i^(99/100:ℝ) ≤ S₀ i ∧ 1 ≤ D₀ i ∧ D₀ i ≤ P₀ i^(1/100:ℝ) ∧
      1 ≤ B₁ i ∧ B₁ i ≤ P₀ i^(1/100:ℝ) := by
    filter_upwards [hS,hgrowth] with i hi hj
    exact ⟨hi,hj.1,le_rfl,hj.2.1,hj.2.2.1⟩
  have hq₀ : 0 < q := by omega
  have hwindow := node_final_window atTop P₀ S₀ D₀ B₁ (fun i => (s.params i).r)
    q J A₀ 6 3 C β δ (δ/(100*q)) d T₀ hq hJ heven hA₀ (by norm_num) (by norm_num)
    (zero_lt_one.trans_le hC) hβ hb hδ hδ'.le (by positivity) le_rfl hT
    (location_scale_tendsto hs hCase hLoc) hs.2.1 hscale hdata ξ hξ
  filter_upwards [hwindow,hinputs q hq₀ δ hδ hδ',hgrowth,hfacts,hp.1.choose_spec.2,
    location_fractions hs hCase hLoc] with i hfin hinput hg hf hmono hfrac
  intro a b m N n r K' g I P c h₀ S B L H ε z D B₀
  obtain ⟨φ,ψ,hφ,hψ,hφ',hψ',hstrip,hmom⟩ := hinput
  obtain ⟨hvalid,_,_,_,hB,hadm,_⟩ := hs.1 i
  have hc : NodeScore I c := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy
      change x.val < y.val
      exact lt_of_lt_of_le (mem_filter.mp hx).2
        (not_lt.mp (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · intro x y h hxy
      apply hmono.1 x y h.le
      simpa only [I,initialSegment,mem_filter,mem_univ,true_and] using hxy
    · intro x hx y hy
      exact hmono.2.2.2.2.2.1 x y (mem_filter.mp hx).2
        (not_lt.mp (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hi : ∑ x ∈ I,c x = 0 := hf.inside
  have ho : ∑ x ∈ Iᶜ,c x = 0 := hf.outside
  have hzero : ∑ x,c x = 0 := by rw [← sum_add_sum_compl I c,hi,ho,add_zero]
  have hcoef : ∀ x, |c x| ≤ C := hf.step.1
  have hr : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hvalid.1)
  have hss : (∑ x,c x^2) ≤ r*S^2 := by
    rw [mul_comm]
    exact ((eq_div_iff hr.ne').mp hf.scale_sq).ge
  refine ⟨φ,ψ,hφ,hψ,hφ',hψ',hc,hB,hi,ho,hcoef,hss,?_⟩
  intro s₁ k l A M label T hM hT' hprefix ht hn hk hl w v hw hv
  let A' := initialSegment m K'
  let B' := initialSegment N g
  have ha : A'.card = K' := by
    have hm : K' ≤ m := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans hfrac.1
    exact card_initialSegment hm
  have hb' : B'.card = g := by
    have hn' : g ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hfrac.2.1
    exact card_initialSegment hn'
  exact hfin φ ψ I hφ hψ hφ' hψ' A M label T hM hT' hprefix ht (Nat.add_comm _ _) hn hk hl
    (Real.sq_sqrt (Nat.cast_nonneg _)).symm hg.2.2.2.2.1 hg.2.2.2.1 (hg.2.2.2.2.2 s₁ z hn)
    w v c h₀ B hc hB hadm.2 hzero hi hcoef hf.intercept hss hw hv
    (fun j hj _ => hstrip j hj) H₁ A' B' ha hb' (hmom A' B' ha hb')

end Window.Pairs
