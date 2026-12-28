module

public import Joined.NodeAllowedComparison
public import Joined.NodeLeafMoments

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

theorem node_allowed_leaf (Z D M decay : ℝ) (hZ : 0 ≤ Z) (hD : 1 ≤ D) :
    ∃ J H C₂ : ℝ,
    ∀ {Ω : Type*} [Fintype Ω] {m N n r : ℕ}
    (mass : Ω → ℝ) (hmass : ∀ x, 0 ≤ mass x) (hunit : ∑ x, mass x = 1)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (R₀ : Finset ℕ → Ω → Row n)
    (u : Finset ℕ) (z₀ : ℕ → ℕ)
    (c : Fin n → ℝ) (k g L' M' q' J' : ℕ) (h₀ δ ε' P : ℝ) (D' : Family n)
    (hq' : 2 < q') (S W' W₀ H₀ : ℝ)
    (hs : NodeLeafScales m N r k g L' M' P S W' W₀ D 0)
    (hc : NodeScore I c) (hD' : Shifted D') (hi : ∑ i ∈ I, c i = 0) (ho : ∑ i ∈ Iᶜ, c i = 0)
    (hz : ∀ i, |c i| ≤ Z) (hss : (∑ i, c i^2) ≤ r*S^2)
    (hu : u.card = 2) (hpool : NodeLeafPools σ τ I R₀ u z₀ g r W')
    (hmom : NodeLeafMoments mass σ τ R₀ u z₀ k g L' M' (modifiedRows I c k h₀ δ ε' P D') H₀ S) (weight : Ω → ℝ → ℝ → ℝ),
    ∃ (i j : ℕ) (A₁ A₂ : Row m) (B₁ B₂ : Row N), i ∈ u ∧ j ∈ u ∧ i ≠ j ∧
      A₁.card = k ∧ A₂.card = k ∧ B₁.card+z₀ i = g ∧ B₂.card+z₀ j = g ∧
      Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ ∧
    let F := R₀ {i}
    let G := R₀ {j}
    let cap := 2^16*(2*H₀)
    let l := -(M':ℤ)
    let h := (L':ℤ)
    let O x := nodeOrder (σ x) (τ x) I c k g L' M' q' J' h₀ δ ε' P D'
    let f x := nodeTrial (σ x) (τ x) (F x) M' (modifiedRows I c k h₀ δ ε' P D')
    let g₀ x := nodeTrial (σ x) (τ x) (G x) M' (modifiedRows I c k h₀ δ ε' P D')
    let c₁ x := nodeCentered (σ x) c
    let c₂ x := nodeCentered (τ x) c
    let v x := nodeVariance (σ x) (τ x) c r P
    let L := 2*Z
    let ε := 2*W₀/P^2
    (∀ x, AllowedWeight (weight x) ((contrastVariance (1/((r:ℝ)-1)) (v x)).toNNReal) M decay) →
    let η := 1/(2*D)
    let K := P^2
    let C₀ := 8*L*J/η + 4*M*L^2 + 800*J/η^2
    let C₁ := 10*L*J/η
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
    let a := l+l
    let b := h+h
    let s (x : Ω) (z : ℤ) := (A₁.card : ℤ)+A₂.card+z
    let t (x : Ω) (z : ℤ) := (B₁.card : ℤ)+B₂.card-z
    let d (x : Ω) := trialSplitWeight A₁ A₂ B₁ B₂ (c₁ x) (c₂ x) P (weight x)
    let L₀ := max 1 M
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    let C := 1 + R
    let E₀ := 4*C₂*(S/K+(ε+1/K)*S/P)*S
    let ρ (z : ℤ) := D*(ε+(1+z.natAbs)/K)
    let base (x : Ω) := trialCentralPrimitive A₁ A₂ B₁ B₂ l h
      (f x) (g₀ x) (c₁ x) (c₂ x) P (weight x)
    let W := fun x => (ℤ → TrialOrders (Fin m) (Fin N) → ℤ) × (ℤ → TrialOrders (Fin m) (Fin N) → ℤ)
    let valid := fun x (w : W x) =>
      (∀ z ∈ Icc a b, TrialReads A₁ B₁ true l h (s x z) (t x z) (f x) (w.1 z)) ∧
      (∀ z ∈ Icc a b, TrialReads A₂ B₂ false l h (s x z) (t x z) (g₀ x) (w.2 z))
    let mean := fun x (w : W x) =>
      let p (z : ℤ) (c : TrialOrders (Fin m) (Fin N)) :=
        let orders := trialOrdersAt (Fin m) (Fin N) (s x z) (t x z)
        let wt := fun o => d x z c o (w.1 z (c*o))
        ∑ o ∈ orders, if decide (z-w.1 z (c*o) ≤ w.2 z (c*o)) then trialMass orders wt o else 0
      base x +
        ∑ z ∈ Icc a b, 𝔼 c, p z c * (1-p z c)
    let E :=
      128*L₀*(C₂+64*C)*(S^2/K + ε*S^2/P + S^3/(K*P)) +
      (64*C*S^2/K + (C₀+C₁)*64^2*S^2/K +
        2*B*64*S^2/K + 2*B*64^2*S^3/(K*P) + E₀)
    0 ≤ J ∧ 0 ≤ H ∧ 0 ≤ C₂ ∧
    ∃ w : ∀ x, W x, (∀ x, valid x (w x)) ∧ ∃ p : Ω → AdjacentRankCap,
      (∑ x, mass x * mean x (w x)) - (1+cap)*E ≤
        ∑ x, mass x * nodeEval (O x) (R₀ u x) u.card (p x) (fun i => (i:ℝ)) ∧
      (∑ x, mass x * nodeEval (O x) (R₀ u x) u.card (p x) (fun i => |(i:ℝ)|^(3:ℝ))) ≤
        (1+cap)*(192*(4*L₀))*S^(3:ℝ) := by
  obtain ⟨J,H,C₂,comp⟩ := node_allowed_comparison Z D M decay hZ hD
  refine ⟨J,H,C₂,?_⟩
  intro Ω _ m N n r mass hmass hunit σ τ I R₀ u z₀ c k g L' M' q' J' h₀ δ ε' P D' hq'
    S W' W₀ H₀ hs hc hD' hi ho hz hss hu hpool hmom weight
  obtain ⟨hr,_,_,_,hm,hn,_⟩ := id hs
  obtain ⟨i,j,A₁,A₂,B₁,B₂,h₁,hj,hij,ha,hb,he,hf,hac,hbd,hqeq⟩ :=
    node_leaf_pair (k:=k) hpool hu (by nlinarith) (by nlinarith)
  refine ⟨i,j,A₁,A₂,B₁,B₂,h₁,hj,hij,ha,hb,he,hf,hac,hbd,?_⟩
  intro F G cap l h O f g₀ c₁ c₂ v L ε hwgt
  have hw (i) (hi : i ∈ u) (x : Ω) : ((R₀ {i} x).card:ℝ) ≤ W' := by
    rw [(hpool.1 i hi).2.2]; exact (hpool.1 i hi).2.1
  have hresult := comp univ mass (fun x _ => hmass x) hunit σ τ I F G
    (fun _ => A₁) (fun _ => A₂) (fun _ => B₁) (fun _ => B₂)
    c k g L' M' q' J' h₀ δ ε' P D' hq' S W' W₀ cap hs hc hD' hi ho hz hss
    (fun x _ => ⟨hw i h₁ x,hw j hj x⟩)
    (by
      intro x _
      obtain ⟨hs',hdis,hd',_,_,hsize⟩ := hpool.2.1 x
      rw [(hqeq x).1] at hdis hd' hsize
      rw [hu] at hsize
      refine ⟨hs',hdis,hd',(hqeq x).2,hac,hbd,ha,hb,?_,?_,hsize⟩
      · unfold F; rw [(hpool.1 i h₁).2.2]; exact he
      · unfold G; rw [(hpool.1 j hj).2.2]; exact hf) weight (fun x _ => hwgt x)
    (by
      simp only [mul_left_comm (mass _) ((2:ℝ)^16), ← mul_sum]
      simp only [mul_add, sum_add_distrib]
      rw [← mul_add]
      have hh := add_le_add (hmom i h₁ A₁ B₁ ha he) (hmom j hj A₂ B₂ hb hf)
      refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^16)).trans ?_
      unfold cap; exact le_of_eq (by ring))
  have heq : R₀ u = fun x => F x ∪ G x := funext fun x => (hqeq x).1
  rw [hu,heq]
  obtain ⟨hj',hh',hc',w,hw',hp⟩ := hresult
  exact ⟨hj',hh',hc',w,fun x => hw' x (mem_univ _),hp⟩

end Window.Pairs
