module

public import Joined.NodeLeafSizes
public import Joined.NodePairLaw
public import Joined.NodeVariance
public import Joined.PairAllowedFinite

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

theorem node_allowed_comparison (Z D M decay : ℝ) (hZ : 0 ≤ Z) (hD : 1 ≤ D) :
    ∃ J H C₂ : ℝ,
    ∀ {Ω : Type*} {m N n r : ℕ}
    (s₀ : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ s₀, 0 ≤ mass x) (hunit : ∑ x ∈ s₀, mass x = 1)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F G : Ω → Row n)
    (A₁ A₂ : Ω → Row m) (B₁ B₂ : Ω → Row N)
    (c : Fin n → ℝ) (k g L' M' q' J' : ℕ) (h₀ δ ε' P : ℝ) (D' : Family n)
    (hq' : 2 < q') (S W' W₀ cap : ℝ)
    (hs : NodeLeafScales m N r k g L' M' P S W' W₀ D 0)
    (hc : NodeScore I c) (hD' : Shifted D') (hi : ∑ i ∈ I, c i = 0) (ho : ∑ i ∈ Iᶜ, c i = 0)
    (hz : ∀ i, |c i| ≤ Z) (hss : (∑ i, c i^2) ≤ r*S^2)
    (hw : ∀ x ∈ s₀, ((F x).card:ℝ) ≤ W' ∧ ((G x).card:ℝ) ≤ W')
    (hvalid : ∀ x ∈ s₀, univ.map (σ x) ⊆ I ∧ Disjoint (univ.map (τ x) ∪ (F x ∪ G x)) I ∧
      Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F x ∪ G x) ∧ Disjoint (F x) (G x) ∧
      Disjoint (A₁ x) (A₂ x) ∧ Disjoint (B₁ x) (B₂ x) ∧
      (A₁ x).card = k ∧ (A₂ x).card = k ∧ (B₁ x).card+(F x).card = g ∧
      (B₂ x).card+(G x).card = g ∧ 4*(F x ∪ G x).card ≤ 2*g) (weight : Ω → ℝ → ℝ → ℝ),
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
    (∀ x ∈ s₀, AllowedWeight (weight x) ((contrastVariance (1/((r:ℝ)-1)) (v x)).toNNReal) M decay) →
    let η := 1/(2*D)
    let K := P^2
    let C₀ := 8*L*J/η + 4*M*L^2 + 800*J/η^2
    let C₁ := 10*L*J/η
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
    let a := l+l
    let b := h+h
    let s (x : Ω) (z : ℤ) := ((A₁ x).card : ℤ)+(A₂ x).card+z
    let t (x : Ω) (z : ℤ) := ((B₁ x).card : ℤ)+(B₂ x).card-z
    let d (x : Ω) := trialSplitWeight (A₁ x) (A₂ x) (B₁ x) (B₂ x) (c₁ x) (c₂ x) P (weight x)
    let L₀ := max 1 M
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    let C := 1 + R
    let E₀ := 4*C₂*(S/K+(ε+1/K)*S/P)*S
    let ρ (z : ℤ) := D*(ε+(1+z.natAbs)/K)
    let moment (x : Ω) := 2^16 *
      (trialCutoffAverage (A₁ x) (B₁ x) l h (f x) (fun i => (i.natAbs : ℝ)^16) +
       trialCutoffAverage (A₂ x) (B₂ x) l h (g₀ x) (fun i => (i.natAbs : ℝ)^16))
    (∑ x ∈ s₀, mass x * moment x) ≤ cap*S^16 →
    let base (x : Ω) := trialCentralPrimitive (A₁ x) (A₂ x) (B₁ x) (B₂ x) l h
      (f x) (g₀ x) (c₁ x) (c₂ x) P (weight x)
    let W := fun x => (ℤ → TrialOrders (Fin m) (Fin N) → ℤ) × (ℤ → TrialOrders (Fin m) (Fin N) → ℤ)
    let valid := fun x (w : W x) =>
      (∀ z ∈ Icc a b, TrialReads (A₁ x) (B₁ x) true l h (s x z) (t x z) (f x) (w.1 z)) ∧
      (∀ z ∈ Icc a b, TrialReads (A₂ x) (B₂ x) false l h (s x z) (t x z) (g₀ x) (w.2 z))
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
    ∃ w : ∀ x, W x, (∀ x ∈ s₀, valid x (w x)) ∧ ∃ p : Ω → AdjacentRankCap,
      (∑ x ∈ s₀, mass x * mean x (w x)) - (1+cap)*E ≤
        ∑ x ∈ s₀, mass x * nodeEval (O x) (F x ∪ G x) 2 (p x) (fun i => (i:ℝ)) ∧
      (∑ x ∈ s₀, mass x * nodeEval (O x) (F x ∪ G x) 2 (p x) (fun i => |(i:ℝ)|^(3:ℝ))) ≤
        (1+cap)*(192*(4*L₀))*S^(3:ℝ) := by
  obtain ⟨J,H,C₂,cmp⟩ := pair_allowed_finite M decay (2*Z) D (by positivity) hD
  refine ⟨J,H,C₂,?_⟩
  intro Ω m N n r s₀ mass hmass hunit σ τ I F G A₁ A₂ B₁ B₂ c k g L' M' q' J' h₀ δ ε' P D'
    hq' S W' W₀ cap hs hc hD' hi ho hz hss hw hvalid weight l h O f g₀ c₁ c₂ v L ε hw' η
    K C₀ C₁ B a b s t d L₀ Q R C E₀ ρ moment hm base W valid mean E
  have hs' := hs
  simp only [NodeLeafScales,Nat.cast_ofNat] at hs'
  obtain ⟨hr,hl,hk,hg,hI,hO,_,_,hW,_,_,_,_,_,_,hS,hSP,hsmall,hw₀,_⟩ := hs'
  have hp : 0 < P := by linarith
  specialize cmp s₀ mass hmass hunit (fun _ => Fin m) (fun _ => Fin N) A₁ A₂ B₁ B₂
    l h (by unfold l; omega) (by unfold h; omega) f g₀ c₁ c₂ (fun _ => (m:ℝ)/r)
    (fun _ => (N:ℝ)/r) P S r ε cap (by linarith) hS (by exact_mod_cast (show 3 ≤ r by omega))
    (by unfold ε; positivity) hSP v weight
  obtain ⟨hJ,hH,h₂',w,hval,μ,_,_,hcond,_,hpow,hmean⟩ := cmp (by
    intro x hx
    obtain ⟨hin,hout,hfree,_,hac,hbe,ha,hc',hb,he,_⟩ := hvalid x hx
    obtain ⟨hf,hg'⟩ := hw x hx
    simp only [disjoint_union_left] at hout
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp (disjoint_union_left.mp hfree).2
    have of' := disjoint_union_left.mpr ⟨hout.1,hout.2.1⟩
    have og := disjoint_union_left.mpr ⟨hout.1,hout.2.2⟩
    have hτ : univ.map (τ x) ⊆ Iᶜ := fun _ hy => mem_compl.mpr (disjoint_left.mp hout.1 hy)
    obtain ⟨hca,hcb,hba,hbb,hsq,hv,hv'⟩ := node_variance _ _ _ hin hτ c hi ho r P S Z 0
      (by exact_mod_cast (show 1 ≤ r by omega)) hp hZ le_rfl hz hss hsmall
    obtain ⟨him,hom,_,_⟩ := node_leaf_sizes hs (B₁ x).card (B₂ x).card g
      ⟨by omega,by rw [show g-(B₁ x).card = (F x).card by omega];exact hf⟩
      ⟨by omega,by rw [show g-(B₂ x).card = (G x).card by omega];exact hg'⟩
      ⟨le_rfl,by simpa using hW⟩
    refine ⟨hac,hbe,
      node_trial_test _ _ _ _ hin of' h₁ c k L' M' h₀ δ ε' P D' hc hD' _ _,
      node_trial_test _ _ _ _ hin og h₂ c k L' M' h₀ δ ε' P D' hc hD' _ _,
      hca,hcb,hw' x hx,hba,hbb,?_,?_,hsq,hv⟩
    · rw [Fintype.card_fin,ha,hc']; exact him
    · rw [Fintype.card_fin]; exact hom) hm
  obtain ⟨p,hp₁,hp₂⟩ := node_pair_law s₀ mass hmass σ τ I F G A₁ A₂ B₁ B₂ c k g L' M' q' J'
    h₀ δ ε' P D' hq' (by omega) (by omega) hk hg hI hO hvalid μ hcond
  exact ⟨hJ,hH,h₂',w,hval,p,hmean.trans_eq hp₁.symm,(hp₂ 3 (by norm_num)).trans (hpow 3 (by norm_num) le_rfl)⟩

end Window.Pairs
