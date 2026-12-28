module

public import Joined.TrialPrivateRate
public import Joined.TripleFourier

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_order_step (v₁ v₂ : ℝ≥0) (M : ℝ) (hM : 0 ≤ M)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β)
    (_h : Disjoint A C) (p : α) (_hp : p ∈ A)
    (_h' : Disjoint B D) (q : α) (_hq : q ∉ A ∪ C)
    (_hs : (A.card : ℝ) + ↑(C.card+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab : (A.card : ℝ) ≤ 6 * ↑(C.card+1 : ℕ)) (_hba : (↑(C.card+1 : ℕ) : ℝ) ≤ 6 * A.card)
    (_hb : 0 < B.card) (_hd : 0 < D.card)
    (_hroom : A.card - 1 + 2 * (C.card + 1) ≤ Fintype.card α)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (_hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hbound : ∀ x, |c x| ≤ L)
    (_hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (_hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (_hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (_hg4 : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4)
    (r : β) (_hr : r ∉ B ∪ D) (d : β → ℝ) (_hd0 : ∑ x : β, d x = 0)
    (_hdL : ∀ x, |d x| ≤ L) (s : ℝ) (_hs1 : 1 ≤ s)
    (η : ℝ) (_hη : 0 < η)
    (_hA : (η*s)^2 ≤ A.card) (_hC : (η*s)^2 ≤ ↑(C.card+1 : ℕ))
    (_hD : (η*s)^2 ≤ (Fintype.card β : ℝ) - (B ∪ D).card)
    (a b : Finset α × Finset β → ℝ × ℝ) (u : ℝ × ℝ) :
    let W (w : ℝ × ℝ) := M * Real.exp (-((v₁ : ℝ)*w.1^2 + (v₂ : ℝ)*w.2^2)/2)
    let F (x y : Finset α × Finset β) (t : ℝ) := W (a x + b y + t • u)
    let Z := 2 * (u.1^2 * (v₁ : ℝ) + u.2^2 * (v₂ : ℝ))
    let H := M*(1+Z)
    let cost := (8*L*H/η + 4*(M*Z)*L^2 + 800*M/η^2) / s^2 * (R*T) +
      (10*L*H/η) / s^2 * (U*V)
    let X (π : Equiv.Perm α) (τ : Equiv.Perm β) := (A.map π.toEmbedding, B.map τ.toEmbedding)
    let Y (t : α) (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      ((insert t C).map π.toEmbedding, D.map τ.toEmbedding)
    let E (t : α) (δ : Equiv.Perm α → Equiv.Perm β → ℝ) :=
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        f (X π τ).1 (X π τ).2 * g (Y t π τ).1 (Y t π τ).2 * F (X π τ) (Y t π τ) (δ π τ)
    let old := A.erase p
    let prior := insert r B
    |E p (fun π τ => (d (τ r) - c (π p)) / s) - E q (fun _ _ => 0)| ≤ cost ∧
    |(𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      𝔼 x ∈ univ \ old.map π.toEmbedding, 𝔼 y ∈ prior.map τ.toEmbedding,
        f (insert x (old.map π.toEmbedding)) ((prior.map τ.toEmbedding).erase y) *
          g ((insert q C).map π.toEmbedding) (D.map τ.toEmbedding) *
          F (insert x (old.map π.toEmbedding), (prior.map τ.toEmbedding).erase y)
            (Y q π τ) ((d y - c x) / s)) - E q (fun _ _ => 0)| ≤
      cost := by
  intro W F Z H cost X Y E old prior
  have hs0 : 0 < s := by linarith
  let μ := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
  let σ (_ : ℝ × ℝ) := (M : ℂ)
  let ρ (w : ℝ × ℝ) := (M : ℂ) * (↑(u.1*w.1+u.2*w.2) * Complex.I)
  let K := (M*Z).toNNReal
  let phase (x : ℝ × ℝ) (w : ℝ × ℝ) := Complex.exp (↑(x.1*w.1+x.2*w.2) * Complex.I)
  let P (x : Finset α × Finset β) := phase (a x)
  let Q (y : Finset α × Finset β) := phase (b y)
  let F' (x y : Finset α × Finset β) := deriv (F x y)
  obtain ⟨hρ,hW,hm,h⟩ := triple_fourier_inputs v₁ v₂ u.1 u.2 M hM
  have hσ : Integrable σ μ := integrable_const _
  have hder' (x y) (t) : HasDerivAt (F x y) (F' x y t) t :=
    ((h (a x).1 (a x).2 (b y).1 (b y).2).2.2.1 t).hasDerivAt
  have hval' (x y) : F x y 0 = (∫ ξ, σ ξ * (P x ξ * Q y ξ) ∂μ).re :=
    (h (a x).1 (a x).2 (b y).1 (b y).2).1
  have hgrad (x y) : F' x y 0 = (∫ ξ, ρ ξ * (P x ξ * Q y ξ) ∂μ).re :=
    (h (a x).1 (a x).2 (b y).1 (b y).2).2.1
  have hlip (x y) : LipschitzWith K (F' x y) :=
    (h (a x).1 (a x).2 (b y).1 (b y).2).2.2.2
  have hN : (∫ ξ, ‖σ ξ‖ ∂μ) = M := by simp [σ, abs_of_nonneg hM]
  change (∫ ξ, ‖ρ ξ‖ ∂μ) ≤ H at hW
  have hK : (K : ℝ) = M*Z := Real.coe_toNNReal _ (by unfold Z; positivity)
  have hbase := trial_shifted_order_rate A C B D _h p _hp _h' q _hq _hs _hab _hba _hb _hd
    _hroom f g c _hc L R T U V _hL _hR _hT _hU _hV _hbound _hf _hg _hf4 _hg4 r _hr d _hd0 _hdL s hs0
    η _hη _hA _hC _hD μ σ hσ ρ hρ P Q (fun x => (hm (a x).1 (a x).2).1)
    (fun y => (hm (b y).1 (b y).2).1) (fun x ξ => ((hm (a x).1 (a x).2).2 ξ).le)
    (fun y ξ => ((hm (b y).1 (b y).2).2 ξ).le)
    F F' K hder' hlip hval' hgrad
  have hpriv := trial_private_fourier_rate A C B D _h p _hp _h' q _hq _hs _hab _hba _hb _hd
    _hroom f g c _hc L R T U V _hL _hR _hT _hU _hV _hbound _hf _hg _hf4 _hg4 r _hr d _hd0 _hdL s hs0
    η _hη _hA _hC _hD μ σ hσ ρ hρ P Q (fun x => (hm (a x).1 (a x).2).1)
    (fun y => (hm (b y).1 (b y).2).1) (fun x ξ => ((hm (a x).1 (a x).2).2 ξ).le)
    (fun y ξ => ((hm (b y).1 (b y).2).2 ξ).le)
    F F' K hder' hlip hval' hgrad
  have hcost :
      (8*L*(∫ ξ, ‖ρ ξ‖ ∂μ)/η + 4*(K : ℝ)*L^2 + 800*(∫ ξ, ‖σ ξ‖ ∂μ)/η^2) / s^2 * (R*T) +
        (10*L*(∫ ξ, ‖ρ ξ‖ ∂μ)/η)/s^2*(U*V) ≤ cost := by
    rw [hK,hN]
    unfold cost
    gcongr
  exact ⟨hbase.trans hcost, hpriv.trans hcost⟩

end Window.Pairs
