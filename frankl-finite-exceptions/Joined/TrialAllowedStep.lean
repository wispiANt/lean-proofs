module

public import Joined.TrialAllowedShift
public import Joined.TrialPrivateRate

@[expose] public section

open Finset MeasureTheory
open scoped NNReal BigOperators

namespace Window.Pairs
set_option maxHeartbeats 3000000

/-- §32.6 one-step lemma and the move in a private continuation.
Take the two coordinate maps to be (x,z/P-x) and (-y,-y), with
direction (1,-1). The same bound works in the other orientation. -/
theorem trial_allowed_one_step (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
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
    (a b : Finset α × Finset β → ℝ × ℝ) (u : ℝ × ℝ) (_hu : ‖u‖ = 1) (mixed : Bool),
    let Δ (w : ℝ × ℝ) := s * (weight w.1 w.2 - weight w.1 (w.2-1/s))
    let W (w : ℝ × ℝ) := if mixed then Δ w - Δ (w-(0,1/s)) else Δ w
    let F (x y : Finset α × Finset β) (t : ℝ) := W (a x + b y + t • u)
    let δ : ℝ := if mixed then 1/s else 1
    let cost := δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
      (10*L*H/η) / s^2 * (U*V))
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
  obtain ⟨H,h₀⟩ := trial_allowed_shift_inputs M decay
  refine ⟨H, ?_⟩
  intro weight v hweight
  obtain ⟨μ, phase, hm, hn, hH, h⟩ := h₀ weight v hweight
  refine ⟨hH, ?_⟩
  intro α β _ _ _ _ A C B D hdj p hp hdj' q hq hs hab hba hb hd hroom f g c hc L R T U V hL hR hT
    hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs1 η hη hA hC hD a b u hu mixed
    Δ W F δ cost X Y E old prior
  have hs0 : 0 < s := by linarith
  obtain ⟨σ, ρ, G, K, hσ, hρ, hN, hW, hK, hder, hlip, hval, hgrad⟩ := h s hs1 u hu mixed
  let P (x : Finset α × Finset β) := phase (a x)
  let Q (y : Finset α × Finset β) := phase (b y)
  let F' (x y : Finset α × Finset β) := G (a x) (b y)
  have hEq (x y : Finset α × Finset β) (t : ℝ) : F x y t =
      ((if mixed then (fun p : ℝ × ℝ => (Δ p : ℂ) - (Δ (p-(0,1/s)) : ℂ))
        else (fun p => (Δ p : ℂ))) (a x + b y + t • u)).re := by
    cases mixed <;> simp [F, W]
  have hder' (x y) (t) : HasDerivAt (F x y) (F' x y t) t := by
    rw [funext (hEq x y)]
    exact hder _ _ _
  have hval' (x y) : F x y 0 = (∫ ξ, σ ξ * (P x ξ * Q y ξ) ∂μ).re :=
    (hEq _ _ _).trans (hval _ _)
  have hbase := trial_shifted_order_rate A C B D hdj p hp hdj' q hq hs hab hba hb hd
    hroom f g c hc L R T U V hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs0
    η hη hA hC hD μ σ hσ ρ hρ P Q (fun _ => (hm _).aestronglyMeasurable)
    (fun _ => (hm _).aestronglyMeasurable) (fun _ _ => (hn _ _).le) (fun _ _ => (hn _ _).le)
    F F' K hder' (fun _ _ => hlip _ _) hval' (fun _ _ => hgrad _ _)
  have hpriv := trial_private_fourier_rate A C B D hdj p hp hdj' q hq hs hab hba hb hd
    hroom f g c hc L R T U V hL hR hT hU hV hbound hf hg hf4 hg4 r hr d hd0 hdL s hs0
    η hη hA hC hD μ σ hσ ρ hρ P Q (fun _ => (hm _).aestronglyMeasurable)
    (fun _ => (hm _).aestronglyMeasurable) (fun _ _ => (hn _ _).le) (fun _ _ => (hn _ _).le)
    F F' K hder' (fun _ _ => hlip _ _) hval' (fun _ _ => hgrad _ _)
  have hcost :
      (8*L*(∫ ξ, ‖ρ ξ‖ ∂μ)/η + 4*(K : ℝ)*L^2 + 800*(∫ ξ, ‖σ ξ‖ ∂μ)/η^2) / s^2 * (R*T) +
        (10*L*(∫ ξ, ‖ρ ξ‖ ∂μ)/η)/s^2*(U*V) ≤ cost := by
    change (K : ℝ) = M*δ at hK
    rw [hK]
    calc
      _ ≤ (8*L*(H*δ)/η + 4*(M*δ)*L^2 + 800*(H*δ)/η^2) / s^2 * (R*T) +
          (10*L*(H*δ)/η)/s^2*(U*V) := by gcongr
      _ = cost := by unfold cost; ring
  exact ⟨hbase.trans hcost, hpriv.trans hcost⟩

end Window.Pairs
