module

public import Joined.Mean.Absorb
public import Joined.Mean.RowPositions
public import Joined.Mean.Setting

@[expose] public section

/-! One row of a leaf under the design law. The average of its conditional cutoff over the
free central rows and over the designs is one weighted average over the pairs of orders, in
which the row has fixed positions. -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

/-- The labels which a design prescribes, as functions on the designated positions. -/
abbrev Design.Marks (D : Design b) :=
  (↥D.A → Fin b.m) × (↥(univ.map D.label) → Fin b.N)

def Design.marks (D : Design b) (π : Equiv.Perm (Fin b.m)) (ρ : Equiv.Perm (Fin b.N)) :
    D.Marks := (fun x => π x,fun y => ρ y)

noncomputable def Design.holeWeight (D : Design b) (π : Equiv.Perm (Fin b.m)) : ℝ :=
  ∏ x ∈ π • D.M, D.w x

noncomputable def Design.repeatWeight (D : Design b) (ρ : Equiv.Perm (Fin b.N)) : ℝ :=
  ∏ y ∈ ρ • D.T, D.v y

/-- The mean of a function of the two orders under the tilted law of the design. -/
noncomputable def Design.tilted (D : Design b)
    (f : Equiv.Perm (Fin b.m) → Equiv.Perm (Fin b.N) → ℝ) : ℝ :=
  (𝔼 π, 𝔼 ρ, D.holeWeight π * D.repeatWeight ρ * f π ρ) /
    ((𝔼 π, D.holeWeight π) * (𝔼 ρ, D.repeatWeight ρ))

theorem Design.sum_mass (D : Design b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (f : Equiv.Perm (Fin b.m) → Equiv.Perm (Fin b.N) → ℝ) :
    (∑ x : D.Outcome, D.mass x * f x.1 x.2) = D.tilted f :=
  (node_design_mass D.holeWeight D.repeatWeight (fun _ => prod_pos fun x _ => hw x)
    (fun _ => prod_pos fun y _ => hv y)).2.2 fun x => f x.1 x.2

private theorem swap_in {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
    (u : α → ℝ) (v : β → ℝ) (F : α → β → γ → κ → ℝ) :
    (𝔼 x, 𝔼 y, u x * v y * 𝔼 p, 𝔼 q, F x y p q) =
      𝔼 y, v y * 𝔼 q, 𝔼 x, u x * 𝔼 p, F x y p q := by
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm (s := (univ : Finset κ)),mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect,expect_comm]
  ring

private theorem swap_out {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → ℝ) (v : β → ℝ) (F : α → β → κ → ℝ) :
    (𝔼 y, v y * 𝔼 q, 𝔼 x, u x * F x y q) = 𝔼 x, u x * 𝔼 y, v y * 𝔼 q, F x y q := by
  have h₁ (y : β) : (v y * 𝔼 q, 𝔼 x, u x * F x y q) = 𝔼 x, u x * (v y * 𝔼 q, F x y q) := by
    rw [expect_comm,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [← mul_expect]; ring
  rw [expect_congr rfl fun y _ => h₁ y,expect_comm]
  exact expect_congr rfl fun x _ => (mul_expect _ _ _).symm

set_option maxHeartbeats 1000000 in
theorem design_row (D : Design b) (X : Parts b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label)
    {σ : Equiv.Perm (Fin b.m) → Fin (D.Aᶜ.card) ↪ Fin a.n}
    {τ : Equiv.Perm (Fin b.N) → Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n}
    (hσ : ∀ π, univ.map (σ π) = (π • D.Aᶜ).map X.φ)
    (hτ : ∀ ρ, univ.map (τ ρ) = (ρ • (univ.map D.label)ᶜ).map X.ψ)
    (e₁ : Fin (D.Aᶜ.card) ↪ Fin b.m) (e₂ : Fin ((univ.map D.label)ᶜ.card) ↪ Fin b.N)
    (he₁ : univ.map e₁ = D.Aᶜ) (he₂ : univ.map e₂ = (univ.map D.label)ᶜ)
    (A : Row (D.Aᶜ.card)) (B : Row ((univ.map D.label)ᶜ.card)) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (g : ℤ → Row a.n → Row a.n → D.Marks → Bool)
    (hrank : ∀ π ρ, TrialRankTest l h A B
      fun i Y V => g i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ))
    (Ψ : ℤ → Row a.n → Row a.n → D.Marks → ℝ) :
    (∑ x : D.Outcome, D.mass x * 𝔼 Y ∈ (univ : Finset (Fin _)).powersetCard A.card,
      𝔼 V ∈ (univ : Finset (Fin _)).powersetCard B.card,
        trialConditionalCutoff l h (fun i Y V => g i (Y.map (σ x.1)) (V.map (τ x.2)) (D.marks x.1 x.2))
          (fun i => Ψ i (Y.map (σ x.1)) (V.map (τ x.2)) (D.marks x.1 x.2)) Y V) =
    D.tilted fun π ρ => Ψ (lastPass l h fun i =>
        g i ((π • (signedBlock A i).map e₁).map X.φ) ((ρ • (signedBlock B (-i)).map e₂).map X.ψ)
          (D.marks π ρ))
      ((π • A.map e₁).map X.φ) ((ρ • B.map e₂).map X.ψ) (D.marks π ρ) := by
  rw [D.sum_mass hw hv fun π ρ => 𝔼 Y ∈ (univ : Finset (Fin _)).powersetCard A.card,
      𝔼 V ∈ (univ : Finset (Fin _)).powersetCard B.card,
        trialConditionalCutoff l h (fun i Y V => g i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ))
          (fun i => Ψ i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ)) Y V]
  unfold Design.tilted
  congr 1
  let G (s : Fin (D.Aᶜ.card) ↪ Fin a.n) (u : Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n)
      (k : D.Marks) : ℝ :=
    Ψ (lastPass l h fun i => g i ((signedBlock A i).map s) ((signedBlock B (-i)).map u) k)
      (A.map s) (B.map u) k
  have h₁ (π ρ) : (𝔼 Y ∈ (univ : Finset (Fin _)).powersetCard A.card,
      𝔼 V ∈ (univ : Finset (Fin _)).powersetCard B.card,
        trialConditionalCutoff l h (fun i Y V => g i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ))
          (fun i => Ψ i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ)) Y V) =
      𝔼 p : Equiv.Perm (Fin (D.Aᶜ.card)), 𝔼 q : Equiv.Perm (Fin ((univ.map D.label)ᶜ.card)),
        G (p.toEmbedding.trans (σ π)) (q.toEmbedding.trans (τ ρ)) (D.marks π ρ) := by
    rw [row_functional l h hl hh A B _ hfit (hrank π ρ)
      fun i Y V => Ψ i (Y.map (σ π)) (V.map (τ ρ)) (D.marks π ρ)]
    refine expect_congr rfl fun p _ => expect_congr rfl fun q _ => ?_
    simp only [G,rowSets_eq,map_map]
  have hs {k n : ℕ} (e : Fin k ↪ Fin n) {n' : ℕ} (φ : Fin n ↪ Fin n') (π : Equiv.Perm (Fin n))
      (Y : Row k) : Y.map (e.trans (π.toEmbedding.trans φ)) = (π • Y.map e).map φ := by
    rw [← map_map,← map_map]
    congr 1
    ext x
    simp only [mem_map,mem_smul_finset,Equiv.coe_toEmbedding]
    rfl
  simp_rw [h₁]
  calc
    _ = 𝔼 ρ, D.repeatWeight ρ * 𝔼 q : Equiv.Perm (Fin ((univ.map D.label)ᶜ.card)),
        𝔼 π, D.holeWeight π * 𝔼 p : Equiv.Perm (Fin (D.Aᶜ.card)),
          G (p.toEmbedding.trans (σ π)) (q.toEmbedding.trans (τ ρ)) (D.marks π ρ) := by
      exact swap_in _ _ _
    _ = 𝔼 ρ, D.repeatWeight ρ * 𝔼 q : Equiv.Perm (Fin ((univ.map D.label)ᶜ.card)),
        𝔼 π, D.holeWeight π * G (e₁.trans (π.toEmbedding.trans X.φ)) (q.toEmbedding.trans (τ ρ))
          (D.marks π ρ) := by
      refine expect_congr rfl fun ρ _ => congrArg _ (expect_congr rfl fun q _ => ?_)
      exact absorb_order X.φ D.A D.M hM D.w σ hσ e₁ he₁
        fun s k => G s (q.toEmbedding.trans (τ ρ)) (k,fun y => ρ y)
    _ = 𝔼 π, D.holeWeight π * 𝔼 ρ, D.repeatWeight ρ *
        𝔼 q : Equiv.Perm (Fin ((univ.map D.label)ᶜ.card)),
          G (e₁.trans (π.toEmbedding.trans X.φ)) (q.toEmbedding.trans (τ ρ)) (D.marks π ρ) := by
      exact swap_out _ _ _
    _ = 𝔼 π, D.holeWeight π * 𝔼 ρ, D.repeatWeight ρ *
          G (e₁.trans (π.toEmbedding.trans X.φ)) (e₂.trans (ρ.toEmbedding.trans X.ψ))
            (D.marks π ρ) := by
      refine expect_congr rfl fun π _ => congrArg _ ?_
      exact absorb_order X.ψ (univ.map D.label) D.T hT D.v τ hτ e₂ he₂
        fun u k => G (e₁.trans (π.toEmbedding.trans X.φ)) u (fun x => π x,k)
    _ = _ := by
      refine expect_congr rfl fun π _ => ?_
      rw [mul_expect]
      refine expect_congr rfl fun ρ _ => ?_
      simp only [G,hs]
      ring

end WindowMean
