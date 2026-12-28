module

public import Joined.Mean.RowCutoff
public import Joined.NodeCentered

@[expose] public section

/-! One-row averages on the free labels of a leaf, as weighted averages over chains. The free
score of the row and the central score of its chain differ by `rowDelta`, which depends only
on the prescribed labels (33.1). -/

open Finset Window WindowRanks WindowTree WindowShort Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

/-- `Δ`: the prescribed sum of the row less the sampling fractions times the removed sums. -/
noncomputable def rowDelta (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (Q : Row b.N)
    (hQ : Q ⊆ univ.map D.label) (k : D.Marks) : ℝ :=
  (∑ y : ↥Q, c (X.ψ (k.2 ⟨y,hQ y.2⟩))) -
    (b.K:ℝ)/(D.Aᶜ.card) * (∑ x, c (X.φ (k.1 x))) -
    ((b.g-Q.card:ℕ):ℝ)/((univ.map D.label)ᶜ.card) * ∑ y, c (X.ψ (k.2 y))

theorem sum_smul_image {n n' : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ↪ Fin n') (Y : Row n)
    (c : Fin n' → ℝ) : ∑ x ∈ (π • Y).map φ, c x = ∑ x : ↥Y, c (φ (π x)) := by
  rw [sum_map,sum_coe_sort Y fun x => c (φ (π x)),← image_smul]
  exact sum_image fun x _ y _ h => π.injective h

theorem sum_free {n n' : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ↪ Fin n') (Y : Row n)
    (c : Fin n' → ℝ) (h : ∑ x ∈ univ.map φ, c x = 0) :
    ∑ x ∈ (π • Yᶜ).map φ, c x = -∑ x : ↥Y, c (φ (π x)) := by
  rw [← sum_smul_image,sum_map,sum_map]
  rw [sum_map] at h
  have := sum_add_sum_compl (π • Y) fun x => c (φ x)
  rw [show (π • Y)ᶜ = π • Yᶜ by
    rw [compl_eq_univ_sdiff,compl_eq_univ_sdiff,smul_finset_sdiff,smul_finset_univ],h] at this
  linarith

/-- The centered score of a set of free labels. -/
theorem sum_centered {k n : ℕ} (s : Fin k ↪ Fin n) (c : Fin n → ℝ) (Y : Row k) :
    ∑ x ∈ Y, nodeCentered s c x =
      (∑ x ∈ Y.map s, c x) - (Y.card:ℝ)/k * ∑ x ∈ univ.map s, c x := by
  unfold nodeCentered labelAverage
  rw [sum_sub_distrib,sum_const,sum_map,sum_map,nsmul_eq_mul,card_univ,Fintype.card_fin]
  simp only [Function.comp]
  ring

variable {D : Design b} {Q : Row b.N}

theorem free_score {N : ℕ} (r : RowPlace D Q (clipM b N) (clipL b)) (X : Parts b)
    (hm : b.m ≤ a.n) (p : PrecisionScore a.n)
    (hin : ∑ i ∈ initialSegment a.n b.m, p.coeff i = 0)
    (hout : ∑ i ∈ (initialSegment a.n b.m)ᶜ, p.coeff i = 0) (π ρ) :
    centralScore p (r.chain π ρ) - rowDelta D X p.coeff Q r.slots (D.marks π ρ) =
      ((∑ x ∈ (π • r.A.map r.e₁).map X.φ, p.coeff x) -
        (r.A.card:ℝ)/(D.Aᶜ.card) * ∑ x ∈ (π • D.Aᶜ).map X.φ, p.coeff x) +
      ((∑ x ∈ (ρ • r.B.map r.e₂).map X.ψ, p.coeff x) -
        (r.B.card:ℝ)/((univ.map D.label)ᶜ.card) *
          ∑ x ∈ (ρ • (univ.map D.label)ᶜ).map X.ψ, p.coeff x) := by
  have h0 : (0:ℤ) ∈ Icc (-(clipM b N:ℤ)) (clipL b) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hs (n : ℕ) (Y : Row n) : signedBlock Y 0 = Y := by
    unfold signedBlock; simpa using blockSet_zero Y true
  have hr := r.row X hm π ρ h0
  rw [neg_zero,hs,hs,smul_finset_union,map_union] at hr
  have hQd : Disjoint (r.B.map r.e₂) Q := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h₁ := (map_subset_map.mpr (subset_univ _) : r.B.map r.e₂ ⊆ _) hx
    rw [r.map₂] at h₁
    exact mem_compl.mp h₁ (r.slots hy)
  have hd : Disjoint ((ρ • r.B.map r.e₂).map X.ψ) ((ρ • Q).map X.ψ) := by
    rw [disjoint_map,← image_smul,← image_smul]
    exact (disjoint_image ρ.injective).mpr hQd
  have hd' : Disjoint ((π • r.A.map r.e₁).map X.φ)
      ((ρ • r.B.map r.e₂).map X.ψ ∪ (ρ • Q).map X.ψ) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h₁ : x ∈ initialSegment a.n b.m :=
      X.map_φ ▸ (map_subset_map.mpr (subset_univ _)) hx
    have h₂ : x ∈ (initialSegment a.n b.m)ᶜ := by
      rw [← X.map_ψ]
      rcases mem_union.mp hy with h | h <;> exact map_subset_map.mpr (subset_univ _) h
    exact mem_compl.mp h₂ h₁
  have hB : (b.g-Q.card:ℕ) = r.B.card := by have := r.cardB; omega
  unfold centralScore score rowDelta
  rw [hr,sum_union hd',sum_union hd,sum_free π X.φ D.A p.coeff (X.map_φ ▸ hin),
    sum_free ρ X.ψ (univ.map D.label) p.coeff (X.map_ψ ▸ hout),sum_smul_image ρ X.ψ Q,
    r.cardA,hB]
  simp only [Design.marks]
  ring

/-- **One-row averages over the designs.** `Φ` is a function of the cutoff, of the free score
over `P` and of the prescribed labels. -/
theorem free_row {N : ℕ} (r : RowPlace D Q (clipM b N) (clipL b)) (X : Parts b)
    (hm : b.m ≤ a.n) (p : PrecisionScore a.n) (B : Family a.n) (δ : ℝ)
    (hin : ∑ i ∈ initialSegment a.n b.m, p.coeff i = 0)
    (hout : ∑ i ∈ (initialSegment a.n b.m)ᶜ, p.coeff i = 0)
    (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label)
    {σ : Equiv.Perm (Fin b.m) → Fin (D.Aᶜ.card) ↪ Fin a.n}
    {τ : Equiv.Perm (Fin b.N) → Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n}
    (hσ : ∀ π, univ.map (σ π) = (π • D.Aᶜ).map X.φ)
    (hτ : ∀ ρ, univ.map (τ ρ) = (ρ • (univ.map D.label)ᶜ).map X.ψ)
    (hrank : ∀ π ρ, TrialRankTest (-(clipM b N:ℤ)) (clipL b) r.A r.B
      (nodeTrial (σ π) (τ ρ) ((ρ • Q).map X.ψ) (clipM b N) (RowPlace.testRows b p B N δ)))
    (Φ : ℤ → ℝ → D.Marks → ℝ) :
    (∑ x : D.Outcome, D.mass x * 𝔼 Y ∈ (univ : Finset (Fin _)).powersetCard r.A.card,
      𝔼 V ∈ (univ : Finset (Fin _)).powersetCard r.B.card,
        trialConditionalCutoff (-(clipM b N:ℤ)) (clipL b)
          (nodeTrial (σ x.1) (τ x.2) ((x.2 • Q).map X.ψ) (clipM b N) (RowPlace.testRows b p B N δ))
          (fun i => Φ i (trialPartScore (nodeCentered (σ x.1) p.coeff)
            (nodeCentered (τ x.2) p.coeff) b.P Y V) (D.marks x.1 x.2)) Y V) =
    D.tilted fun π ρ => Φ (recoveryCutoff b p B N δ (r.chain π ρ))
      ((centralScore p (r.chain π ρ) - rowDelta D X p.coeff Q r.slots (D.marks π ρ))/b.P)
      (D.marks π ρ) := by
  let free₁ (k : D.Marks) : ℝ := -∑ x, p.coeff (X.φ (k.1 x))
  let free₂ (k : D.Marks) : ℝ := -∑ y, p.coeff (X.ψ (k.2 y))
  have hf₁ (π ρ) : ∑ x ∈ (π • D.Aᶜ).map X.φ, p.coeff x = free₁ (D.marks π ρ) :=
    sum_free π X.φ D.A p.coeff (X.map_φ ▸ hin)
  have hf₂ (π ρ) : ∑ x ∈ (ρ • (univ.map D.label)ᶜ).map X.ψ, p.coeff x = free₂ (D.marks π ρ) :=
    sum_free ρ X.ψ (univ.map D.label) p.coeff (X.map_ψ ▸ hout)
  let Ψ (i : ℤ) (Y V : Row a.n) (k : D.Marks) : ℝ :=
    Φ i ((((∑ x ∈ Y, p.coeff x) - (r.A.card:ℝ)/(D.Aᶜ.card) * free₁ k) +
      ((∑ x ∈ V, p.coeff x) - (r.B.card:ℝ)/((univ.map D.label)ᶜ.card) * free₂ k))/b.P) k
  have h := design_row D X hw hv hM hT hσ hτ r.e₁ r.e₂ r.map₁ r.map₂ r.A r.B _ _ (by omega)
    (by omega) r.fits (rowTest D X Q r.slots (clipM b N) (RowPlace.testRows b p B N δ))
    (fun π ρ => by rw [rowTest_eq]; exact hrank π ρ) Ψ
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun x _ => congrArg _ ?_
    refine expect_congr rfl fun Y hY => expect_congr rfl fun V hV => ?_
    rw [rowTest_eq]
    congr 1
    funext i
    simp only [Ψ,trialPartScore,sum_centered,(mem_powersetCard.mp hY).2,(mem_powersetCard.mp hV).2]
    rw [hσ,hτ,hf₁ x.1 x.2,hf₂ x.1 x.2]
  · unfold Design.tilted
    congr 1
    refine expect_congr rfl fun π _ => expect_congr rfl fun ρ _ => congrArg _ ?_
    simp only [Ψ]
    rw [r.cutoff X hm p B δ π ρ,free_score r X hm p hin hout π ρ,hf₁ π ρ,hf₂ π ρ]

end WindowMean
