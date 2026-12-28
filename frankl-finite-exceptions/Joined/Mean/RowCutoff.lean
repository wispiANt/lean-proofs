module

public import Joined.Mean.RowChain

@[expose] public section

/-! The cutoff of a row with prescribed repeats is `recoveryCutoff` of its chain, and the mean
of a one-row expression over a design is a weighted mean over chains. -/

open Finset Window WindowRanks WindowTree WindowShort Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

theorem recoveryCutoff_clipFree (q : PrecisionScore a.n) (B : Family a.n) (Q : ℕ) (δ : ℝ) :
    ClipFree (b := b) (clipM b Q) (clipL b) fun o => (recoveryCutoff b q B Q δ o : ℝ) := by
  classical
  intro o o' h
  dsimp only
  congr 1
  unfold recoveryCutoff modifiedCutoff clippedCutoff
  congr 2
  refine filter_congr fun i hi => ?_
  rw [h i (Ioc_subset_Icc_self hi)]

theorem centralScore_clipFree (q : PrecisionScore a.n) (M L : ℕ) :
    ClipFree (b := b) M L (centralScore q) := by
  intro o o' h
  unfold centralScore
  rw [h 0 (mem_Icc.mpr ⟨by omega,by omega⟩)]

theorem ClipFree.comp₂ {M L : ℕ} {F G : ChainOrders b → ℝ} (hF : ClipFree M L F)
    (hG : ClipFree M L G) (Φ : ℝ → ℝ → ℝ) : ClipFree M L fun o => Φ (F o) (G o) := fun o o' h => by
  dsimp only; rw [hF o o' h,hG o o' h]

/-- The test of a row with its repeats, as a function of the image of the free row. -/
noncomputable def rowTest (D : Design b) (X : Parts b) (Q : Row b.N) (hQ : Q ⊆ univ.map D.label)
    (M : ℕ) (R : Family a.n) (i : ℤ) (Y V : Row a.n) (k : D.Marks) : Bool :=
  @decide (i = -(M:ℤ) ∨ (Y ∪ V) ∪
    (univ.image fun x : ↥Q => X.ψ (k.2 ⟨x,hQ x.2⟩)) ∈ R) (Classical.propDecidable _)

theorem marks_image (D : Design b) (X : Parts b) {Q : Row b.N} (hQ : Q ⊆ univ.map D.label)
    (π ρ) : (univ.image fun x : ↥Q => X.ψ ((D.marks π ρ).2 ⟨x,hQ x.2⟩)) = (ρ • Q).map X.ψ := by
  ext y
  simp only [mem_image,mem_univ,true_and,mem_map,mem_smul_finset,Design.marks,Subtype.exists]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨ρ x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

theorem rowTest_eq (D : Design b) (X : Parts b) {Q : Row b.N} (hQ : Q ⊆ univ.map D.label) (M : ℕ)
    (R : Family a.n) {k k' : ℕ} (s : Fin k ↪ Fin a.n) (u : Fin k' ↪ Fin a.n) (π ρ) :
    (fun i (Y : Row k) (V : Row k') => rowTest D X Q hQ M R i (Y.map s) (V.map u) (D.marks π ρ)) =
      nodeTrial s u ((ρ • Q).map X.ψ) M R := by
  funext i Y V
  unfold rowTest nodeTrial
  rw [marks_image D X hQ π ρ]

namespace RowPlace

variable {D : Design b} {Q : Row b.N}

/-- The rows of the modified test. -/
noncomputable def testRows (b : Split a) (p : PrecisionScore a.n) (B : Family a.n) (N : ℕ)
    (δ : ℝ) : Family a.n :=
  modifiedRows (initialSegment a.n b.m) p.coeff b.K p.intercept δ (δ/(100*N)) b.P B

theorem cutoff {N : ℕ} (r : RowPlace D Q (clipM b N) (clipL b)) (X : Parts b) (hm : b.m ≤ a.n)
    (p : PrecisionScore a.n) (B : Family a.n) (δ : ℝ) (π ρ) :
    (lastPass (-(clipM b N:ℤ)) (clipL b) fun i =>
      rowTest D X Q r.slots (clipM b N) (testRows b p B N δ) i ((π • (signedBlock r.A i).map r.e₁).map X.φ)
        ((ρ • (signedBlock r.B (-i)).map r.e₂).map X.ψ) (D.marks π ρ)) =
      recoveryCutoff b p B N δ (r.chain π ρ) := by
  classical
  unfold recoveryCutoff modifiedCutoff clippedCutoff lastPass
  congr 1
  ext i
  simp only [mem_insert,mem_filter]
  refine or_congr_right' fun hi => ?_
  have hI : i ∈ Icc (-(clipM b N:ℤ)) (clipL b) ↔ i ∈ Ioc (-(clipM b N:ℤ)) (clipL b) := by
    simp only [mem_Icc,mem_Ioc]; omega
  rw [hI]
  refine and_congr_right fun hi' => ?_
  rw [r.row X hm π ρ (Ioc_subset_Icc_self hi')]
  obtain ⟨hil,hih⟩ := mem_Ioc.mp hi'
  unfold rowTest testRows modifiedPass
  rw [marks_image D X r.slots π ρ]
  simp only [decide_eq_true_eq,smul_finset_union,map_union,union_assoc,hi,false_or,modifiedRows,
    mem_filter,mem_univ,true_and,short_residual]
  simp [not_le.mpr hil,hih,neg_mul]

end RowPlace

end WindowMean
