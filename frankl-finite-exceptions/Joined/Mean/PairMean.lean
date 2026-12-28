module

public import Joined.Mean.RowOrder
public import Joined.TrialCentralPrimitive
public import Joined.TrialDisjointProduct

@[expose] public section

/-! The mean over two disjoint central rows with their cutoffs, as a monotone linear functional
of the two cutoffs and the two scores. The primitive of a trial is such a mean, and a function
of one cutoff only depends on the other row through its score. -/

open Finset Window Window.Pairs
open scoped BigOperators

namespace WindowMean

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem exists_perm_map {A X : Finset α} (h : X.card = A.card) :
    ∃ π : Equiv.Perm α, A.map π.toEmbedding = X := by
  let e : {x // x ∈ A} ≃ {x // x ∈ X} := Finset.equivOfCardEq h.symm
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map,h])⟩
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

section Cutoff
variable (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (X : Finset α) (U : Finset β)

theorem cutoff_add (ψ χ : ℤ → ℝ) : trialConditionalCutoff l h f (fun i => ψ i+χ i) X U =
    trialConditionalCutoff l h f ψ X U+trialConditionalCutoff l h f χ X U := by
  have : ∑ i ∈ Ioc l h, trialPrior f i X U*(ψ i+χ i-(ψ (i-1)+χ (i-1))) =
      (∑ i ∈ Ioc l h, trialPrior f i X U*(ψ i-ψ (i-1)))+
        ∑ i ∈ Ioc l h, trialPrior f i X U*(χ i-χ (i-1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  unfold trialConditionalCutoff
  rw [this]; ring

theorem cutoff_const_mul (k : ℝ) (ψ : ℤ → ℝ) : trialConditionalCutoff l h f (fun i => k*ψ i) X U =
    k*trialConditionalCutoff l h f ψ X U := by
  unfold trialConditionalCutoff
  rw [mul_add,mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem cutoff_one (k : ℝ) : trialConditionalCutoff l h f (fun _ => k) X U = k := by
  simp [trialConditionalCutoff]

theorem cutoff_expect {ι : Type*} (s : Finset ι) (ψ : ι → ℤ → ℝ) :
    trialConditionalCutoff l h f (fun i => 𝔼 y ∈ s, ψ y i) X U =
      𝔼 y ∈ s, trialConditionalCutoff l h f (ψ y) X U := by
  unfold trialConditionalCutoff
  rw [expect_add_distrib,expect_sum_comm]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [← expect_sub_distrib,mul_expect]

variable {l h f X U}

theorem cutoff_mono (hl : l ≤ 0) (hh : 0 ≤ h) {A : Finset α} {B : Finset β}
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hf : TrialRankTest l h A B f) {ψ χ : ℤ → ℝ}
    (hle : ∀ i ∈ Icc l h, ψ i ≤ χ i) (hX : X.card = A.card) (hU : U.card = B.card) :
    trialConditionalCutoff l h f ψ X U ≤ trialConditionalCutoff l h f χ X U := by
  obtain ⟨π,rfl⟩ := exists_perm_map hX
  obtain ⟨τ,rfl⟩ := exists_perm_map hU
  rw [conditional_cutoff_at l h hl hh A B f hfit hf,conditional_cutoff_at l h hl hh A B f hfit hf]
  refine expect_le_expect fun o _ => hle _ ?_
  obtain ⟨T,hT,hp⟩ := trial_private_cutoff l h (hl.trans hh) A B f hfit hf π τ o
  rw [lastPass_eq hT hp]; exact hT

end Cutoff

/-- The mean of `Φ i j x y` over disjoint central rows: `x`, `y` are their scores, `i`, `j` their
cutoffs. -/
noncomputable def pairMean (A C : Finset α) (B D : Finset β) (l h : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P : ℝ)
    (Φ : ℤ → ℤ → ℝ → ℝ → ℝ) : ℝ :=
  𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 Y ∈ powersetCard C.card (univ \ X),
    𝔼 U ∈ powersetCard B.card (univ : Finset β), 𝔼 V ∈ powersetCard D.card (univ \ U),
      trialConditionalCutoff l h f (fun i => trialConditionalCutoff l h g (fun j =>
        Φ i j (trialPartScore c d P X U) (trialPartScore c d P Y V)) Y V) X U

/-- The mean over one central row, with its score and its cutoff. -/
noncomputable def rowMean (A : Finset α) (B : Finset β) (l h : ℤ)
    (f : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P : ℝ)
    (Ψ : ℤ → ℝ → ℝ) : ℝ :=
  𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
    trialConditionalCutoff l h f (fun i => Ψ i (trialPartScore c d P X U)) X U

/-- The mean over the partner of a given row. -/
noncomputable def partnerAverage (k n : ℕ) (c : α → ℝ) (d : β → ℝ) (P : ℝ) (X : Finset α)
    (U : Finset β) (φ : ℝ → ℝ) : ℝ :=
  𝔼 Y ∈ (univ \ X).powersetCard k, 𝔼 V ∈ (univ \ U).powersetCard n, φ (trialPartScore c d P Y V)

section Pair
variable {A C : Finset α} {B D : Finset β} {l h : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
  {c : α → ℝ} {d : β → ℝ} {P : ℝ}

theorem pair_add (Φ Ψ : ℤ → ℤ → ℝ → ℝ → ℝ) :
    pairMean A C B D l h f g c d P (fun i j x y => Φ i j x y+Ψ i j x y) =
      pairMean A C B D l h f g c d P Φ+pairMean A C B D l h f g c d P Ψ := by
  unfold pairMean
  simp only [cutoff_add,expect_add_distrib]

theorem pair_mono (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : ∀ i ∈ Icc l h, TrialFits A B i)
    (hf : TrialRankTest l h A B f) (hfit' : ∀ i ∈ Icc l h, TrialFits C D i)
    (hg : TrialRankTest l h C D g) {Φ Ψ : ℤ → ℤ → ℝ → ℝ → ℝ}
    (hle : ∀ i j x y, Φ i j x y ≤ Ψ i j x y) :
    pairMean A C B D l h f g c d P Φ ≤ pairMean A C B D l h f g c d P Ψ := by
  refine expect_le_expect fun X hX => expect_le_expect fun Y hY => expect_le_expect fun U hU =>
    expect_le_expect fun V hV => ?_
  exact cutoff_mono hl hh hfit hf (fun i _ => cutoff_mono hl hh hfit' hg (fun j _ => hle _ _ _ _)
    (mem_powersetCard.mp hY).2 (mem_powersetCard.mp hV).2) (mem_powersetCard.mp hX).2
      (mem_powersetCard.mp hU).2

/-- A function of the first cutoff only. -/
theorem pair_first (Ψ : ℤ → ℝ → ℝ → ℝ) :
    pairMean A C B D l h f g c d P (fun i _ x y => Ψ i x y) =
      𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        trialConditionalCutoff l h f (fun i => partnerAverage C.card D.card c d P X U
          (Ψ i (trialPartScore c d P X U))) X U := by
  unfold pairMean partnerAverage
  simp only [cutoff_one,cutoff_expect]
  exact expect_congr rfl fun X _ => expect_comm _ _ _

/-- A function of the second cutoff only. -/
theorem pair_second (hac : Disjoint A C) (hbd : Disjoint B D) (Ψ : ℤ → ℝ → ℝ → ℝ) :
    pairMean A C B D l h f g c d P (fun _ j x y => Ψ j y x) =
      𝔼 X ∈ (univ : Finset α).powersetCard C.card, 𝔼 U ∈ (univ : Finset β).powersetCard D.card,
        trialConditionalCutoff l h g (fun j => partnerAverage A.card B.card c d P X U
          (Ψ j (trialPartScore c d P X U))) X U := by
  rw [← pair_first (A := C) (C := A) (B := D) (D := B) (f := g) (g := f)]
  unfold pairMean
  simp only [cutoff_one]
  rw [← trial_disjoint_product_order A C B D hac hbd fun X Y U V => trialConditionalCutoff l h g
      (fun j => Ψ j (trialPartScore c d P Y V) (trialPartScore c d P X U)) Y V,
    ← trial_disjoint_product_order C A D B hac.symm hbd.symm fun X Y U V =>
      trialConditionalCutoff l h g
      (fun j => Ψ j (trialPartScore c d P X U) (trialPartScore c d P Y V)) X U]

/-- The primitive of a trial is the mean of the potential at the sum of the cutoffs. -/
theorem pair_base (F : ℝ → ℝ → ℝ) :
    trialCentralPrimitive A C B D l h f g c d P F =
      pairMean A C B D l h f g c d P (fun i j x y => P*F (x-y) (((i+j:ℤ):ℝ)/P-x-y)) := by
  unfold trialCentralPrimitive trialCentral pairMean LastTools.smean
  simp only [← expect_add_distrib,← expect_sum_comm]
  refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => expect_congr rfl fun U _ =>
    expect_congr rfl fun V _ => ?_
  have e (z : ℤ) : P*F (trialPartScore c d P X U-trialPartScore c d P Y V)
      ((z:ℝ)/P-trialPartScore c d P X U-trialPartScore c d P Y V) =
      trialPotential c d P F z X Y U V := rfl
  simp only [e,trialConditionalCutoff,← trial_rank_difference]
  simp only [one_mul,mul_one,zero_add,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mul_sum,
    show ∀ i : ℤ, i-1+0 = i-1 from fun i => add_zero _,add_zero]
  have h₁ (i j : ℤ) : i-1+j = i+j-1 := by ring
  have h₃ (i j : ℤ) : i+(j-1) = i+j-1 := by ring
  simp only [h₁,h₃,mul_assoc]
  ring

end Pair

section Row
variable {A : Finset α} {B : Finset β} {l h : ℤ} {f : ℤ → Finset α → Finset β → Bool}
  {c : α → ℝ} {d : β → ℝ} {P : ℝ}

theorem row_add (Φ Ψ : ℤ → ℝ → ℝ) : rowMean A B l h f c d P (fun i x => Φ i x+Ψ i x) =
    rowMean A B l h f c d P Φ+rowMean A B l h f c d P Ψ := by
  unfold rowMean; simp only [cutoff_add,expect_add_distrib]

theorem row_mul (k : ℝ) (Φ : ℤ → ℝ → ℝ) : rowMean A B l h f c d P (fun i x => k*Φ i x) =
    k*rowMean A B l h f c d P Φ := by
  unfold rowMean; simp only [cutoff_const_mul,mul_expect]

theorem row_score (φ : ℝ → ℝ) : rowMean A B l h f c d P (fun _ x => φ x) =
    𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
      φ (trialPartScore c d P X U) := by
  unfold rowMean; simp only [cutoff_one]

/-- Comparison of a function of the cutoff and the row with a row mean. -/
theorem row_compare (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : ∀ i ∈ Icc l h, TrialFits A B i)
    (hf : TrialRankTest l h A B f) {Φ : ℤ → ℝ → ℝ} {Ψ : ℤ → Finset α → Finset β → ℝ}
    {E : Finset α → Finset β → ℝ}
    (hle : ∀ i X U, X.card = A.card → U.card = B.card →
      Φ i (trialPartScore c d P X U)-E X U ≤ Ψ i X U) :
    rowMean A B l h f c d P Φ-(𝔼 X ∈ (univ : Finset α).powersetCard A.card,
        𝔼 U ∈ (univ : Finset β).powersetCard B.card, E X U) ≤
      𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        trialConditionalCutoff l h f (fun i => Ψ i X U) X U := by
  unfold rowMean
  rw [← expect_sub_distrib]
  refine expect_le_expect fun X hX => ?_
  rw [← expect_sub_distrib]
  refine expect_le_expect fun U hU => ?_
  rw [sub_eq_add_neg,← cutoff_one l h f X U (-E X U),← cutoff_add]
  exact cutoff_mono hl hh hfit hf (fun i _ => by
    have := hle i X U (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hU).2; linarith)
    (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hU).2

theorem row_mono (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : ∀ i ∈ Icc l h, TrialFits A B i)
    (hf : TrialRankTest l h A B f) {Φ Ψ : ℤ → ℝ → ℝ} (hle : ∀ i x, Φ i x ≤ Ψ i x) :
    rowMean A B l h f c d P Φ ≤ rowMean A B l h f c d P Ψ := by
  have := row_compare (c := c) (d := d) (P := P) hl hh hfit hf (Φ := Φ)
    (Ψ := fun i X U => Ψ i (trialPartScore c d P X U)) (E := fun _ _ => 0)
    fun i X U _ _ => by rw [sub_zero]; exact hle _ _
  simp only [expect_const_zero,sub_zero] at this
  exact this

end Row

end WindowMean
