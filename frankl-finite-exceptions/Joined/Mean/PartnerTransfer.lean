module

public import Joined.Mean.PairMean
public import Joined.Mean.PartnerTests
public import Joined.Mean.RowOdd
public import Joined.TrialPartnerGaussian

@[expose] public section

/-! The score of the partner of a given row may be replaced by a Gaussian score, for all smooth
functions with a common bound. -/

open Finset Window Window.Pairs
open scoped NNReal BigOperators

namespace WindowMean

/-- What is used about the free labels: `k`, `m` are the numbers of inner and outer labels of a
row, `l`, `n` those of its partner. -/
structure PairSample {α β : Type} [Fintype α] [Fintype β] (c : α → ℝ) (d : β → ℝ) (k l m n : ℕ)
    (r ε P S L B : ℝ) (v : ℝ≥0) : Prop where
  centered : ∑ x, c x = 0
  centered' : ∑ y, d y = 0
  rows : 13 ≤ r
  err : 0 ≤ ε ∧ ε ≤ 1/2
  sizes : 1 ≤ P ∧ 1 ≤ S ∧ S ≤ P
  inner : TrialSampling c k l r ε P L S B
  outer : TrialSampling d m n r ε P L S B
  room : 4*k ≤ Fintype.card α ∧ 4*l ≤ Fintype.card α ∧ 4*m ≤ Fintype.card β ∧ 4*n ≤ Fintype.card β
  variance : (v:ℝ) = (1-1/r)*((∑ x, c x^2)+(∑ y, d y^2))/(r*P^2)

/-- The scale of the error. -/
noncomputable def sampleError (ε P S : ℝ) : ℝ := S/P^2+ε*S/P

theorem PairSample.swap {α β : Type} [Fintype α] [Fintype β] {c : α → ℝ} {d : β → ℝ} {k l m n : ℕ}
    {r ε P S L B : ℝ} {v : ℝ≥0} (h : PairSample c d k l m n r ε P S L B v) :
    PairSample c d l k n m r ε P S L B v := by
  have sw {γ : Type} [Fintype γ] {u : γ → ℝ} {k l : ℕ} (h : TrialSampling u k l r ε P L S B) :
      TrialSampling u l k r ε P L S B := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
    rw [add_comm] at h₁ h₂ h₇ h₈
    exact ⟨h₁,h₂,h₃,h₅,h₄,h₆,h₇,h₈⟩
  exact ⟨h.centered,h.centered',h.rows,h.err,h.sizes,sw h.inner,sw h.outer,
    ⟨h.room.2.1,h.room.1,h.room.2.2.2,h.room.2.2.1⟩,h.variance⟩

theorem mean_le_of_sq {γ δ : Type*} (s : Finset γ) (t : Finset δ) (u : γ → δ → ℝ) {E : ℝ}
    (hE : 0 < E) (h : (𝔼 x ∈ s, 𝔼 y ∈ t, (u x y)^2) ≤ E^2) (hs : s.Nonempty) (ht : t.Nonempty) :
    (𝔼 x ∈ s, 𝔼 y ∈ t, |u x y|) ≤ E := by
  have h₁ : (𝔼 x ∈ s, 𝔼 y ∈ t, |u x y|) ≤ 𝔼 x ∈ s, 𝔼 y ∈ t, (1/(2*E)*(u x y)^2+E/2) := by
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    rw [← sq_abs (u x y),div_mul_eq_mul_div,one_mul,← sub_nonneg,
      show |u x y|^2/(2*E)+E/2-|u x y| = (|u x y|-E)^2/(2*E) by field_simp; ring]
    positivity
  refine h₁.trans ?_
  simp only [expect_add_distrib,← mul_expect,expect_const hs,expect_const ht]
  have h₂ : 1/(2*E)*(𝔼 x ∈ s, 𝔼 y ∈ t, (u x y)^2) ≤ 1/(2*E)*E^2 := by gcongr
  have h₃ : 1/(2*E)*E^2 = E/2 := by field_simp
  linarith

/-- **Replacement of the partner score**, in square mean, for functions with a common bound. -/
theorem partner_transfer (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {c : α → ℝ} {d : β → ℝ} {k l m n : ℕ} {r ε P S : ℝ} {v : ℝ≥0},
    PairSample c d k l m n r ε P S L B v → ∀ (M : ℝ), 0 < M → ∀ φ : ℝ → ℝ → ℝ,
    (∀ x, Jet M (fun _ => 1) (φ x)) →
    let E X U := partnerAverage l n c d P X U (φ (trialPartScore c d P X U)) -
      partnerMean (partnerScale (1/(r-1)) v) (1/(r-1)) (trialPartScore c d P X U)
        (φ (trialPartScore c d P X U))
    (𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
      (E X U)^2) ≤ (M*C*sampleError ε P S)^2 ∧
    (𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
      |E X U|) ≤ M*C*sampleError ε P S := by
  obtain ⟨C,hC,hT⟩ := trial_partner_gaussian L B hL hB
  refine ⟨C,hC,?_⟩
  intro α β _ _ _ _ c d k l m n r ε P S v h M hM φ hφ E
  obtain ⟨hP,hS,hSP⟩ := h.sizes
  have hr := h.rows
  have he : 0 < sampleError ε P S := by
    have := h.err.1
    unfold sampleError; positivity
  have ht (X : Finset α) (U : Finset β) := (hφ (trialPartScore c d P X U)).test hM fun _ => by rw [mul_one]
  have ha : (0:ℝ) ≤ 1/(r-1) ∧ 1/(r-1) ≤ 1/12 := by
    refine ⟨by have : 0 < r-1 := by linarith
               positivity,?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  obtain ⟨-,hσ,-⟩ := partnerScale_sq ha.1 ha.2 v
  have h₁ := hT c d h.centered h.centered' k l m n r ε P S (by linarith) h.err.1 h.err.2 hP hS hSP
    h.inner h.outer h.room.1 h.room.2.1 h.room.2.2.1 h.room.2.2.2
    (fun X U y => φ (trialPartScore c d P X U) y/M) (fun X U => (ht X U).1) (fun X U => (ht X U).2)
    (partnerScale (1/(r-1)) v) (Real.sqrt_nonneg _) (by
      have h₂ : ((1-1/(r-1))/r)*(∑ x, c x^2)/P^2+((1-1/(r-1))/r)*(∑ y, d y^2)/P^2-
          partnerScale (1/(r-1)) v^2 = 0 := by
        rw [hσ,h.variance]
        have h₃ : r-1 ≠ 0 := by linarith
        have h₄ : r ≠ 0 := by linarith
        have h₅ : P ≠ 0 := by linarith
        field_simp; ring
      rw [h₂,abs_zero]; exact he.le)
  have e (X : Finset α) (U : Finset β) :
      ((𝔼 Y ∈ (univ \ X).powersetCard l, 𝔼 V ∈ (univ \ U).powersetCard n,
        φ (trialPartScore c d P X U) (trialPartScore c d P Y V)/M) -
      gaussianMean (partnerScale (1/(r-1)) v) (fun t => φ (trialPartScore c d P X U)
        (-(1/(r-1))*trialPartScore c d P X U+t)/M))^2 = 1/M^2*(E X U)^2 := by
    have h₂ : gaussianMean (partnerScale (1/(r-1)) v) (fun t => φ (trialPartScore c d P X U)
        (-(1/(r-1))*trialPartScore c d P X U+t)/M) =
        partnerMean (partnerScale (1/(r-1)) v) (1/(r-1)) (trialPartScore c d P X U)
          (φ (trialPartScore c d P X U))/M := by
      unfold partnerMean gaussianMean
      exact MeasureTheory.integral_div _ _
    rw [h₂]
    simp only [← expect_div]
    unfold E partnerAverage
    ring
  simp only [e,← mul_expect] at h₁
  have h₂ : (𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
      (E X U)^2) ≤ (M*C*sampleError ε P S)^2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at h₁
    refine h₁.trans (le_of_eq ?_)
    unfold sampleError; ring
  refine ⟨h₂,mean_le_of_sq _ _ E (by positivity) h₂ ?_ ?_⟩
  · refine powersetCard_nonempty.mpr ?_
    rw [card_univ]; have := h.room.1; omega
  · refine powersetCard_nonempty.mpr ?_
    rw [card_univ]; have := h.room.2.2.1; omega

end WindowMean
