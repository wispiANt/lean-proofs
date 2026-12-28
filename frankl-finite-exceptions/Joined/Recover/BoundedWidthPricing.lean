module

public import Joined.Recover.BoundedWidthDiffuse
public import Joined.Recover.SectionDiagonal

@[expose] public section

open Finset Filter MeasureTheory Diffuse
open scoped Topology

namespace Window.Recover

structure SectionPricing (s : Sequence) (σ : SectionSpec s) where
  pl : ∀ i, Fin ((σ.B i)^2+1) → ℝ
  pr : ∀ i, Fin ((σ.B i)^2+1) → ℝ
  v : ∀ i, Vec (σ.middle i)
  pl_nonneg : ∀ i j, 0 ≤ pl i j
  pr_nonneg : ∀ i j, 0 ≤ pr i j
  total : ∀ i, (∑ j, pl i j)+(∑ j, pr i j)=1

noncomputable def SectionPricing.marks {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) : EndCell (σ.B i) → ℝ :=
  sectionCellMarks (P.pl i) (P.pr i)

noncomputable def SectionPricing.scale {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) : ℝ :=
  Real.sqrt (σ.testVariance i (P.marks i) (P.v i))

noncomputable def SectionPricing.correction {s : Sequence} {σ : SectionSpec s}
    (_ : SectionPricing s σ) (i : ℕ) : ℝ :=
  (σ.H₀ i+1)*Real.sqrt (2/(σ.B i : ℝ))

noncomputable def SectionPricing.threshold {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) : ℝ :=
  -(s.params i).lam+4/(σ.B i : ℝ)+P.correction i*P.scale i

noncomputable def SectionPricing.score {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) (τ : EndType (σ.B i)) (g : Vec (σ.middle i)) : ℝ :=
  σ.endScore i (P.marks i) τ+inner ℝ (P.v i) g

theorem SectionPricing.marks_unit {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) (c : EndCell (σ.B i)) : |P.marks i c| ≤ 1 :=
  sectionCellMarks_unit (P.pl_nonneg i) (P.pr_nonneg i) (P.total i) c

/-- A finite price test extended to every row, with the bounds (7.1)
and the carrier and coupling conclusions needed in both branches. -/
theorem bounded_width_pricing (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) {C : ℝ} (hC : 0 < C) (hSection : SectionLemmaAt C) (hPrice : PriceTheorem) :
    ∃ (σ : SectionSpec s) (P : SectionPricing s σ),
      σ.C₀ = C ∧ σ.scale ∧ (∀ i, 2 ≤ σ.B i) ∧ Tendsto σ.B atTop atTop ∧ σ.poissonClose ∧
      Tendsto P.correction atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, 2*(σ.B i*(s.params i).r) < (s.params i).n) ∧
      (∀ᶠ i in atTop, σ.mass i (fun τ => σ.carrier i τ ∩
        {g | P.threshold i < P.score i τ g}) ≤ 1/(σ.B i : ℝ)) ∧
      Tendsto (fun i => ‖σ.translation i‖) atTop (𝓝 0) ∧
      (∃ ν : ∀ i, Measure (Row (s.params i).n × Vec (σ.middle i)),
        (∀ i, σ.coupled i (ν i)) ∧
        Tendsto (fun i => σ.couplingError i (ν i)) atTop (𝓝 0)) ∧
      ∃ e₁ e₂ : ℕ → ℝ, Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
        ∀ᶠ i in atTop,
          sliceFamilyMass (s.params i) (s.family i) ≤ σ.mass i (σ.carrier₀ i)+e₁ i ∧
          σ.mass i (σ.carrier₀ i) ≤ σ.mass i (σ.shiftedCarrier₀ i)+e₂ i ∧
          ∀ τ, σ.shiftedCarrier₀ i τ ⊆ σ.carrier i τ := by
  classical
  let A (B : ℕ) := 2+lam₀+4*(B : ℝ)^3+B+sectionH C B
  have hA (B : ℕ) : 1 ≤ A B := by
    have hLam := hCase.1
    have hH := sectionH_nonneg hC.le B
    dsimp [A]
    linarith only [hLam,hH,show 0 ≤ (B : ℝ) by positivity,show 0 ≤ 4*(B : ℝ)^3 by positivity]
  let R (B : ℕ) := if hB : 2 ≤ B then (section_price_tail hPrice hB (hA B)).choose else 0
  obtain ⟨σ,hσ,hB,hBT,hScale,hP,hH,hGeom⟩ :=
    bounded_section_diagonal s hs hCase hC R
  obtain ⟨_,hTrans,hCar,hCouple,_⟩ := hSection s hs σ hσ hScale
  obtain ⟨hν,hErr⟩ := hCouple (Or.inr hBT)
  let Good (i : ℕ) := R (σ.B i) ≤ (s.params i).r ∧
    (s.params i).r/(σ.B i : ℝ)+1 < (s.params i).r*(2/(σ.B i : ℝ)) ∧
    2*(σ.B i*(s.params i).r) < (s.params i).n ∧
    (s.params i).lam ≤ lam₀+1 ∧
    (∀ τ g, g ∈ σ.carrier i τ → ∃ X ∈ s.family i,
      rowEndType (s.params i).r (σ.B i) X = τ ∧
      ∀ j ≤ σ.middle i, σ.noiseScale i*inner ℝ (prefixVec (σ.middle i) j) g-σ.H₀ i ≤
        (σ.midCount i j X : ℝ)-σ.midRate i τ*j)
  have hGood : ∀ᶠ i in atTop, Good i := by
    filter_upwards [hGeom,hCase.2.eventually_lt_const (show lam₀ < lam₀+1 by linarith),hCar]
      with i h hl hc
    exact ⟨h.1,h.2.1,h.2.2,hl.le,hc⟩
  have hRow (i : ℕ) :
      ∃ (pl pr : Fin ((σ.B i)^2+1) → ℝ) (v : Vec (σ.middle i)),
        (∀ j, 0 ≤ pl j) ∧ (∀ j, 0 ≤ pr j) ∧ (∑ j, pl j)+(∑ j, pr j)=1 ∧
        (Good i → σ.mass i (fun τ => σ.carrier i τ ∩ {g |
          -(s.params i).lam+4/(σ.B i : ℝ)+(σ.H₀ i+1)*Real.sqrt (2/(σ.B i : ℝ))*
            Real.sqrt (σ.testVariance i (sectionCellMarks pl pr) v) <
              σ.endScore i (sectionCellMarks pl pr) τ+inner ℝ v g}) ≤ 1/(σ.B i : ℝ)) := by
    by_cases hi : Good i
    · have hH₀ : 0 ≤ σ.H₀ i+1 := (hH i).symm ▸ sectionH_nonneg hC.le _
      have hL₀ : 0 ≤ (s.params i).lam := by unfold Parameters.lam; positivity
      have hA' : |(s.params i).lam|+4*(σ.B i : ℝ)^3+σ.B i+|σ.H₀ i+1| ≤ A (σ.B i) := by
        rw [abs_of_nonneg hL₀,abs_of_nonneg hH₀,hH i]
        dsimp [A]
        linarith only [hi.2.2.2.1]
      have hR := (section_price_tail hPrice (hB i) (hA (σ.B i))).choose_spec
      have hRi : R (σ.B i) = (section_price_tail hPrice (hB i) (hA (σ.B i))).choose := dif_pos (hB i)
      have hr := hi.1
      rw [hRi] at hr
      obtain ⟨pl,pr,v,hpl,hpr,hP,hTail⟩ := hR s hs σ i rfl
        hr hi.2.1 hi.2.2.1 hH₀ hA' hi.2.2.2.2
      exact ⟨pl,pr,v,hpl,hpr,hP,fun _ => hTail⟩
    · let z : Fin ((σ.B i)^2+1) := 0
      refine ⟨fun j => if j = z then 1 else 0,fun _ => 0,0,
        fun j => by by_cases hj : j = z <;> simp [hj],fun j => by norm_num,?_,fun h => (hi h).elim⟩
      simp only [sum_ite_eq',mem_univ,ite_true,sum_const_zero,add_zero]
  choose pl pr v hpl hpr hTotal hRow using hRow
  let P : SectionPricing s σ := ⟨pl,pr,v,hpl,hpr,hTotal⟩
  refine ⟨σ,P,hσ,hScale,hB,hBT,hP,?_,hGeom.mono fun i hi => hi.2.2,?_,hTrans,hν,hErr⟩
  · exact ((sectionH_correction_limit hC.le).comp hBT).congr fun i => by
      change sectionH C (σ.B i)*Real.sqrt (2/(σ.B i : ℝ)) = _
      rw [← hH i]
      rfl
  · exact hGood.mono fun i hi => hRow i hi

end Window.Recover
