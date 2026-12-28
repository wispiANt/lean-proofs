module

public import Chord.IndependentTwoPointForm
public import Chord.IndependentTwoTrialAlgebra
public import Chord.IndependentReduction

@[expose] public section

/-! The sharp star bound for two heterogeneous unit-interval laws. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

theorem twoPoint_product_cutoff (l u l' u' b : ℝ) (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) :
    ((twoPointLaw l u p).prod (twoPointLaw l' u' q)).real {y : ℝ × ℝ | y.1+y.2 ≤ b} =
      twoWeightTail (u-l) (u'-l') p q (b-l-l') := by
  let A := {y : ℝ × ℝ | y.1+y.2 ≤ b}
  have hA : MeasurableSet A := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hE (a a' : ℝ) : a+a' ≤ b ↔ (a-l)+(a'-l') ≤ b-l-l' := by constructor <;> intro h <;> linarith
  unfold twoPointLaw
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.dirac_prod_dirac]
  change (((1-q) • ((1-p) • Measure.dirac (l,l')+p • Measure.dirac (u,l'))) +
    q • ((1-p) • Measure.dirac (l,u')+p • Measure.dirac (u,u'))).real A = _
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
    measureReal_add_apply,measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply,Measure.dirac_real_apply,
    NNReal.coe_sub hp,NNReal.coe_sub hq,NNReal.coe_one,Set.indicator_apply,Pi.one_apply,A,mem_ofPred_eq]
  simp_rw [hE,sub_self,zero_add,add_zero]
  unfold twoWeightTail
  split_ifs <;> ring

theorem independentLowerTail_fin_two_product {m : Fin 2 → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) :
    independentLowerTail μ b =
      ((μ 0).measure.prod (μ 1).measure).real {y : ℝ × ℝ | y.1+y.2 ≤ b} := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  let A := {y : ℝ × ℝ | y.1+y.2 ≤ b}
  let P := Measure.pi (fun i => (μ i).measure)
  have hA : MeasurableSet A := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have he : MeasurePreserving e P ((μ 0).measure.prod (μ 1).measure) :=
    measurePreserving_piFinTwo _
  rw [← he.map_eq,map_measureReal_apply e.measurable hA]
  unfold independentLowerTail
  congr 1
  ext y
  change (∑ i, y i) ≤ b ↔ y 0+y 1 ≤ b
  rw [Fin.sum_univ_two]

theorem independent_two_trials_star {m : Fin 2 → ℝ} {b c x : ℝ}
    (hc : 1 ≤ c) (hx : x ∈ Ioo 0 2) (hx' : x ≤ (∑ i, m i)-c*b)
    (μ : ∀ i, UnitLaw (m i)) :
    independentLowerTail μ b ≤ (1-x/2)^2 ∧
      (independentLowerTail μ b = (1-x/2)^2 → ∀ i, (μ i).Bernoulli) := by
  apply independentLowerTail_of_twoPoint _ μ
  intro ν hν
  obtain ⟨l,u,p,hl,hu,hlu,hp,hν₀,hm₀⟩ := (ν 0).exists_twoPointForm (hν 0)
  obtain ⟨l',u',q,hl',hu',hlu',hq,hν₁,hm₁⟩ := (ν 1).exists_twoPointForm (hν 1)
  let z := b-l-l'
  let w := u-l
  let v := u'-l'
  have hw : w ∈ Icc 0 1 := ⟨sub_nonneg.mpr hlu, (sub_le_self u hl.1).trans hu.2⟩
  have hv : v ∈ Icc 0 1 := ⟨sub_nonneg.mpr hlu', (sub_le_self u' hl'.1).trans hu'.2⟩
  have hp' : (p : ℝ) ∈ Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  have hq' : (q : ℝ) ∈ Icc 0 1 := ⟨q.coe_nonneg,by exact_mod_cast hq⟩
  have ht : independentLowerTail ν b = twoWeightTail w v p q z := by
    rw [independentLowerTail_fin_two_product,hν₀,hν₁,twoPoint_product_cutoff _ _ _ _ _ _ _ hp hq]
  by_cases hz : 0 ≤ z
  · have hdef : x ≤ (p : ℝ)*w+(q : ℝ)*v-c*z := by
      rw [Fin.sum_univ_two,hm₀,hm₁] at hx'
      dsimp [w,v,z]
      nlinarith only [hx',mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hl.1 hl'.1)]
    rw [ht]
    obtain ⟨hh,hE⟩ := twoWeightTail_le_star hw hv hp' hq' hc hz hx.1 hdef
    refine ⟨hh,fun h => ?_⟩
    obtain ⟨_,_,hW,hV⟩ := hE h
    have hl₀ : l = 0 := by dsimp [w] at hW; linarith only [hW,hl.1,hu.2]
    have hlu₁ : u = 1 := by dsimp [w] at hW; linarith only [hW,hl₀]
    have hl₀' : l' = 0 := by dsimp [v] at hV; linarith only [hV,hl'.1,hu'.2]
    have hlu₁' : u' = 1 := by dsimp [v] at hV; linarith only [hV,hl₀']
    have hBern (t : ℝ≥0) : ∀ᵐ y ∂twoPointLaw 0 1 t, y ∈ ({0,1} : Set ℝ) :=
      ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,Measure.ae_smul_measure (by simp) _⟩
    intro i
    fin_cases i
    · change (ν 0).Bernoulli
      rw [UnitLaw.Bernoulli,hν₀,hl₀,hlu₁]
      exact hBern p
    · change (ν 1).Bernoulli
      rw [UnitLaw.Bernoulli,hν₁,hl₀',hlu₁']
      exact hBern q
  · have hW : ¬ w ≤ z := fun h => hz (hw.1.trans h)
    have hV : ¬ v ≤ z := fun h => hz (hv.1.trans h)
    have hWV : ¬ w+v ≤ z := fun h => hz ((add_nonneg hw.1 hv.1).trans h)
    have hpos : 0 < (1-x/2)^2 := sq_pos_of_pos (by linarith only [hx.2])
    rw [ht]
    simp only [twoWeightTail,ite_eq_right hz,ite_eq_right hW,ite_eq_right hV,ite_eq_right hWV,add_zero]
    exact ⟨hpos.le,fun h => (hpos.ne h).elim⟩

end Chord
