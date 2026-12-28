module

public import Joined.WindowMerge.ActualSlotBounds
public import Joined.WindowMerge.FixedBStartMean
public import Joined.WindowMerge.MixedKernelAverage
public import Joined.WindowMerge.StrictCutoffSurvival

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem strict_read_cutoff_iff {n : ℕ} (time : Fin n → ℝ) (P : ℝ → Prop)
    (a b s : ℝ) (hs : s ∈ Ioc a b) (hp : Antitone P)
    (he : ∀ u, (∀ i, time i < u ↔ time i < s) → (P u ↔ P s)) :
    s ≤ parentClipCutoff P a b ↔ P s := by
  constructor
  · intro h
    let S := insert a ((Finset.univ.image time).filter (fun x => x < s))
    have hn : S.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
    have hz : S.max' hn < s := by
      rcases Finset.mem_insert.mp (S.max'_mem hn) with hu|hu
      · exact hu.trans_lt hs.1
      · exact (Finset.mem_filter.mp hu).2
    obtain ⟨u,hu,hu'⟩ := exists_between hz
    have hau := (Finset.le_max' S a (Finset.mem_insert_self _ _)).trans hu.le
    obtain ⟨z,_,hz',hpz⟩ := (strict_clip_cutoff_pass P a b u ⟨hau,hu'.le.trans hs.2⟩).mp
      (hu'.trans_le h)
    exact (he u (fun i => ⟨fun hi => hi.trans hu',fun hi =>
      lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩))) hu⟩)).mp (hp hz'.le hpz)
  · intro h
    apply le_csSup _ (show s ∈ ({a} : Set ℝ) ∪ {z | z ∈ Icc a b ∧ P z} from
      Or.inr ⟨⟨hs.1.le,hs.2⟩,h⟩)
    exact ⟨b,fun z hz => hz.elim (fun e => (mem_singleton_iff.mp e).le.trans (hs.1.le.trans hs.2))
      (fun e => e.1.2)⟩

private theorem prob_test {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (P : Ω → Prop) [DecidablePred P] :
    (∫ x, if P x then (1:ℝ) else 0 ∂ν) ∈ Icc (0:ℝ) 1 := by
  by_cases h : Integrable (fun x => if P x then (1:ℝ) else 0) ν
  · refine ⟨integral_nonneg (fun x => by split <;> simp), ?_⟩
    simpa using integral_mono h (integrable_const (1:ℝ)) (fun x => by dsimp; split <;> simp)
  · simp [integral_undef h]

set_option maxHeartbeats 700000 in
open scoped Classical in
theorem shifted_mixture_kernel_bounds {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1) (hw₀ : ∀ r, 0 ≤ w r)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R τ a b s t : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop)
    (ha : L ≤ a) (hs : s ∈ Ioc a b) (hb : s ≤ R) (hc : L ≤ a+t) (hd : s+t ≤ R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ r i u, |v r i u| ≤ τ)
    (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
    (hA : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → A r x → A r y) :
    let Ω (r : I) := Fin (n r+1) → StartOneTriple
    let μ (r : I) (i : Fin (n r+1)) := startOneTripleMeasure (v r i) κ L R
    let ν (r : I) := Measure.pi (μ r)
    let νᵢ (r : I) (i : Fin (n r+1)) := Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))
    let X (r : I) (x : Ω r) := actualStartCutoff (A r) x a b
    let G (r : I) (y : Fin (n r+1) → Fin 3) : ℝ := if B r y then 1 else 0
    let p := ∑ r, w r*(∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r)
    let q := ∑ r, w r*(∫ x, G r (fun j => startOneTripleBStrict a (x j) t) ∂ν r)
    let K := ∑ r, w r*(∑ i, ∫ z, actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i)
    let u := p*(1-p)
    let z := q*(1-q)
    |K| ≤ 320*κ*τ*min (Real.sqrt (u*z)) (min (u^(9/17:ℝ)*z^(8/17:ℝ)) (u^(8/17:ℝ)*z^(9/17:ℝ))) := by
  intro Ω μ ν νᵢ X G p q K u z
  have hL := ha.trans hs.1.le
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (μ r i) :=
    start_one_triple_probability _ κ L R (hL.trans hb) hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ r)))
  let x (r : I) := ∫ y, if s ≤ X r y then (1:ℝ) else 0 ∂ν r
  let y (r : I) := ∫ y, G r (fun j => startOneTripleBStrict a (y j) t) ∂ν r
  let D (r : I) := ∑ i, ∫ z, actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i
  let C := 320*κ*τ
  have hC : 0 ≤ C := by unfold C; positivity
  have hx (r) : x r ∈ Icc (0:ℝ) 1 := prob_test (ν r) (fun y => s ≤ X r y)
  have hy (r) : y r ∈ Icc (0:ℝ) 1 := prob_test (ν r)
    (fun y => B r (fun j => startOneTripleBStrict a (y j) t))
  let m (u z : ℝ) := min (Real.sqrt (u*z)) (min (u^(9/17:ℝ)*z^(8/17:ℝ)) (u^(8/17:ℝ)*z^(9/17:ℝ)))
  have hD (r) : |D r| ≤ C*m (x r*(1-x r)) (y r*(1-y r)) := by
    have h₁ : x r = ∫ y, if A r (fun j => startOneTripleAStrict (y j) s) then (1:ℝ) else 0 ∂ν r := by
      have hg : ∀ᵐ y ∂ν r, ∀ i : Fin (n r+1),
          ((y i).2.1 = tripleSecond → v r i ((y i).1 1) < v r i ((y i).1 0)) := by
        rw [Filter.eventually_all]
        exact fun i => (measurePreserving_eval (μ r) i).quasiMeasurePreserving.ae
          ((start_strict_gap_ae (v r i) κ L R).mono fun _ h => h.1)
      apply integral_congr_ae
      filter_upwards [hg] with y hg
      have he : s ≤ X r y ↔ A r (fun j => startOneTripleAStrict (y j) s) :=
        strict_read_cutoff_iff (fun i => (y i).2.2)
          (fun u => A r (fun j => startOneTripleAStrict (y j) u)) a b s hs
          (fun _ _ h => hA r _ _ (fun i => strict_A_antitone _ _ (hg i) h))
          (fun _ hh => by simp only [startOneTripleAStrict,hh])
      simp only [he]
    have h₂ : y r = ∫ y, G r (fun j => startOneTripleBStrict s (y j) t) ∂ν r :=
      strict_B_relative_mean_eq _ (v r) (G r) κ L R a s t hκ (hu r) ha hs.1.le hb
        (by linarith) (by linarith)
    rw [h₁,h₂]
    exact actual_mixed_slot_bounds (v r) κ L R τ s t (A r) (B r) hL hb
      (hc.trans (add_le_add_left hs.1.le _)) hd hκ hτ (hv r) hclip (hu r)
  have hpow (i j : ℝ) (hi : 0 < i) (hj : 0 < j) (hij : i+j=1)
      (hm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → m a b ≤ a^i*b^j) : |K| ≤ C*(u^i*z^j) := by
    rw [← mul_assoc]
    apply mixed_jump_average w x y D hw₀ hw hx hy C i j hC hi hj hij
    intro r
    rw [mul_assoc]
    exact (hD r).trans (mul_le_mul_of_nonneg_left (hm _ _
      (mul_nonneg (hx r).1 (sub_nonneg.mpr (hx r).2))
      (mul_nonneg (hy r).1 (sub_nonneg.mpr (hy r).2))) hC)
  have hu₀ : 0 ≤ u := by
    have hp : p ≤ 1 := calc
      _ ≤ ∑ r, w r*1 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hx r).2 (hw₀ r)
      _ = 1 := by simpa using hw
    exact mul_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (hw₀ r) (hx r).1) (sub_nonneg.mpr hp)
  change |K| ≤ C*_
  rw [mul_min_of_nonneg _ _ hC,mul_min_of_nonneg _ _ hC,Real.sqrt_mul hu₀,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  refine le_min (hpow _ _ (by norm_num) (by norm_num) (by norm_num) ?_)
    (le_min (hpow _ _ (by norm_num) (by norm_num) (by norm_num) ?_)
      (hpow _ _ (by norm_num) (by norm_num) (by norm_num) ?_))
  · intro a b ha hb
    unfold m
    rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    exact min_le_left _ _
  · exact fun _ _ _ _ => (min_le_right _ _).trans (min_le_left _ _)
  · exact fun _ _ _ _ => (min_le_right _ _).trans (min_le_right _ _)
end
end WindowMerge
