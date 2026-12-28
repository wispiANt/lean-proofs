module

public import Joined.Recover.BoundedWidthAtoms
public import Joined.Recover.BoundedWidthRates
public import Joined.Recover.EndPoissonAtoms
public import Joined.Recover.SectionMeasurable

@[expose] public section

open Finset Filter MeasureTheory
open scoped Topology

namespace Window.Recover

private theorem tendsto_population_partition (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) {B : ℕ} (hB : 0 < B) (k : ℕ) :
    Tendsto (fun i => let a := s.params i
      ((a.n-2*(B*a.r)).choose (a.d-k) : ℝ)*(a.r : ℝ)^k/(a.n.choose a.d))
      atTop (𝓝 (Real.exp (-(2*(B : ℝ))))) := by
  let n (i : ℕ) := (s.params i).n
  let d (i : ℕ) := (s.params i).d
  let r (i : ℕ) := (s.params i).r
  let m (i : ℕ) := 2*(B*r i)
  let c : ℝ := 2*(B : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨hN,hD,_,hDρ,_,_⟩ := bounded_width_rates s hs hCase 0
  have hG := bounded_width_rate_geometry s hs
  have hRρ : Tendsto (fun i => (r i : ℝ)/n i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hG i).2.1) (fun i => (hG i).2.2.1)
      (by simpa using hs.2.2.const_mul (100 : ℝ))
  have hRp : Tendsto (fun i => (r i : ℝ)*((d i : ℝ)/n i)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs.2.2)
      (fun i => (hG i).2.2.2.2.2.1) (fun i => (hG i).2.2.2.2.2.2)
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono (g := m) _ hs.2.1
    intro i
    have : r i ≤ B*r i := Nat.le_mul_of_pos_left _ hB
    exact this.trans (by dsimp [m]; omega)
  have hm' : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hMρ : Tendsto (fun i => (m i : ℝ)/n i) atTop (𝓝 0) := by
    refine (show Tendsto (fun i => c*((r i : ℝ)/n i)) atTop (𝓝 0) by simpa using hRρ.const_mul c).congr ?_
    intro i
    unfold m c
    push_cast
    ring
  have hMP : Tendsto (fun i => (m i : ℝ)*d i/n i) atTop (𝓝 c) := by
    refine (show Tendsto (fun i => c*((r i : ℝ)*((d i : ℝ)/n i))) atTop (𝓝 c) by
      simpa using hRp.const_mul c).congr ?_
    intro i
    unfold m c
    push_cast
    ring
  have hFit : ∀ᶠ i in atTop, 0<n i ∧ 4*d i ≤ n i ∧ 4*m i ≤ n i := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1),hDρ.eventually_lt_const (by norm_num : (0 : ℝ)<1/4),
      hMρ.eventually_lt_const (by norm_num : (0 : ℝ)<1/4)] with i hn hd hm
    have hn' : (0 : ℝ) < n i := zero_lt_one.trans_le hn
    have hd' := (div_lt_iff₀ hn').mp hd
    have hm' := (div_lt_iff₀ hn').mp hm
    exact ⟨by exact_mod_cast hn',by exact_mod_cast (show (4 : ℝ)*d i ≤ n i by linarith only [hd']),
      by exact_mod_cast (show (4 : ℝ)*m i ≤ n i by linarith only [hm'])⟩
  have hCount : ∀ᶠ i in atTop, d i+m i ≤ n i :=
    hFit.mono fun i ⟨_,hd,hm⟩ => by omega
  have hZero := avoidance_probability_limit n d m hFit hDρ hMρ hMP
  have hRatio := bounded_rank_poisson_factor n d m k hN hD hm' hCount hDρ hMρ hMP
  have hMrate : Tendsto (fun i => (m i : ℝ)/r i) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.2.1.eventually (eventually_ge_atTop 1)] with i hi
    have hr : (r i : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hi).ne'
    unfold m c
    push_cast
    field_simp [hr] <;> ring
  have hChoose := choose_div_pow_limit m r hm hMrate k
  have hPos : 0 < c^k/(k.factorial : ℝ) := by positivity
  have hQuot := hRatio.div hChoose hPos.ne'
  rw [div_self hPos.ne'] at hQuot
  have h := hQuot.mul hZero
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hCount,hm.eventually (eventually_ge_atTop k),hs.2.1.eventually (eventually_ge_atTop 1)]
    with i hfit hmk hr
  have hmC : ((m i).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  have hdC : ((n i-m i).choose (d i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show d i ≤ n i-m i by omega)).ne'
  have hrC : (r i : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hr).ne'
  change ((m i).choose k*((n i-m i).choose (d i-k) : ℝ)/((n i-m i).choose (d i) : ℝ)) /
    (((m i).choose k : ℝ)/(r i : ℝ)^k) *
    (((n i-m i).choose (d i) : ℝ)/(n i).choose (d i)) =
      ((n i-m i).choose (d i-k) : ℝ)*(r i : ℝ)^k/(n i).choose (d i)
  have hnC : ((n i).choose (d i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show d i ≤ n i by omega)).ne'
  field_simp [hmC,hdC,hrC,hnC] <;> ring

private theorem endTypeLaw_atom_limit (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) {B : ℕ} (hB : 0 < B)
    (q : EndCell B → Fin (4*B+1)) (hq : (∑ c, (q c).val) ≤ 4*B) :
    Tendsto (fun i => (endTypeLaw (s.params i) B).real {some q}) atTop
      (𝓝 (∏ c : EndCell B, Real.exp (-(1/(B : ℝ)))*(1/(B : ℝ))^(q c).val/(q c).val.factorial)) := by
  let a := s.params
  let r (i : ℕ) := (a i).r
  let k := ∑ c, (q c).val
  let l (i : ℕ) (c : EndCell B) := endCut (r i) B (c.2.val+1)-endCut (r i) B c.2.val
  have hr : Tendsto r atTop atTop := hs.2.1
  have hR : Tendsto (fun i => (r i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hl (c : EndCell B) : Tendsto (fun i => (l i c : ℝ)/(r i : ℝ)) atTop (𝓝 (1/(B : ℝ))) :=
    endCell_rate_limit r hr hB c.2.val
  have hL (c : EndCell B) : Tendsto (fun i => l i c) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply tendsto_atTop_mono' atTop _ (hR.const_mul_atTop (show 0 < (1/(B : ℝ))/2 by positivity))
    filter_upwards [hr.eventually (eventually_ge_atTop 1), (hl c).eventually_const_lt
      (show (1/(B : ℝ))/2 < 1/(B : ℝ) by linarith only [show 0 < (1 : ℝ)/B by positivity])] with i hi hRate
    have hr' : (0 : ℝ) < r i := by exact_mod_cast (zero_lt_one.trans_le hi)
    exact ((lt_div_iff₀ hr').mp hRate).le
  have hChoose (c : EndCell B) := choose_div_pow_limit (fun i => l i c) r (hL c) (hl c) (q c).val
  have hP := tendsto_finsetProd (univ : Finset (EndCell B)) (fun c _ => hChoose c)
  have hPart := tendsto_population_partition s hs hCase hB k
  have h := hPart.mul hP
  have he : (∏ c : EndCell B, Real.exp (-(1/(B : ℝ)))*(1/(B : ℝ))^(q c).val/(q c).val.factorial) =
      Real.exp (-(2*(B : ℝ)))*∏ c : EndCell B, (1/(B : ℝ))^(q c).val/(q c).val.factorial := by
    have hf (c : EndCell B) : Real.exp (-(1/(B : ℝ)))*(1/(B : ℝ))^(q c).val/(q c).val.factorial =
        Real.exp (-(1/(B : ℝ)))*((1/(B : ℝ))^(q c).val/(q c).val.factorial) := by ring
    simp_rw [hf]
    rw [prod_mul_distrib,← Real.exp_sum,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    congr 2
    field_simp [hB'.ne'] <;> ring
  rw [he]
  have hG := bounded_width_rate_geometry s hs
  obtain ⟨_,hD,_,_,_,_⟩ := bounded_width_rates s hs hCase 0
  have hFit : ∀ᶠ i in atTop, 2*(B*r i) ≤ (a i).n := by
    filter_upwards [hs.2.2.eventually_lt_const
      (show 0 < 1/(200*(B : ℝ)) by positivity)] with i hi
    have hn := (hG i).1
    have h := (div_le_iff₀ hn).mp (hG i).2.2.1
    have hv : (200*(B : ℝ))*(a i).θ < 1 := by
      linarith only [(lt_div_iff₀ (show 0 < 200*(B : ℝ) by positivity)).mp hi]
    have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(B : ℝ) by positivity)
    have hh := mul_le_mul_of_nonneg_right hv.le hn.le
    exact_mod_cast (show 2*((B : ℝ)*r i) ≤ (a i).n by nlinarith only [he,hh])
  refine h.congr' ?_
  filter_upwards [hFit,hD.eventually (eventually_ge_atTop (k : ℝ)),
    hr.eventually (eventually_ge_atTop 1)] with i hfit hd hri
  have hd' : k ≤ (a i).d := by exact_mod_cast hd
  have hri' : (r i : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hri).ne'
  rw [endTypeLaw_atom (a i) hB hfit q hq hd']
  change (((a i).n-2*(B*r i)).choose ((a i).d-k) : ℝ)*(r i : ℝ)^k/((a i).n.choose (a i).d) *
      (∏ c : EndCell B, ((l i c).choose (q c).val : ℝ)/(r i : ℝ)^(q c).val) =
      (((a i).n-2*(B*r i)).choose ((a i).d-k) : ℝ)*(∏ c : EndCell B, ((l i c).choose (q c).val : ℝ)) /
        ((a i).n.choose (a i).d)
  rw [prod_div_distrib,prod_pow_eq_pow_sum]
  have hChoose : (((a i).n.choose (a i).d : ℕ) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2)).ne'
  change _ / _ * (_/(r i : ℝ)^k) = _
  field_simp [hri',hChoose]

theorem fixed_endType_poisson_close (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) {B : ℕ} (hB : 0 < B) :
    Tendsto (fun i => ∑ τ, |(endTypeLaw (s.params i) B).real {τ}-
      (endPoissonLaw (s.params i).r B).real {τ}|) atTop (𝓝 0) := by
  have hSome (q : EndCell B → Fin (4*B+1)) :
      Tendsto (fun i => (endTypeLaw (s.params i) B).real {some q}-
        (endPoissonLaw (s.params i).r B).real {some q}) atTop (𝓝 0) := by
    by_cases hq : (∑ c, (q c).val) ≤ 4*B
    · simpa only [sub_self] using (endTypeLaw_atom_limit s hs hCase hB q hq).sub
        (endPoissonLaw_atom_limit (fun i => (s.params i).r) hs.2.1 hB q hq)
    · simp only [endTypeLaw_impossible _ _ _ hq,endPoissonLaw_atom,if_neg hq,sub_self,tendsto_const_nhds]
  have hTot (i : ℕ) : (∑ τ, ((endTypeLaw (s.params i) B).real {τ}-
        (endPoissonLaw (s.params i).r B).real {τ})) = 0 := by
    letI := isProbabilityMeasure_endTypeLaw (s.params i) (hs.1 i).1 B
    haveI : IsProbabilityMeasure (endPoissonLaw (s.params i).r B) := isProbabilityMeasure_endPoissonLaw _ _
    rw [sum_sub_distrib,MeasureTheory.sum_measureReal_singleton,MeasureTheory.sum_measureReal_singleton]
    simp
  have hNone : Tendsto (fun i => (endTypeLaw (s.params i) B).real {none}-
      (endPoissonLaw (s.params i).r B).real {none}) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum univ (fun q _ => hSome q)).neg
    simp only [sum_const_zero,neg_zero] at h
    refine h.congr ?_
    intro i
    have h' := hTot i
    rw [Fintype.sum_option] at h'
    linarith only [h']
  have hAll (τ : EndType B) : Tendsto (fun i => |(endTypeLaw (s.params i) B).real {τ}-
        (endPoissonLaw (s.params i).r B).real {τ}|) atTop (𝓝 0) := by
    cases τ with
    | none => simpa using hNone.abs
    | some q => simpa using (hSome q).abs
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun τ _ => hAll τ)

end Window.Recover
