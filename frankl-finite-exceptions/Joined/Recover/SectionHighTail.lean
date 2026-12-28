module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Joined.PoissonComplexLimit
public import Joined.Recover.BoundedWidthModel
public import Joined.Recover.HighMarkPrefix

@[expose] public section

open Set Finset MeasureTheory ProbabilityTheory Filter Diffuse
open scoped Topology ENNReal NNReal

namespace Window.Recover

noncomputable def highTypeCount {B : ℕ} (b : EndCell B → ℝ) (τ : EndType B) : ℝ :=
  τ.elim 0 fun q => ∑ c, highMark b c*((q c).val : ℝ)

noncomputable def highCountCenter {B : ℕ} (r : ℕ) (b : EndCell B → ℝ) : ℝ :=
  ∑ c, (endCellRate r B c : ℝ)*highMark b c

noncomputable def highCountVariance {B n : ℕ} (r : ℕ) (b : EndCell B → ℝ) (v : Vec n) : ℝ :=
  ‖v‖^2+∑ c, (endCellRate r B c : ℝ)*(b c-highMark b c)^2

theorem highTypeCount_one {B : ℕ} (b : EndCell B → ℝ) (τ : EndType B) :
    0 < highTypeCount b τ → 1 ≤ highTypeCount b τ := by
  classical
  cases τ with
  | none => simp [highTypeCount]
  | some q =>
    have h : highTypeCount b (some q) =
        ((∑ c : EndCell B, if 1/2 ≤ b c then (q c).val else 0 : ℕ) : ℝ) := by
      simp only [highTypeCount,Option.elim_some,Nat.cast_sum,highMark]
      apply sum_congr rfl
      intro c _
      split <;> simp
    rw [h]
    intro hp
    have hp' : 0 < ∑ c : EndCell B, if 1/2 ≤ b c then (q c).val else 0 := by exact_mod_cast hp
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp'.ne')

theorem high_score_remainder {B : ℕ} (r : ℕ) (b : EndCell B → ℝ) (hb : ∀ c, |b c| ≤ 1)
    {n : ℕ} (v : Vec n) :
    let l (c : EndCell B) := b c-highMark b c
    ((poissonGaussianTest (endCellRate r B) l (gaussianScoreVariance v) : Measure ℝ).real
      {x | (1/4 : ℝ) < |x|}) ≤ 16*highCountVariance r b v := by
  dsimp only
  let l (c : EndCell B) := b c-highMark b c
  let κ := poissonGridMeasure (endCellRate r B) l (gaussianScoreVariance v)
  let μ : Measure ℝ := poissonGaussianTest (endCellRate r B) l (gaussianScoreVariance v)
  have hl (c : EndCell B) : |l c| ≤ 1 := by
    unfold l highMark
    split_ifs with hc
    · rw [abs_le]
      constructor <;> linarith only [hc,(abs_le.mp (hb c)).2]
    · simpa only [sub_zero] using hb c
  let W := highCountVariance r b v
  change μ.real {x | (1/4 : ℝ) < |x|} ≤ 16*W
  haveI : IsFiniteMeasure κ := poissonGrid_finite _ _ _
  have hS : κ (Icc (-1 : ℝ) 1)ᶜ = 0 := poissonGrid_support _ _ _ hl
  have hj : IsJumpLaw κ μ := poissonGrid_isJumpLaw _ _ _
  have hExp : integrableExpSet id μ = univ := by ext t; exact iff_true_intro (hj t).1
  have hInt : Integrable (fun x : ℝ => x^2) μ :=
    integrable_pow_of_mem_interior_integrableExpSet (by change 0 ∈ interior (integrableExpSet id μ); rw [hExp,interior_univ]; exact mem_univ _) 2
  have h₂ : (∫ x, x^2 ∂μ) = W := by
    rw [(poisson_jump_mean_second κ μ hS hj).2]
    exact poissonGrid_mass _ _ _
  have hm : μ {x | (1/4 : ℝ) < |x|} ≤ ∫⁻ x, ENNReal.ofReal (16*x^2) ∂μ := by
    apply meas_le_lintegral₀ (by fun_prop)
    intro x hx
    have hx' : (1/4 : ℝ) ≤ |x| := le_of_lt hx
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hx' 2
    rw [sq_abs] at he
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [he])
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul 16)
    (ae_of_all _ fun _ => by positivity),integral_const_mul,h₂] at hm
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal (by unfold W highCountVariance; positivity)] at hh

/-- For a type with a positive high-mark count, the priced carrier
has negligible mass once the grid has concentrated at the positive atom. -/
theorem section_high_type_mass (s : Sequence) {σ : SectionSpec s} (P : SectionPricing s σ)
    {lam : ℝ} {f : ℕ → ℕ} (hf : StrictMono f) (hB : Tendsto σ.B atTop atTop)
    (hPois : σ.poissonClose)
    (hTail : ∀ᶠ i in atTop, σ.mass i (fun τ => σ.carrier i τ ∩
      {g | P.threshold i < P.score i τ g}) ≤ 1/(σ.B i : ℝ))
    (hT : Tendsto (P.threshold ∘ f) atTop (𝓝 (-lam)))
    (hC : Tendsto (fun i => highCountCenter (s.params (f i)).r (P.marks (f i))) atTop (𝓝 lam))
    (hV : Tendsto (fun i => highCountVariance (s.params (f i)).r (P.marks (f i)) (P.v (f i)))
      atTop (𝓝 0)) :
    Tendsto (fun i => σ.mass (f i) (fun τ => if 0 < highTypeCount (P.marks (f i)) τ
      then σ.carrier (f i) τ else ∅)) atTop (𝓝 0) := by
  classical
  let D (i : ℕ) (τ : EndType (σ.B i)) := if 0 < highTypeCount (P.marks i) τ then σ.carrier i τ else ∅
  let C (i : ℕ) := highCountCenter (s.params i).r (P.marks i)
  let V (i : ℕ) := highCountVariance (s.params i).r (P.marks i) (P.v i)
  let err (i : ℕ) := ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ}-
    (endPoissonLaw (s.params i).r (σ.B i)).real {τ}|
  have hCT : Tendsto (fun i => P.threshold (f i)+C (f i)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_add_cancel] using hT.add hC
  have hE (i : ℕ) :
      σ.mass i (fun τ => σ.carrier i τ ∩
        {g | (1/4 : ℝ) < |P.score i τ g-(highTypeCount (P.marks i) τ-C i)|}) ≤ 16*V i+err i := by
    let l (c : EndCell (σ.B i)) := P.marks i c-highMark (P.marks i) c
    let A : Set ℝ := {x | (1/4 : ℝ) < |x|}
    let U (τ : EndType (σ.B i)) := σ.carrier i τ ∩
      {g | (1/4 : ℝ) < |P.score i τ g-(highTypeCount (P.marks i) τ-C i)|}
    have hM (τ : EndType (σ.B i)) : MeasurableSet (U τ) :=
      (section_carrier_closed s σ i τ).measurableSet.inter
        (measurableSet_lt measurable_const (by unfold SectionPricing.score; fun_prop))
    have hLift (z : EndCell (σ.B i) → ℕ) (g : Vec (σ.middle i)) :
        g ∈ U (encodeEndCounts z) →
        gridCountScore (endCellRate (s.params i).r (σ.B i)) l z+inner ℝ (P.v i) g ∈ A := by
      intro hg
      have hType : encodeEndCounts z ≠ none := by
        intro he
        have hh := hg.1
        rw [he,section_dummy_empty] at hh
        exact hh
      obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hType
      have hh := hg.2
      change (1/4 : ℝ) < |P.score i (encodeEndCounts z) g-
        (highTypeCount (P.marks i) (encodeEndCounts z)-C i)| at hh
      rw [hq] at hh
      have he : P.score i (some q) g-(highTypeCount (P.marks i) (some q)-C i) =
          gridCountScore (endCellRate (s.params i).r (σ.B i)) l z+inner ℝ (P.v i) g := by
        unfold SectionPricing.score
        rw [section_encode_score σ i (P.marks i) z q hq]
        have hz := (encodeEndCounts_some z q).mp hq
        simp only [gridCountScore,highTypeCount,Option.elim_some,C,highCountCenter,l,sub_mul,mul_sub,
          sum_sub_distrib,hz.2]
        simp only [mul_comm]
        ring
      rwa [he] at hh
    refine (section_poisson_event s σ i l (P.v i) A U
      (measurableSet_lt measurable_const (by fun_prop)) hM hLift).trans ?_
    exact add_le_add_left (high_score_remainder _ _ (P.marks_unit i) _) _
  let d (i : ℕ) := 1/(σ.B (f i) : ℝ)+16*V (f i)+err (f i)
  have hD : Tendsto d atTop (𝓝 0) := by
    have hi : Tendsto (fun i => 1/(σ.B (f i) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (hB.comp hf.tendsto_atTop))
    have hψ : Tendsto (fun i => err (f i)) atTop (𝓝 0) := hPois.comp hf.tendsto_atTop
    simpa only [d,mul_zero,zero_add] using (hi.add (hV.const_mul (16 : ℝ))).add hψ
  refine squeeze_zero' (Eventually.of_forall fun i => by unfold SectionSpec.mass; positivity) ?_ hD
  filter_upwards [hf.tendsto_atTop.eventually hTail,
    hCT.eventually_lt_const (by norm_num : (0 : ℝ)<1/2)] with i hTail hCT
  let j := f i
  have hh : σ.mass j (D j) ≤
      σ.mass j (fun τ => σ.carrier j τ ∩ {g | P.threshold j < P.score j τ g})+
      σ.mass j (fun τ => σ.carrier j τ ∩
        {g | (1/4 : ℝ) < |P.score j τ g-(highTypeCount (P.marks j) τ-C j)|}) := by
    apply section_mass_le_union
    intro τ g hg
    by_cases ht : 0 < highTypeCount (P.marks j) τ
    · have hg' : g ∈ σ.carrier j τ := by simpa only [D,ite_eq_left ht] using hg
      by_cases he : P.threshold j < P.score j τ g
      · exact Or.inl ⟨hg',he⟩
      · have ht' := highTypeCount_one _ _ ht
        have hs := le_of_not_gt he
        have hCT' : P.threshold j+C j < 1/2 := hCT
        have : (1/4 : ℝ) < -(P.score j τ g-(highTypeCount (P.marks j) τ-C j)) := by
          linarith only [ht',hs,hCT']
        exact Or.inr ⟨hg',this.trans_le (neg_le_abs _)⟩
    · simpa only [D,ite_eq_right ht,Set.mem_empty_iff_false] using hg
  change σ.mass j (D j) ≤ d i
  have h := hE j
  dsimp only [d,j] at hh h ⊢
  linarith only [hh,hTail,h]

end Window.Recover
