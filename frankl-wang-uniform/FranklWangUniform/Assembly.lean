module

public import FranklWangUniform.PairBound
public import FranklWangUniform.ModelStep
public import FranklWangUniform.DoubleShadow
public import FranklWangUniform.Missing
public import FranklWangUniform.Budget
public import FranklWangUniform.Numerical
public import FranklWangUniform.ShadowEquality
public import FranklWangUniform.SurplusSum

@[expose] public section

namespace FranklWangUniform

/-- The bound follows from the two surplus estimates. -/
theorem bound_of_remaining_steps (pointwise : PointwiseSurplus)
    (doubleSurplus : DoubleSectionSurplus) : MainBound :=
  bound_of_endpoint_steps rangeToEndpoint sectionBudget missingSetCount
    (summed_surplus_of_nonneg pointwise doubleSurplus)

/-- Assemble the bound and equality classification from the endpoint estimates,
the shifted classification and shift reversal. -/
theorem main_of_remaining_steps (localScore : LocalScoreBound)
    (doubleSurplus : DoubleSectionSurplus) (classify : ShiftedEndpointEquality)
    (reverse : EndpointShiftReversal) : MainBound ∧ MainEquality :=
  main_of_endpoint_steps rangeToEndpoint sectionBudget missingSetCount
    (summed_surplus_of_local localScore doubleSurplus) fullLayerShadowEquality classify reverse

/-- The bound follows from the pointwise surplus and the pairwise ratio bound. -/
theorem bound_of_local_estimates (pointwise : PointwiseSurplus)
    (ratios : PairwiseRatioBound) : MainBound :=
  bound_of_remaining_steps pointwise (doubleSurplus_of_shadow doubleShadow ratios)

theorem main_of_local_estimates (localScore : LocalScoreBound)
    (ratios : PairwiseRatioBound) (classify : ShiftedEndpointEquality)
    (reverse : EndpointShiftReversal) : MainBound ∧ MainEquality :=
  main_of_remaining_steps localScore (doubleSurplus_of_shadow doubleShadow ratios) classify reverse

theorem bound_of_deletion_estimates (pointwise : PointwiseSurplus)
    (models : PairwiseModelBound) : MainBound :=
  bound_of_local_estimates pointwise (ratios_of_model_bound models)

theorem pairwiseRatioBound : PairwiseRatioBound := ratios_of_model_bound pairwiseModelBound

theorem doubleSectionSurplus : DoubleSectionSurplus :=
  doubleSurplus_of_shadow doubleShadow pairwiseRatioBound

theorem bound_of_pointwise (pointwise : PointwiseSurplus) : MainBound :=
  bound_of_remaining_steps pointwise doubleSectionSurplus

theorem main_of_score_and_rigidity (score : LocalScoreBound)
    (classify : ShiftedEndpointEquality) (reverse : EndpointShiftReversal) :
    MainBound ∧ MainEquality :=
  main_of_remaining_steps score doubleSectionSurplus classify reverse

end FranklWangUniform
