module

public import Zhang
public import Recht
public import Cubic
public import Zhao
public import Norms
public import UI3
public import UI4

@[expose] public section

/-! Common interface to all families of matrix inequalities. The statements retain their original namespaces. -/
namespace Combined
export Zhang (root_exists sharp_bounds sharp_all sharp_norm norm_classification
  upper_classification norm_minimum upper_minimum)
export Recht (normalized norm_and_equality recht_re withReplacement_sum)
end Combined
