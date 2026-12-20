module
public import Multipartite.FourRow
public import Multipartite.Lower
public import Multipartite.Maximum
@[expose] public section
namespace Gap
theorem transition : Transition := transition_of_lower lower
theorem diagonals : Diagonals := diagonals_of_lower lower
theorem shifted : Shifted := shifted_of_lower lower
end Gap
