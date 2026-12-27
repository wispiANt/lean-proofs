module

public import CrossBiased

public section
namespace CrossBiased

/-- Maximum product and all maximizing pairs for two biases below one half. -/
theorem theorem_one : TheoremOne :=
  ⟨block_theorem,fun _ _ _ _ hd hn => exception_formula hd hn⟩

/-- Supporting examples showing why the additional entries are needed. -/
theorem theorem_two : TheoremTwo := ⟨finite_example,asymptotic_example⟩
end CrossBiased
