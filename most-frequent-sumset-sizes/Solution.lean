module

public import Sumset.Statements
public import Sumset

@[expose] public section

namespace Sumsets

theorem improved_frequency : ImprovedFrequency :=
  fun _ hk => Packing.gap_pattern_improved hk

theorem sharp_threshold : SharpThreshold :=
  fun _ _ _ hk hq => Packing.maximal_probability_little_o_iff hk hq

theorem counterexample : Counterexample :=
  ⟨Four.peaks, Four.neither_eventually_monotone⟩

end Sumsets
