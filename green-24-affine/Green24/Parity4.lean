module

public import Green24.Parity3

@[expose] public section

namespace Green24
set_option Elab.async false
set_option maxHeartbeats 60000000
theorem size14parity4 : every 5 (screenPair 14 4 5 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
end Green24
