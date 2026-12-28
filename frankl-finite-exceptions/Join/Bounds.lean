module

public import BoundProof.Bounded45.TheoremA
public import Chord.ChordInequalities
public import Joined.Window.FranklBridge

@[expose] public section

namespace Window


theorem theoremA : Stmt_TheoremA := by
  intro σ hσ
  obtain ⟨C, hC⟩ := Bounded45.theoremA.{0,0} (@Chord.iid_bound) (@Chord.poisson_bound)
    σ hσ.1 hσ.2
  -- Enforce positive r before using the range bound to subtract k and t.
  refine ⟨(max C 3 : ℕ), ?_⟩
  intro r t k n hr hrt htk hk hgap
  have hr' : max C 3 ≤ r := by exact_mod_cast hr
  have hkn := k_le_n (show 0 < r by omega) hk
  rw [Nat.cast_sub (htk.trans hkn), Nat.cast_sub hkn] at hgap
  exact hC r t k n ((le_max_left _ _).trans hr') hrt htk hk hgap

end Window
