module

public import DebSokal.Forward.Tables.HigherDegrees

/-!
# Signs of the degree-five and degree-six coefficients

Check all transitions of the eight highest-degree forms and apply the finite certificate
to each one. These are the last inequalities needed for the nonconstant part of the
forward expansion.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma tick41 : simplex (okStep bank41) = true := by decide +kernel
theorem good41 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F41) :=
  proves short41 tiny_pay41 tiny_extra41 pass41 tick41 l hl
lemma tick50 : simplex (okStep bank50) = true := by decide +kernel
theorem good50 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F50) :=
  proves short50 tiny_pay50 tiny_extra50 pass50 tick50 l hl
lemma tick32 : simplex (okStep bank32) = true := by decide +kernel
theorem good32 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F32) :=
  proves short32 tiny_pay32 tiny_extra32 pass32 tick32 l hl
lemma tick23 : simplex (okStep bank23) = true := by decide +kernel
theorem good23 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F23) :=
  proves short23 tiny_pay23 tiny_extra23 pass23 tick23 l hl
lemma tick60 : simplex (okStep bank60) = true := by decide +kernel
theorem good60 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F60) :=
  proves short60 tiny_pay60 tiny_extra60 pass60 tick60 l hl
lemma tick51 : simplex (okStep bank51) = true := by decide +kernel
theorem good51 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F51) :=
  proves short51 tiny_pay51 tiny_extra51 pass51 tick51 l hl
lemma tick42 : simplex (okStep bank42) = true := by decide +kernel
theorem good42 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F42) :=
  proves short42 tiny_pay42 tiny_extra42 pass42 tick42 l hl
lemma tick33 : simplex (okStep bank33) = true := by decide +kernel
theorem good33 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F33) :=
  proves short33 tiny_pay33 tiny_extra33 pass33 tick33 l hl
end DebSokal.Four.Fwd
