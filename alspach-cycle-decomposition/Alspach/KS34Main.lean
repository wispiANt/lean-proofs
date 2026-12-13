module

public import Alspach.KS34CaseA
public import Alspach.KS34CaseB
public import Alspach.KS34CaseC
public import Alspach.KS34CaseD

@[expose] public section

/-!
# KS34: V Lemma 11 (`3s4sandHamsforKn-S`, arXiv:1204.3709 §7.2)

`KS34.lemma11 : KS34.Lemma11`, the statement in `Alspach/KS34Core.lean` with its exception cases,
assembled from the four case theorems: `lemma11_A` (Case A, `S = {1,2,3,4}`), `caseB_L11`
(Case B, `{1,2,3,4,6}`), `caseC_lemma11` (Case C, `{1,2,3,4,5,7}`) and `caseD` (Case D, `{1,…,7}`,
the only case that uses `¬ Exception11`).
The case modules are imported directly; their clashing helpers were renamed (Case A: `tail93A`,
`tail94A`, `glueA`; Case D: `tail0D`, `tail93D`, `tail94D`; Case D π: `memDA`, `memDB`).
-/

namespace Alspach
namespace KS34

/-- **V Lemma 11**, exactly as stated in `KS34Core` (`Lemma11`). -/
theorem lemma11 : Lemma11 := by
  intro n _ S t q h hS hle h2 hs hx
  simp only [sets11, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · exact lemma11_A n t q h hle h2 hs
  · exact caseB_L11 n t q h hle h2 hs
  · exact caseC_lemma11 n t q h hle h2 hs
  · exact caseD n t q h hle h2 hs hx

end KS34
end Alspach
