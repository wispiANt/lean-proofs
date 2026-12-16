module
public import FK.Bridge
public import FK.Masks

@[expose] public section

/-! The packed prefix counts and the distinguished tuple are independently
reconstructed in the kernel from the lexicographic recursion. -/
namespace FK.Finite
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option Elab.async false

theorem codes10 : codes 10 3 = chunks P10 0 1 := by decide +kernel

theorem codes11 : codes 11 3 = chunks P11 0 1 := by decide +kernel

theorem codes12 : codes 12 3 = chunks P12 0 1 := by decide +kernel

theorem codes13 : codes 13 4 = chunks P13 0 3 := by decide +kernel

theorem codes14 : codes 14 4 = chunks P14 0 4 := by decide +kernel

theorem codes15 : codes 15 4 = chunks P15 0 6 := by decide +kernel

theorem codes16 : codes 16 5 = chunks P16 0 18 := by decide +kernel

theorem codes17 : codes 17 5 = chunks P17 0 25 := by decide +kernel

theorem codes19 : codes 19 6 = chunks P19 0 106 := by decide +kernel

end FK.Finite
