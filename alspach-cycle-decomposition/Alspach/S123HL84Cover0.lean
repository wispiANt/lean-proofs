module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_0 : coverRow 0 = true := by decide +kernel
theorem coverRow_1 : coverRow 1 = true := by decide +kernel
theorem coverRow_2 : coverRow 2 = true := by decide +kernel
theorem coverRow_3 : coverRow 3 = true := by decide +kernel
theorem coverRow_4 : coverRow 4 = true := by decide +kernel

end Alspach.JFW.S123H
