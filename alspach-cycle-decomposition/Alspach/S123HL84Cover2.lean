module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_10 : coverRow 10 = true := by decide +kernel
theorem coverRow_11 : coverRow 11 = true := by decide +kernel
theorem coverRow_12 : coverRow 12 = true := by decide +kernel
theorem coverRow_13 : coverRow 13 = true := by decide +kernel
theorem coverRow_14 : coverRow 14 = true := by decide +kernel

end Alspach.JFW.S123H
