module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_15 : coverRow 15 = true := by decide +kernel
theorem coverRow_16 : coverRow 16 = true := by decide +kernel
theorem coverRow_17 : coverRow 17 = true := by decide +kernel
theorem coverRow_18 : coverRow 18 = true := by decide +kernel
theorem coverRow_19 : coverRow 19 = true := by decide +kernel

end Alspach.JFW.S123H
