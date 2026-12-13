module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_20 : coverRow 20 = true := by decide +kernel
theorem coverRow_21 : coverRow 21 = true := by decide +kernel
theorem coverRow_22 : coverRow 22 = true := by decide +kernel
theorem coverRow_23 : coverRow 23 = true := by decide +kernel
theorem coverRow_24 : coverRow 24 = true := by decide +kernel

end Alspach.JFW.S123H
