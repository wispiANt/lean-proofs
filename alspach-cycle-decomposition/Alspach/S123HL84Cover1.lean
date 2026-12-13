module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_5 : coverRow 5 = true := by decide +kernel
theorem coverRow_6 : coverRow 6 = true := by decide +kernel
theorem coverRow_7 : coverRow 7 = true := by decide +kernel
theorem coverRow_8 : coverRow 8 = true := by decide +kernel
theorem coverRow_9 : coverRow 9 = true := by decide +kernel

end Alspach.JFW.S123H
