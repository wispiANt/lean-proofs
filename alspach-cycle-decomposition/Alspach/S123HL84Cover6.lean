module

public import Alspach.S123HL84Defs

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_30 : coverRow 30 = true := by decide +kernel
theorem coverRow_31 : coverRow 31 = true := by decide +kernel
theorem coverRow_32 : coverRow 32 = true := by decide +kernel

end Alspach.JFW.S123H
