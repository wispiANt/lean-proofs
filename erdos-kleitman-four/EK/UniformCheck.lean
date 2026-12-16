module

public import EK.Poly4

@[expose] public section


namespace EK.Large

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

def verified (v : EK.Finite.Row) : Bool :=
  [0, (1/4 : Rat)].all fun x =>
    [false,true].all fun m => [false,true].all fun w => check v x m w

theorem first : verified (rows[0]'(by decide)) = true := by decide +kernel
theorem second : verified (rows[1]'(by decide)) = true := by decide +kernel
theorem third : verified (rows[2]'(by decide)) = true := by decide +kernel
theorem fourth : verified (rows[3]'(by decide)) = true := by decide +kernel

theorem verified_all : rows.all verified = true := by
  simp only [rows, List.all_cons, Bool.and_eq_true, List.all_nil]
  exact ⟨first,second,third,fourth,True.intro⟩
end EK.Large
