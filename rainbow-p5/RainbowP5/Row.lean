module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def trans (t : Nat → Nat) (a b c : Nat) :=
  let x := slot (t a) (64*b+c)
  x == slot (t b) (64*a+c) && x == slot (t a) (64*c+b)

def symRow (a : Nat) :=
  loop 64 fun b => slot (tabD a) b == slot (tabD b) a &&
    bit adj (64*a+b) == bit adj (64*b+a) &&
    loop 64 fun c => trans tabP a b c && trans tabQ a b c

end RainbowP5.Sweep
