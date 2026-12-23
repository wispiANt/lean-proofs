module

public import RainbowP5.Generated.Row00
public import RainbowP5.Generated.Row01
public import RainbowP5.Generated.Row02
public import RainbowP5.Generated.Row03
public import RainbowP5.Generated.Row04
public import RainbowP5.Generated.Row05
public import RainbowP5.Generated.Row06
public import RainbowP5.Generated.Row07
public import RainbowP5.Generated.Row08
public import RainbowP5.Generated.Row09
public import RainbowP5.Generated.Row10
public import RainbowP5.Generated.Row11
public import RainbowP5.Generated.Row12
public import RainbowP5.Generated.Row13
public import RainbowP5.Generated.Row14
public import RainbowP5.Generated.Row15

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem checked : loop 64 symRow = true :=
  step (n := 63) sym63 (step (n := 62) sym62 (step (n := 61) sym61 (step (n := 60) sym60 (step (n := 59) sym59 (step (n := 58) sym58 (step (n := 57) sym57 (step (n := 56) sym56 (step (n := 55) sym55 (step (n := 54) sym54 (step (n := 53) sym53 (step (n := 52) sym52 (step (n := 51) sym51 (step (n := 50) sym50 (step (n := 49) sym49 (step (n := 48) sym48 (step (n := 47) sym47 (step (n := 46) sym46 (step (n := 45) sym45 (step (n := 44) sym44 (step (n := 43) sym43 (step (n := 42) sym42 (step (n := 41) sym41 (step (n := 40) sym40 (step (n := 39) sym39 (step (n := 38) sym38 (step (n := 37) sym37 (step (n := 36) sym36 (step (n := 35) sym35 (step (n := 34) sym34 (step (n := 33) sym33 (step (n := 32) sym32 (step (n := 31) sym31 (step (n := 30) sym30 (step (n := 29) sym29 (step (n := 28) sym28 (step (n := 27) sym27 (step (n := 26) sym26 (step (n := 25) sym25 (step (n := 24) sym24 (step (n := 23) sym23 (step (n := 22) sym22 (step (n := 21) sym21 (step (n := 20) sym20 (step (n := 19) sym19 (step (n := 18) sym18 (step (n := 17) sym17 (step (n := 16) sym16 (step (n := 15) sym15 (step (n := 14) sym14 (step (n := 13) sym13 (step (n := 12) sym12 (step (n := 11) sym11 (step (n := 10) sym10 (step (n := 9) sym9 (step (n := 8) sym8 (step (n := 7) sym7 (step (n := 6) sym6 (step (n := 5) sym5 (step (n := 4) sym4 (step (n := 3) sym3 (step (n := 2) sym2 (step (n := 1) sym1 (step (n := 0) sym0 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end RainbowP5.Sweep
