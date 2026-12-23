module
public import FourHoles.Sharp.Page0
public import FourHoles.Sharp.Page1
public import FourHoles.Sharp.Page2
public import FourHoles.Sharp.Page3
public import FourHoles.Sharp.Page4
public import FourHoles.Sharp.Page5
public import FourHoles.Sharp.Page6
public import FourHoles.Sharp.Page7
public import FourHoles.Sharp.Page8
public import FourHoles.Sharp.Page9
public import FourHoles.Sharp.Page10
public import FourHoles.Sharp.Page11
public import FourHoles.Sharp.Page12
public import FourHoles.Sharp.Page13
public import FourHoles.Sharp.Page14
public import FourHoles.Sharp.Page15
@[expose] public section
namespace Corner.Frozen
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def db : Store := (.fork (.fork (.fork (.fork bank0 bank8) (.fork bank4 bank12)) (.fork (.fork bank2 bank10) (.fork bank6 bank14))) (.fork (.fork (.fork bank1 bank9) (.fork bank5 bank13)) (.fork (.fork bank3 bank11) (.fork bank7 bank15))))
end Corner.Frozen
