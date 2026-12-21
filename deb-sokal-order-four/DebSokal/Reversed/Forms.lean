module

public import DebSokal.Certificate.Forms

/-!
# Four parameter-dependent forms for the reversal

Use `a - 1` for the initial weight offset and `t` for the next increment. The two digits
in each name give their respective exponents. The constant term is the common form `st`.
-/

@[expose] public section

namespace DebSokal.Four
def D01 : Form := [((0,4,5,9),2),((0,4,5,10),2),((0,4,8,9),-2),((0,4,8,10),-2),((0,4,9,10),-2),((0,5,8,9),-2),((0,5,8,10),-2),((0,5,9,10),-2)]
def D10 : Form := [((0,4,5,8),-11),((0,4,5,9),-13),((0,4,5,10),-4),((0,4,5,12),-1),((0,4,5,13),-7),((0,4,5,14),-12),((0,4,5,15),-6),((0,4,8,9),-9),((0,4,8,10),-8),((0,4,9,10),-6),((0,5,8,9),-9),((0,5,8,10),-8),((0,5,9,10),-6)]
def D11 : Form := [((0,4,5,9),2),((0,4,5,10),2)]
def D20 : Form := [((0,4,5,8),-4),((0,4,5,9),-3)]
end DebSokal.Four
