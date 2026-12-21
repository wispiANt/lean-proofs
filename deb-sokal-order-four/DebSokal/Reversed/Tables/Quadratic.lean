module

public import DebSokal.Reversed.Forms
public import DebSokal.Certificate.Transitions

/-!
# Reversal table for the coefficient of `(a - 1)^2`

Start with the signed form D20 at the zero state. Each suffix records the degrees of the
actions leading to a stored form. The lookup gives an empty form for unlisted states and
for all total indices above six.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def D20_1 : Form := [((0,4,8,12),4),((0,4,8,13),3)]
def D20_13 : Form := [((0,4,8,12),3)]
def D20_2 : Form := [((0,4,8,9),6)]
def D20_22 : Form := [((0,4,8,12),-6)]
def D20_3 : Form := [((0,4,5,8),-3)]
def tab20 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 128 then
      if k < 8 then
        if k = 0 then D20 else []
      else
        if k < 64 then
          if k = 8 then D20_1 else []
        else
          if k = 64 then D20_2 else []
    else
      if k < 512 then
        if k = 128 then D20_22 else []
      else
        if k < 520 then
          if k = 512 then D20_3 else []
        else
          if k = 520 then D20_13 else []
  else []
end DebSokal.Four
