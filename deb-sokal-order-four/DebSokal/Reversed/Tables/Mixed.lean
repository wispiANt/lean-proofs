module

public import DebSokal.Reversed.Forms
public import DebSokal.Certificate.Transitions

/-!
# Reversal table for the coefficient of `(a - 1) * t`

Start with the signed form D11 at the zero state. Each suffix records the degrees of the
actions leading to a stored form. The lookup gives an empty form for unlisted states and
for all total indices above six.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def D11_1 : Form := [((0,4,8,9),-2),((0,4,8,13),-2),((0,4,8,14),-2),((4,5,8,9),-2)]
def D11_11 : Form := [((0,8,12,13),-2),((4,8,9,12),-4)]
def D11_111 : Form := [((4,8,12,16),6)]
def D11_112 : Form := [((0,8,12,16),2)]
def D11_12 : Form := [((0,4,8,12),2),((0,4,12,13),-2),((4,5,8,12),2)]
def D11_122 : Form := [((0,4,12,16),2)]
def D11_13 : Form := [((0,4,8,12),-2),((0,4,8,13),-2)]
def D11_133 : Form := [((0,4,8,12),-2)]
def D11_2 : Form := [((0,4,8,9),-6),((0,4,8,10),-2),((0,5,8,9),-2)]
def D11_22 : Form := [((0,4,8,12),8),((0,4,8,13),-2),((0,4,9,12),4),((0,5,8,12),2)]
def D11_222 : Form := [((0,4,8,16),6)]
def D11_223 : Form := [((0,4,8,12),4)]
def D11_23 : Form := [((0,4,8,9),-4)]
def D11_3 : Form := [((0,4,5,8),2),((0,4,5,9),2)]
def D11_33 : Form := [((0,4,5,8),2)]
def tab11 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 136 then
      if k < 64 then
        if k < 16 then
          if k < 8 then
            if k = 0 then D11 else []
          else
            if k = 8 then D11_1 else []
        else
          if k < 24 then
            if k = 16 then D11_11 else []
          else
            if k = 24 then D11_111 else []
      else
        if k < 80 then
          if k < 72 then
            if k = 64 then D11_2 else []
          else
            if k = 72 then D11_12 else []
        else
          if k < 128 then
            if k = 80 then D11_112 else []
          else
            if k = 128 then D11_22 else []
    else
      if k < 576 then
        if k < 512 then
          if k < 192 then
            if k = 136 then D11_122 else []
          else
            if k = 192 then D11_222 else []
        else
          if k < 520 then
            if k = 512 then D11_3 else []
          else
            if k = 520 then D11_13 else []
      else
        if k < 1024 then
          if k < 640 then
            if k = 576 then D11_23 else []
          else
            if k = 640 then D11_223 else []
        else
          if k < 1032 then
            if k = 1024 then D11_33 else []
          else
            if k = 1032 then D11_133 else []
  else []
end DebSokal.Four
