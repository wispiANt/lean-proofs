module

public import DebSokal.Forward.Correction
public import DebSokal.Forward.Forms

/-!
# Forward tables for pure cubics and quartic terms

Store the actions on F03, F30, F31, F22, F13 and F40. The initial signs of all six tables
can be checked with both correction tables empty. Establish the support bounds for the
finite transition tests.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000
def F03_0 : Form := [((4,8,9,12),-6),((4,8,9,16),-2),((4,8,9,17),-2),((4,8,12,13),-2),((4,9,12,13),-2)]
def F03_00 : Form := [((8,12,13,16),-4)]
def F03_001 : Form := [((8,12,16,20),4)]
def F03_01 : Form := [((4,8,12,16),10),((4,8,12,20),2),((4,8,12,21),2),((4,8,16,17),-2),((4,12,13,16),-4),((8,9,12,16),4)]
def F03_011 : Form := [((4,12,16,20),8)]
def F03_012 : Form := [((4,8,16,20),4)]
def F03_013 : Form := [((4,8,12,20),2)]
def F03_02 : Form := [((4,8,12,16),8),((4,9,12,16),4)]
def F03_022 : Form := [((4,8,12,20),4)]
def F03_023 : Form := [((4,8,12,16),4)]
def F03_03 : Form := [((4,8,9,16),-2),((4,8,12,13),-2)]
def F03_1 : Form := [((0,4,8,12),8),((0,4,8,16),4),((0,4,8,17),4),((0,4,12,13),-4),((0,4,12,16),2),((0,4,12,17),2),((0,4,13,16),2),((0,4,13,17),2),((0,8,9,12),-6),((0,8,9,16),-2),((0,8,9,17),-2),((0,8,12,13),-2),((0,9,12,13),-2),((4,5,8,12),6),((4,5,8,16),2),((4,5,8,17),2),((4,5,12,13),-2),((4,8,9,12),-4),((4,8,9,13),-2)]
def F03_11 : Form := [((0,8,12,16),20),((0,8,12,20),4),((0,8,12,21),4),((0,8,16,17),-4),((0,12,13,16),-4),((4,8,12,16),12),((4,8,12,17),4),((4,9,12,16),8),((5,8,12,16),-4)]
def F03_111 : Form := [((0,12,16,20),12),((4,8,16,20),12)]
def F03_112 : Form := [((0,8,16,20),8),((4,8,12,20),8)]
def F03_113 : Form := [((0,8,12,20),4),((4,8,12,16),8)]
def F03_12 : Form := [((0,4,12,16),10),((0,4,12,20),2),((0,4,12,21),2),((0,4,16,17),-2),((0,8,12,16),14),((0,8,12,17),2),((0,8,13,16),2),((0,9,12,16),4),((4,5,12,16),4),((4,8,9,16),-4),((4,8,12,13),4)]
def F03_122 : Form := [((0,4,16,20),4),((0,8,12,20),8),((4,8,12,16),4)]
def F03_123 : Form := [((0,4,12,20),2),((0,8,12,16),8)]
def F03_13 : Form := [((0,4,8,16),4),((0,4,12,16),6),((0,4,12,17),2),((0,4,13,16),2),((0,8,9,16),-2),((0,8,12,13),-2),((4,5,8,16),2),((4,8,9,12),-2)]
def F03_133 : Form := [((0,4,12,16),4)]
def F03_2 : Form := [((0,4,8,12),18),((0,4,8,13),2),((0,4,8,16),6),((0,4,8,17),6),((0,4,9,12),2),((0,4,9,16),2),((0,4,9,17),2),((0,4,12,13),-4),((0,5,8,12),6),((0,5,8,16),2),((0,5,8,17),2),((0,5,12,13),-2),((0,8,9,12),-4),((0,8,9,13),-2),((4,5,8,12),6),((4,5,8,13),2),((4,5,9,12),2)]
def F03_22 : Form := [((0,4,8,16),12),((0,4,8,20),4),((0,4,8,21),4),((0,4,12,16),16),((0,4,13,16),4),((0,5,12,16),4),((0,8,12,13),4),((4,5,8,16),4),((4,8,9,12),-8)]
def F03_222 : Form := [((0,4,12,20),12)]
def F03_223 : Form := [((0,4,8,20),4),((0,4,12,16),8)]
def F03_23 : Form := [((0,4,8,12),10),((0,4,8,16),14),((0,4,8,17),4),((0,4,9,16),2),((0,4,12,13),-2),((0,5,8,16),2),((0,8,9,12),-2),((4,5,8,12),4)]
def F03_233 : Form := [((0,4,8,16),8)]
def F03_3 : Form := [((0,4,5,12),-2),((0,4,8,9),-2),((0,4,8,12),14),((0,4,8,13),6),((0,4,9,12),6),((0,4,9,13),2),((0,5,8,12),6),((0,5,8,13),2),((0,5,9,12),2)]
def F03_33 : Form := [((0,4,8,12),24),((0,4,8,13),4),((0,4,9,12),4),((0,5,8,12),4)]
def F03_333 : Form := [((0,4,8,12),12)]
def bank03 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 129 then
      if k < 17 then
        if k < 8 then
          if k < 1 then
            if k = 0 then F03 else []
          else
            if k < 2 then
              if k = 1 then F03_0 else []
            else
              if k = 2 then F03_00 else []
        else
          if k < 10 then
            if k < 9 then
              if k = 8 then F03_1 else []
            else
              if k = 9 then F03_01 else []
          else
            if k < 16 then
              if k = 10 then F03_001 else []
            else
              if k = 16 then F03_11 else []
      else
        if k < 72 then
          if k < 64 then
            if k < 24 then
              if k = 17 then F03_011 else []
            else
              if k = 24 then F03_111 else []
          else
            if k < 65 then
              if k = 64 then F03_2 else []
            else
              if k = 65 then F03_02 else []
        else
          if k < 80 then
            if k < 73 then
              if k = 72 then F03_12 else []
            else
              if k = 73 then F03_012 else []
          else
            if k < 128 then
              if k = 80 then F03_112 else []
            else
              if k = 128 then F03_22 else []
    else
      if k < 576 then
        if k < 513 then
          if k < 192 then
            if k < 136 then
              if k = 129 then F03_022 else []
            else
              if k = 136 then F03_122 else []
          else
            if k < 512 then
              if k = 192 then F03_222 else []
            else
              if k = 512 then F03_3 else []
        else
          if k < 521 then
            if k < 520 then
              if k = 513 then F03_03 else []
            else
              if k = 520 then F03_13 else []
          else
            if k < 528 then
              if k = 521 then F03_013 else []
            else
              if k = 528 then F03_113 else []
      else
        if k < 1024 then
          if k < 584 then
            if k < 577 then
              if k = 576 then F03_23 else []
            else
              if k = 577 then F03_023 else []
          else
            if k < 640 then
              if k = 584 then F03_123 else []
            else
              if k = 640 then F03_223 else []
        else
          if k < 1088 then
            if k < 1032 then
              if k = 1024 then F03_33 else []
            else
              if k = 1032 then F03_133 else []
          else
            if k < 1536 then
              if k = 1088 then F03_233 else []
            else
              if k = 1536 then F03_333 else []
  else []
def pay03 : States := fun _ _ _ _ => []
lemma tiny_pay03 : Tiny pay03 := by intro i j k l _; rfl
def extra03 : States := fun _ _ _ _ => []
lemma tiny_extra03 : Tiny extra03 := by intro i j k l _; rfl
lemma short03 : Short bank03 := by intro i j k l h;unfold bank03;rw [ite_eq_right (by omega)]
lemma pass03 : simplex (pass bank03 pay03 extra03) = true := by decide +kernel
def F30_0 : Form := [((4,8,9,16),-1),((4,8,12,13),-3)]
def F30_01 : Form := [((4,8,12,20),1)]
def F30_02 : Form := [((4,8,12,16),4)]
def F30_1 : Form := [((0,4,8,12),6),((0,4,8,16),10),((0,4,8,17),6),((0,4,9,16),2),((0,4,12,16),10),((0,4,12,17),15),((0,4,12,18),6),((0,4,13,16),9),((0,4,13,17),6),((0,4,14,16),2),((0,8,9,16),-1),((0,8,12,13),-3),((4,5,8,12),6),((4,5,8,16),9),((4,5,8,17),6),((4,5,9,16),2),((4,8,9,12),17),((4,8,9,13),6),((4,8,10,12),6)]
def F30_11 : Form := [((0,8,12,16),12),((0,8,12,20),10),((0,8,12,21),6),((0,8,13,20),2),((4,8,9,20),-4),((4,8,12,16),2),((4,8,13,16),6),((5,8,12,16),-6)]
def F30_111 : Form := [((0,12,16,20),6),((4,8,12,24),6)]
def F30_112 : Form := [((0,8,12,24),2),((0,8,16,20),6),((4,8,12,20),12)]
def F30_113 : Form := [((0,8,12,20),8)]
def F30_12 : Form := [((0,4,8,20),2),((0,4,12,16),12),((0,4,12,20),9),((0,4,12,21),6),((0,4,13,20),2),((0,8,12,16),34),((0,8,12,17),12),((0,8,13,16),8),((4,5,8,20),2),((4,5,12,16),6),((4,8,9,16),-4),((4,8,12,13),-12)]
def F30_122 : Form := [((0,4,12,24),2),((0,4,16,20),6),((0,8,12,20),16),((4,8,12,16),30)]
def F30_123 : Form := [((0,4,12,20),8),((0,8,12,16),20)]
def F30_13 : Form := [((0,4,8,16),8),((0,4,12,16),30),((0,4,12,17),12),((0,4,13,16),8),((4,5,8,16),8),((4,8,9,12),12)]
def F30_133 : Form := [((0,4,12,16),20)]
def F30_2 : Form := [((0,4,8,12),74),((0,4,8,13),24),((0,4,8,16),43),((0,4,8,17),54),((0,4,8,18),18),((0,4,9,12),14),((0,4,9,16),19),((0,4,9,17),12),((0,4,10,16),2),((0,4,12,13),3),((0,4,12,14),4),((0,5,8,12),6),((0,5,8,16),9),((0,5,8,17),6),((0,5,9,16),2),((0,8,9,12),17),((0,8,9,13),6),((0,8,10,12),6),((4,5,8,12),30),((4,5,8,13),12),((4,5,9,12),8)]
def F30_22 : Form := [((0,4,8,16),40),((0,4,8,20),30),((0,4,8,21),18),((0,4,9,20),4),((0,4,12,16),66),((0,4,12,17),24),((0,4,13,16),10),((0,5,8,20),2),((0,5,12,16),6),((0,8,9,16),12),((0,8,12,13),-8),((4,5,8,16),16),((4,8,9,12),-16)]
def F30_222 : Form := [((0,4,8,24),6),((0,4,12,20),36),((0,8,12,16),30)]
def F30_223 : Form := [((0,4,8,20),24),((0,4,12,16),40)]
def F30_23 : Form := [((0,4,8,12),44),((0,4,8,16),102),((0,4,8,17),36),((0,4,9,16),16),((0,4,12,13),4),((0,5,8,16),8),((0,8,9,12),12),((4,5,8,12),20)]
def F30_233 : Form := [((0,4,8,16),60)]
def F30_3 : Form := [((0,4,8,12),140),((0,4,8,13),102),((0,4,8,14),24),((0,4,9,12),64),((0,4,9,13),24),((0,4,10,12),8),((0,5,8,12),30),((0,5,8,13),12),((0,5,9,12),8)]
def F30_33 : Form := [((0,4,8,12),240),((0,4,8,13),60),((0,4,9,12),40),((0,5,8,12),20)]
def F30_333 : Form := [((0,4,8,12),120)]
def bank30 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 136 then
      if k < 24 then
        if k < 8 then
          if k < 1 then
            if k = 0 then F30 else []
          else
            if k = 1 then F30_0 else []
        else
          if k < 9 then
            if k = 8 then F30_1 else []
          else
            if k < 16 then
              if k = 9 then F30_01 else []
            else
              if k = 16 then F30_11 else []
      else
        if k < 72 then
          if k < 64 then
            if k = 24 then F30_111 else []
          else
            if k < 65 then
              if k = 64 then F30_2 else []
            else
              if k = 65 then F30_02 else []
        else
          if k < 80 then
            if k = 72 then F30_12 else []
          else
            if k < 128 then
              if k = 80 then F30_112 else []
            else
              if k = 128 then F30_22 else []
    else
      if k < 584 then
        if k < 520 then
          if k < 192 then
            if k = 136 then F30_122 else []
          else
            if k < 512 then
              if k = 192 then F30_222 else []
            else
              if k = 512 then F30_3 else []
        else
          if k < 528 then
            if k = 520 then F30_13 else []
          else
            if k < 576 then
              if k = 528 then F30_113 else []
            else
              if k = 576 then F30_23 else []
      else
        if k < 1032 then
          if k < 640 then
            if k = 584 then F30_123 else []
          else
            if k < 1024 then
              if k = 640 then F30_223 else []
            else
              if k = 1024 then F30_33 else []
        else
          if k < 1088 then
            if k = 1032 then F30_133 else []
          else
            if k < 1536 then
              if k = 1088 then F30_233 else []
            else
              if k = 1536 then F30_333 else []
  else []
def pay30 : States := fun _ _ _ _ => []
lemma tiny_pay30 : Tiny pay30 := by intro i j k l _; rfl
def extra30 : States := fun _ _ _ _ => []
lemma tiny_extra30 : Tiny extra30 := by intro i j k l _; rfl
lemma short30 : Short bank30 := by intro i j k l h;unfold bank30;rw [ite_eq_right (by omega)]
lemma pass30 : simplex (pass bank30 pay30 extra30) = true := by decide +kernel
def F31_0 : Form := [((4,8,9,16),-1),((4,8,12,13),-3)]
def F31_01 : Form := [((4,8,12,20),1)]
def F31_02 : Form := [((4,8,12,16),4)]
def F31_1 : Form := [((0,4,8,16),8),((0,4,12,16),16),((0,4,12,17),9),((0,4,13,16),7),((0,8,9,16),-1),((0,8,12,13),-3),((4,5,8,16),7),((4,8,9,12),5)]
def F31_11 : Form := [((0,8,12,20),8),((4,8,12,16),8)]
def F31_12 : Form := [((0,4,12,20),7),((0,8,12,16),20)]
def F31_13 : Form := [((0,4,12,16),16)]
def F31_2 : Form := [((0,4,8,12),36),((0,4,8,16),54),((0,4,8,17),24),((0,4,9,16),13),((0,4,12,13),-1),((0,5,8,16),7),((0,8,9,12),5),((4,5,8,12),16)]
def F31_22 : Form := [((0,4,8,20),20),((0,4,12,16),32)]
def F31_23 : Form := [((0,4,8,16),44)]
def F31_3 : Form := [((0,4,8,12),120),((0,4,8,13),36),((0,4,9,12),28),((0,5,8,12),16)]
def F31_33 : Form := [((0,4,8,12),80)]
def bank31 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 65 then
      if k < 9 then
        if k < 1 then
          if k = 0 then F31 else []
        else
          if k < 8 then
            if k = 1 then F31_0 else []
          else
            if k = 8 then F31_1 else []
      else
        if k < 16 then
          if k = 9 then F31_01 else []
        else
          if k < 64 then
            if k = 16 then F31_11 else []
          else
            if k = 64 then F31_2 else []
    else
      if k < 512 then
        if k < 72 then
          if k = 65 then F31_02 else []
        else
          if k < 128 then
            if k = 72 then F31_12 else []
          else
            if k = 128 then F31_22 else []
      else
        if k < 576 then
          if k < 520 then
            if k = 512 then F31_3 else []
          else
            if k = 520 then F31_13 else []
        else
          if k < 1024 then
            if k = 576 then F31_23 else []
          else
            if k = 1024 then F31_33 else []
  else []
def pay31 : States := fun _ _ _ _ => []
lemma tiny_pay31 : Tiny pay31 := by intro i j k l _; rfl
def extra31 : States := fun _ _ _ _ => []
lemma tiny_extra31 : Tiny extra31 := by intro i j k l _; rfl
lemma short31 : Short bank31 := by intro i j k l h;unfold bank31;rw [ite_eq_right (by omega)]
lemma pass31 : simplex (pass bank31 pay31 extra31) = true := by decide +kernel
def F22_0 : Form := [((4,8,9,16),-3),((4,8,12,13),-4)]
def F22_01 : Form := [((4,8,12,20),3)]
def F22_02 : Form := [((4,8,12,16),7)]
def F22_1 : Form := [((0,4,8,16),10),((0,4,12,16),15),((0,4,12,17),8),((0,4,13,16),7),((0,8,9,16),-3),((0,8,12,13),-4),((4,5,8,16),7),((4,8,9,12),-1)]
def F22_11 : Form := [((0,8,12,20),10),((4,8,12,16),16)]
def F22_12 : Form := [((0,4,12,20),7),((0,8,12,16),22)]
def F22_13 : Form := [((0,4,12,16),15)]
def F22_2 : Form := [((0,4,8,12),32),((0,4,8,16),45),((0,4,8,17),18),((0,4,9,16),11),((0,4,12,13),-3),((0,5,8,16),7),((0,8,9,12),-1),((4,5,8,12),15)]
def F22_22 : Form := [((0,4,8,20),18),((0,4,12,16),28)]
def F22_23 : Form := [((0,4,8,16),36)]
def F22_3 : Form := [((0,4,8,12),90),((0,4,8,13),24),((0,4,9,12),21),((0,5,8,12),15)]
def F22_33 : Form := [((0,4,8,12),60)]
def bank22 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 65 then
      if k < 9 then
        if k < 1 then
          if k = 0 then F22 else []
        else
          if k < 8 then
            if k = 1 then F22_0 else []
          else
            if k = 8 then F22_1 else []
      else
        if k < 16 then
          if k = 9 then F22_01 else []
        else
          if k < 64 then
            if k = 16 then F22_11 else []
          else
            if k = 64 then F22_2 else []
    else
      if k < 512 then
        if k < 72 then
          if k = 65 then F22_02 else []
        else
          if k < 128 then
            if k = 72 then F22_12 else []
          else
            if k = 128 then F22_22 else []
      else
        if k < 576 then
          if k < 520 then
            if k = 512 then F22_3 else []
          else
            if k = 520 then F22_13 else []
        else
          if k < 1024 then
            if k = 576 then F22_23 else []
          else
            if k = 1024 then F22_33 else []
  else []
def pay22 : States := fun _ _ _ _ => []
lemma tiny_pay22 : Tiny pay22 := by intro i j k l _; rfl
def extra22 : States := fun _ _ _ _ => []
lemma tiny_extra22 : Tiny extra22 := by intro i j k l _; rfl
lemma short22 : Short bank22 := by intro i j k l h;unfold bank22;rw [ite_eq_right (by omega)]
lemma pass22 : simplex (pass bank22 pay22 extra22) = true := by decide +kernel
def F13_0 : Form := [((4,8,9,16),-2),((4,8,12,13),-2)]
def F13_01 : Form := [((4,8,12,20),2)]
def F13_02 : Form := [((4,8,12,16),4)]
def F13_1 : Form := [((0,4,8,16),4),((0,4,12,16),4),((0,4,12,17),2),((0,4,13,16),2),((0,8,9,16),-2),((0,8,12,13),-2),((4,5,8,16),2),((4,8,9,12),-2)]
def F13_11 : Form := [((0,8,12,20),4),((4,8,12,16),8)]
def F13_12 : Form := [((0,4,12,20),2),((0,8,12,16),8)]
def F13_13 : Form := [((0,4,12,16),4)]
def F13_2 : Form := [((0,4,8,12),10),((0,4,8,16),10),((0,4,8,17),4),((0,4,9,16),2),((0,4,12,13),-2),((0,5,8,16),2),((0,8,9,12),-2),((4,5,8,12),4)]
def F13_22 : Form := [((0,4,8,20),4),((0,4,12,16),8)]
def F13_23 : Form := [((0,4,8,16),8)]
def F13_3 : Form := [((0,4,8,12),18),((0,4,8,13),4),((0,4,9,12),4),((0,5,8,12),4)]
def F13_33 : Form := [((0,4,8,12),12)]
def bank13 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 65 then
      if k < 9 then
        if k < 1 then
          if k = 0 then F13 else []
        else
          if k < 8 then
            if k = 1 then F13_0 else []
          else
            if k = 8 then F13_1 else []
      else
        if k < 16 then
          if k = 9 then F13_01 else []
        else
          if k < 64 then
            if k = 16 then F13_11 else []
          else
            if k = 64 then F13_2 else []
    else
      if k < 512 then
        if k < 72 then
          if k = 65 then F13_02 else []
        else
          if k < 128 then
            if k = 72 then F13_12 else []
          else
            if k = 128 then F13_22 else []
      else
        if k < 576 then
          if k < 520 then
            if k = 512 then F13_3 else []
          else
            if k = 520 then F13_13 else []
        else
          if k < 1024 then
            if k = 576 then F13_23 else []
          else
            if k = 1024 then F13_33 else []
  else []
def pay13 : States := fun _ _ _ _ => []
lemma tiny_pay13 : Tiny pay13 := by intro i j k l _; rfl
def extra13 : States := fun _ _ _ _ => []
lemma tiny_extra13 : Tiny extra13 := by intro i j k l _; rfl
lemma short13 : Short bank13 := by intro i j k l h;unfold bank13;rw [ite_eq_right (by omega)]
lemma pass13 : simplex (pass bank13 pay13 extra13) = true := by decide +kernel
def F40_1 : Form := [((0,4,8,16),2),((0,4,12,16),5),((0,4,12,17),3),((0,4,13,16),2),((4,5,8,16),2),((4,8,9,12),3)]
def F40_11 : Form := [((0,8,12,20),2)]
def F40_12 : Form := [((0,4,12,20),2),((0,8,12,16),5)]
def F40_13 : Form := [((0,4,12,16),5)]
def F40_2 : Form := [((0,4,8,12),11),((0,4,8,16),18),((0,4,8,17),9),((0,4,9,16),4),((0,4,12,13),1),((0,5,8,16),2),((0,8,9,12),3),((4,5,8,12),5)]
def F40_22 : Form := [((0,4,8,20),6),((0,4,12,16),10)]
def F40_23 : Form := [((0,4,8,16),15)]
def F40_3 : Form := [((0,4,8,12),45),((0,4,8,13),15),((0,4,9,12),10),((0,5,8,12),5)]
def F40_33 : Form := [((0,4,8,12),30)]
def bank40 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 128 then
      if k < 16 then
        if k < 8 then
          if k = 0 then F40 else []
        else
          if k = 8 then F40_1 else []
      else
        if k < 64 then
          if k = 16 then F40_11 else []
        else
          if k < 72 then
            if k = 64 then F40_2 else []
          else
            if k = 72 then F40_12 else []
    else
      if k < 520 then
        if k < 512 then
          if k = 128 then F40_22 else []
        else
          if k = 512 then F40_3 else []
      else
        if k < 576 then
          if k = 520 then F40_13 else []
        else
          if k < 1024 then
            if k = 576 then F40_23 else []
          else
            if k = 1024 then F40_33 else []
  else []
def pay40 : States := fun _ _ _ _ => []
lemma tiny_pay40 : Tiny pay40 := by intro i j k l _; rfl
def extra40 : States := fun _ _ _ _ => []
lemma tiny_extra40 : Tiny extra40 := by intro i j k l _; rfl
lemma short40 : Short bank40 := by intro i j k l h;unfold bank40;rw [ite_eq_right (by omega)]
lemma pass40 : simplex (pass bank40 pay40 extra40) = true := by decide +kernel
end DebSokal.Four.Fwd
