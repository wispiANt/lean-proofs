module

public import DebSokal.Forward.Correction
public import DebSokal.Forward.Forms

/-!
# Forward tables of total degree five and six

The four degree-five forms F41, F50, F32 and F23 have only a few nonempty successors. The
degree-six forms F60, F51, F42 and F33 are supported at the zero state alone. Verify all
eight initial signs with empty correction tables.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000
def F41_1 : Form := [((0,4,12,16),4)]
def F41_2 : Form := [((0,4,8,16),11)]
def F41_3 : Form := [((0,4,8,12),20)]
def bank41 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 64 then
      if k < 8 then
        if k = 0 then F41 else []
      else
        if k = 8 then F41_1 else []
    else
      if k < 512 then
        if k = 64 then F41_2 else []
      else
        if k = 512 then F41_3 else []
  else []
def pay41 : States := fun _ _ _ _ => []
lemma tiny_pay41 : Tiny pay41 := by intro i j k l _; rfl
def extra41 : States := fun _ _ _ _ => []
lemma tiny_extra41 : Tiny extra41 := by intro i j k l _; rfl
lemma short41 : Short bank41 := by intro i j k l h;unfold bank41;rw [ite_eq_right (by omega)]
lemma pass41 : simplex (pass bank41 pay41 extra41) = true := by decide +kernel
def F50_1 : Form := [((0,4,12,16),1)]
def F50_2 : Form := [((0,4,8,16),3)]
def F50_3 : Form := [((0,4,8,12),6)]
def bank50 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 64 then
      if k < 8 then
        if k = 0 then F50 else []
      else
        if k = 8 then F50_1 else []
    else
      if k < 512 then
        if k = 64 then F50_2 else []
      else
        if k = 512 then F50_3 else []
  else []
def pay50 : States := fun _ _ _ _ => []
lemma tiny_pay50 : Tiny pay50 := by intro i j k l _; rfl
def extra50 : States := fun _ _ _ _ => []
lemma tiny_extra50 : Tiny extra50 := by intro i j k l _; rfl
lemma short50 : Short bank50 := by intro i j k l h;unfold bank50;rw [ite_eq_right (by omega)]
lemma pass50 : simplex (pass bank50 pay50 extra50) = true := by decide +kernel
def F32_1 : Form := [((0,4,12,16),5)]
def F32_2 : Form := [((0,4,8,16),12)]
def F32_3 : Form := [((0,4,8,12),20)]
def bank32 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 64 then
      if k < 8 then
        if k = 0 then F32 else []
      else
        if k = 8 then F32_1 else []
    else
      if k < 512 then
        if k = 64 then F32_2 else []
      else
        if k = 512 then F32_3 else []
  else []
def pay32 : States := fun _ _ _ _ => []
lemma tiny_pay32 : Tiny pay32 := by intro i j k l _; rfl
def extra32 : States := fun _ _ _ _ => []
lemma tiny_extra32 : Tiny extra32 := by intro i j k l _; rfl
lemma short32 : Short bank32 := by intro i j k l h;unfold bank32;rw [ite_eq_right (by omega)]
lemma pass32 : simplex (pass bank32 pay32 extra32) = true := by decide +kernel
def F23_1 : Form := [((0,4,12,16),2)]
def F23_2 : Form := [((0,4,8,16),4)]
def F23_3 : Form := [((0,4,8,12),6)]
def bank23 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k < 64 then
      if k < 8 then
        if k = 0 then F23 else []
      else
        if k = 8 then F23_1 else []
    else
      if k < 512 then
        if k = 64 then F23_2 else []
      else
        if k = 512 then F23_3 else []
  else []
def pay23 : States := fun _ _ _ _ => []
lemma tiny_pay23 : Tiny pay23 := by intro i j k l _; rfl
def extra23 : States := fun _ _ _ _ => []
lemma tiny_extra23 : Tiny extra23 := by intro i j k l _; rfl
lemma short23 : Short bank23 := by intro i j k l h;unfold bank23;rw [ite_eq_right (by omega)]
lemma pass23 : simplex (pass bank23 pay23 extra23) = true := by decide +kernel
def bank60 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k = 0 then F60 else []
  else []
def pay60 : States := fun _ _ _ _ => []
lemma tiny_pay60 : Tiny pay60 := by intro i j k l _; rfl
def extra60 : States := fun _ _ _ _ => []
lemma tiny_extra60 : Tiny extra60 := by intro i j k l _; rfl
lemma short60 : Short bank60 := by intro i j k l h;unfold bank60;rw [ite_eq_right (by omega)]
lemma pass60 : simplex (pass bank60 pay60 extra60) = true := by decide +kernel
def bank51 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k = 0 then F51 else []
  else []
def pay51 : States := fun _ _ _ _ => []
lemma tiny_pay51 : Tiny pay51 := by intro i j k l _; rfl
def extra51 : States := fun _ _ _ _ => []
lemma tiny_extra51 : Tiny extra51 := by intro i j k l _; rfl
lemma short51 : Short bank51 := by intro i j k l h;unfold bank51;rw [ite_eq_right (by omega)]
lemma pass51 : simplex (pass bank51 pay51 extra51) = true := by decide +kernel
def bank42 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k = 0 then F42 else []
  else []
def pay42 : States := fun _ _ _ _ => []
lemma tiny_pay42 : Tiny pay42 := by intro i j k l _; rfl
def extra42 : States := fun _ _ _ _ => []
lemma tiny_extra42 : Tiny extra42 := by intro i j k l _; rfl
lemma short42 : Short bank42 := by intro i j k l h;unfold bank42;rw [ite_eq_right (by omega)]
lemma pass42 : simplex (pass bank42 pay42 extra42) = true := by decide +kernel
def bank33 (a b c d : ℕ) : Form :=
  if a+b+c+d < 7 then
    let k := a+8*b+64*c+512*d
    if k = 0 then F33 else []
  else []
def pay33 : States := fun _ _ _ _ => []
lemma tiny_pay33 : Tiny pay33 := by intro i j k l _; rfl
def extra33 : States := fun _ _ _ _ => []
lemma tiny_extra33 : Tiny extra33 := by intro i j k l _; rfl
lemma short33 : Short bank33 := by intro i j k l h;unfold bank33;rw [ite_eq_right (by omega)]
lemma pass33 : simplex (pass bank33 pay33 extra33) = true := by decide +kernel
end DebSokal.Four.Fwd
