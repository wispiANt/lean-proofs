module

public import DebSokal.Certificate.Propagation
public import DebSokal.Reversed.Tables.Increment
public import DebSokal.Reversed.Tables.Offset
public import DebSokal.Reversed.Tables.Mixed
public import DebSokal.Reversed.Tables.Quadratic

/-!
# Corrections at the endpoints of the increment interval

Check the square corrections for the linear and quadratic offset coefficients. At
increment eight the constant and linear coefficients combine two tables each, and the same
corrections still suffice. The support bounds justify using a finite simplex.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

def pay1 (i j k l : ℕ) : Form :=
  if i+j+k+l < 4 then
    match i,j,k,l with
    | 1,0,0,0 => [((4,8,12,16),6)]
    | 0,1,1,0 => [((4,8,12,16),5)]
    | 0,0,2,0 => [((0,8,12,16),4)]
    | _,_,_,_ => []
  else []

def pay2 (i j k l : ℕ) : Form :=
  if i+j+k+l < 4 then
    match i,j,k,l with
    | 0,0,0,0 => [((0,4,8,12),3)]
    | _,_,_,_ => []
  else []

lemma tiny1 : Tiny pay1 := by intro i j k l h;unfold pay1;rw [ite_eq_right (by omega)]
lemma tiny2 : Tiny pay2 := by intro i j k l h;unfold pay2;rw [ite_eq_right (by omega)]
lemma short01 : Short tab01 := by intro i j k l h;unfold tab01;rw [ite_eq_right (by omega)]
lemma short10 : Short tab10 := by intro i j k l h;unfold tab10;rw [ite_eq_right (by omega)]
lemma short11 : Short tab11 := by intro i j k l h;unfold tab11;rw [ite_eq_right (by omega)]
lemma short20 : Short tab20 := by intro i j k l h;unfold tab20;rw [ite_eq_right (by omega)]
lemma shortAdd {F H : States} (h : Short F) (g : Short H) : Short (combined F H) := by
  intro i j k l e
  rw [combined,h e,g e]
  rfl

lemma pass20 : simplex (accepted tab20 pay2) = true := by decide +kernel
lemma pass10 : simplex (accepted tab10 pay1) = true := by decide +kernel
lemma pass18 : simplex (accepted (combined tab10 tab11) pay1) = true := by decide +kernel
lemma pass08 : simplex (accepted (combined table tab01) correction) = true := by decide +kernel

end DebSokal.Four
