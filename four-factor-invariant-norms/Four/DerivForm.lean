module

public import Four.DerivEval
public import UI4.Certificates

@[expose] public section

open Finset UI4.Gram
namespace UI4.Deriv
noncomputable section

/-! The scalar certificate uses six ordinary vectors, followed by three centered lists.
The last three are orthogonal to the first six in the ordinary Gram matrix. -/
def gs : Sym := fun i j => if (i < 6) ↔ (j < 6) then sym 0 i j else []
def dBlocks : List Block :=
  [(6,2,combine (sym 1) (sym 2) 1),(6,0,combine (sym 1) (sym 2) (-1)),
   (6,0,combine gs (sym 1) (-1)),
   (9,0,combine (sym 3) (sym 4) 1),(9,0,combine (sym 3) (sym 4) (-1)),
   (9,2,combine gs (sym 3) (-1)),
   (3,0,combine (sym 5) (sym 6) 1),(3,0,combine (sym 5) (sym 6) (-1)),
   (3,0,combine (fun i j => gs (6+i) (6+j)) (sym 5) (-1))]
def dRows : List Row :=
  [(6,fun j => diff (sym 1 0 j) (gs 0 j)),
   (6,fun j => diff (sym 1 1 j) (gs 2 j)),
   (6,fun j => diff (sym 2 0 j) (gs 1 j)),
   (9,fun j => diff (sym 3 0 j) (gs 3 j ++ gs 6 j)),
   (9,fun j => diff (sym 3 1 j) (gs 4 j ++ gs 7 j)),
   (9,fun j => diff (sym 4 0 j) (gs 5 j ++ gs 8 j))]

def dd (m : Sym) (j i : ℕ) := diff (diff (m 0 i) (m 3 i)) (diff (m 0 (3+j)) (m 3 (3+j)))
def dz (m : Sym) (j i : ℕ) :=
  diff (m 0 (6+j)) (m 3 (6+j)) ++ diff (m 6 i) (m 6 (3+j))
def triplet (a b c : Form) := a ++ b ++ scale 2 c
def dZero := scale 4 (gs 0 0) ++
  diff (triplet (dd (sym 4) 0 0) (dd (sym 3) 1 2) (dd (sym 3) 2 1))
       (triplet (dd (sym 2) 0 0) (dd (sym 1) 1 2) (dd (sym 1) 2 1))
def dOne := triplet (dz (sym 4) 0 0) (dz (sym 3) 1 2) (dz (sym 3) 2 1)
def dTwo := diff (triplet (sym 4 6 6) (sym 3 6 7) (sym 3 6 8))
  (triplet (sym 6 0 0) (sym 5 0 1) (sym 5 0 2))
def dTarget (r s : ℤ) := scale 36 dZero ++ scale r dOne ++ scale s dTwo

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
lemma dCheck₀ : verify derivData[0]! dBlocks dRows (dTarget 36 36) = true := by decide +kernel
lemma dCheck₁ : verify derivData[1]! dBlocks dRows (dTarget 42 48) = true := by decide +kernel
lemma dCheck₂ : verify derivData[2]! dBlocks dRows (dTarget 48 64) = true := by decide +kernel
