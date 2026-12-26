module

public import FourPSD.Entries
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Four.Cert

def ks : Fin 8 → Idx := ![0, 1, 2, 3, 32, 33, 34, 35]
def fs : Fin 8 → Idx := ![32, 33, 34, 35, 0, 1, 2, 3]
def bUAAAB : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) - (4 : ℤ) • e 3 (ks i) (ks j)

def bUAABA : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 1 (ks i) (ks j) - (4 : ℤ) • e 4 (ks i) (ks j)

def bUAABB : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (ks i) (ks j) - (4 : ℤ) • e 5 (ks i) (ks j)

def bUABBA : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (ks i) (ks j) + e 1 (ks i) (ks j) - (4 : ℤ) • e 6 (ks i) (ks j)

def bUABAB : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) - (4 : ℤ) • e 7 (ks i) (ks j)

def bUAABC : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (fs i) (fs j) - (4 : ℤ) • e 8 (ks i) (ks j)

def bUAABD : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 1 (fs i) (fs j) - (4 : ℤ) • e 9 (ks i) (ks j)

def bUABBC : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (fs i) (fs j) - (4 : ℤ) • e 10 (ks i) (ks j)

def bUABBD : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (ks i) (ks j) + e 1 (fs i) (fs j) - (4 : ℤ) • e 11 (ks i) (ks j)

def bUBABC : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 2 (ks i) (ks j) + e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (fs i) (fs j) - (4 : ℤ) • e 12 (ks i) (ks j)

def bUABCA : (Fin 8) → (Fin 8) → Expr :=
  fun i j => e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (fs i) (fs j) + e 1 (ks i) (ks j) - (4 : ℤ) • e 13 (ks i) (ks j)

def endA : Fin 3 → Idx := ![0, 35, 1]
def endB : Fin 3 → Idx := ![1, 34, 2]
def endC : Fin 3 → Idx := ![33, 2, 34]
def endD : Fin 3 → Idx := ![32, 3, 33]
def pAAAA : Fin 3 → Idx := ![7, 1, 4]
def bNAAAA : (Fin 3) → (Fin 3) → Expr :=
  fun i j => e 1 (endA i) (endA j) - e 0 (pAAAA i) (pAAAA j)

def pBBBB : Fin 3 → Idx := ![12, 13, 9]
def bNBBBB : (Fin 3) → (Fin 3) → Expr :=
  fun i j => e 2 (endB i) (endB j) - e 0 (pBBBB i) (pBBBB j)

def pAAAB : Fin 3 → Idx := ![7, 1, 4]
def qAAAB : Fin 3 → Idx := ![6, 0, 5]
def bNAAAB : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 3 (endA i) (endA j)) (fun i j => e 0 (pAAAB i) (qAAAB j)) (fun i j => e 3 (endB i) (endB j))

def pAABA : Fin 3 → Idx := ![7, 1, 4]
def qAABA : Fin 3 → Idx := ![2, 16, 8]
def bNAABA : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 4 (endA i) (endA j)) (fun i j => e 0 (pAABA i) (qAABA j)) (fun i j => e 4 (endA i) (endA j))

def pAABB : Fin 3 → Idx := ![7, 1, 4]
def qAABB : Fin 3 → Idx := ![12, 13, 9]
def bNAABB : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 5 (endA i) (endA j)) (fun i j => e 0 (pAABB i) (qAABB j)) (fun i j => e 5 (endB i) (endB j))

def pABBA : Fin 3 → Idx := ![2, 16, 8]
def bNABBA : (Fin 3) → (Fin 3) → Expr :=
  fun i j => e 6 (endA i) (endA j) - e 0 (pABBA i) (pABBA j)

def pABAB : Fin 3 → Idx := ![2, 16, 8]
def qABAB : Fin 3 → Idx := ![6, 0, 5]
def bNABAB : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 7 (endA i) (endA j)) (fun i j => e 0 (pABAB i) (qABAB j)) (fun i j => e 7 (endB i) (endB j))

def pAABC : Fin 3 → Idx := ![7, 1, 4]
def qAABC : Fin 3 → Idx := ![35, 14, 10]
def bNAABC : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 8 (endA i) (endA j)) (fun i j => e 0 (pAABC i) (qAABC j)) (fun i j => e 8 (endC i) (endC j))

def pAABD : Fin 3 → Idx := ![7, 1, 4]
def qAABD : Fin 3 → Idx := ![15, 17, 11]
def bNAABD : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 9 (endA i) (endA j)) (fun i j => e 0 (pAABD i) (qAABD j)) (fun i j => e 9 (endD i) (endD j))

def pABBC : Fin 3 → Idx := ![2, 16, 8]
def qABBC : Fin 3 → Idx := ![35, 14, 10]
def bNABBC : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 10 (endA i) (endA j)) (fun i j => e 0 (pABBC i) (qABBC j)) (fun i j => e 10 (endC i) (endC j))

def pABBD : Fin 3 → Idx := ![2, 16, 8]
def qABBD : Fin 3 → Idx := ![15, 17, 11]
def bNABBD : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 11 (endA i) (endA j)) (fun i j => e 0 (pABBD i) (qABBD j)) (fun i j => e 11 (endD i) (endD j))

def pBABC : Fin 3 → Idx := ![6, 0, 5]
def qBABC : Fin 3 → Idx := ![35, 14, 10]
def bNBABC : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 12 (endB i) (endB j)) (fun i j => e 0 (pBABC i) (qBABC j)) (fun i j => e 12 (endC i) (endC j))

def pABCA : Fin 3 → Idx := ![2, 16, 8]
def qABCA : Fin 3 → Idx := ![47, 49, 43]
def bNABCA : (Sum (Fin 3) (Fin 3)) → (Sum (Fin 3) (Fin 3)) → Expr :=
  blk (fun i j => e 13 (endA i) (endA j)) (fun i j => e 0 (pABCA i) (qABCA j)) (fun i j => e 13 (endA i) (endA j))

def dA : Fin 6 → Idx := ![0, 35, 1, 7, 2, 12]
def tA : Fin 6 → Idx := ![1, 0, 7, 4, 6, 5]
def bLA : (Fin 6) → (Fin 6) → Expr :=
  fun i j => (4 : ℤ) • e 0 (dA i) (tA j) - e 0 (tA i) (tA j)

def iA : Fin 4 → Idx := ![0, 35, 1, 2]
def jA : Fin 4 → Idx := ![1, 0, 7, 6]
def bM1A : (Sum (Fin 4) (Fin 4)) → (Sum (Fin 4) (Fin 4)) → Expr :=
  blk (fun i j => e 0 (iA i) (jA j)) (fun i j => e 0 (jA i) (jA j)) (fun i j => e 15 (iA i) (iA j))

def bM2A : (Sum (Fin 4) (Fin 4)) → (Sum (Fin 4) (Fin 4)) → Expr :=
  blk (fun i j => e 0 (jA i) (jA j)) (fun i j => e 15 (iA i) (iA j)) (fun i j => e 1 (iA i) (iA j))

def dB : Fin 12 → Idx := ![1, 34, 2, 35, 12, 0, 7, 3, 44, 33, 32, 39]
def tB : Fin 12 → Idx := ![2, 35, 12, 13, 9, 16, 8, 14, 10, 15, 17, 11]
def bLB : (Fin 12) → (Fin 12) → Expr :=
  fun i j => (4 : ℤ) • e 0 (dB i) (tB j) - e 0 (tB i) (tB j)

def iB : Fin 8 → Idx := ![1, 34, 2, 35, 0, 3, 33, 32]
def jB : Fin 8 → Idx := ![2, 35, 12, 13, 16, 14, 15, 17]
def bM1B : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 0 (iB i) (jB j)) (fun i j => e 0 (jB i) (jB j)) (fun i j => e 16 (iB i) (iB j))

def bM2B : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 0 (jB i) (jB j)) (fun i j => e 16 (iB i) (iB j)) (fun i j => e 2 (iB i) (iB j))

def bR : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 14 (ks i) (ks j)) (fun i j => e 0 (ks i) (ks j)) (fun i j => e 14 (fs i) (fs j))

def bRAAAB : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 3 (ks i) (ks j)) (fun i j => e 14 (ks i) (ks j)) (fun i j => e 12 (ks i) (ks j))

def bRAABA : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 4 (ks i) (ks j)) (fun i j => e 14 (ks i) (ks j)) (fun i j => e 12 (ks i) (ks j))

def bRAABC : (Sum (Fin 8) (Fin 8)) → (Sum (Fin 8) (Fin 8)) → Expr :=
  blk (fun i j => e 8 (ks i) (ks j)) (fun i j => e 0 (ks i) (ks j)) (fun i j => e 8 (fs i) (fs j))

def bF : (Fin 8) → (Fin 8) → Expr :=
  fun i j => (3708 : ℤ) • e 0 (ks i) (ks j) + (e 1 (ks i) (ks j) + e 2 (ks i) (ks j) + e 2 (fs i) (fs j) + e 1 (fs i) (fs j)) - (16 : ℤ) • (
    (1 : ℤ) • (e 1 (ks i) (ks j) + e 1 (fs i) (fs j)) +
    (1 : ℤ) • (e 2 (ks i) (ks j) + e 2 (fs i) (fs j)) +
    (12 : ℤ) • (e 3 (ks i) (ks j) + e 3 (fs i) (fs j)) +
    (12 : ℤ) • (e 4 (ks i) (ks j) + e 4 (fs i) (fs j)) +
    (6 : ℤ) • (e 5 (ks i) (ks j) + e 5 (fs i) (fs j)) +
    (6 : ℤ) • (e 6 (ks i) (ks j) + e 6 (fs i) (fs j)) +
    (6 : ℤ) • (e 7 (ks i) (ks j) + e 7 (fs i) (fs j)) +
    (16 : ℤ) • (e 8 (ks i) (ks j) + e 8 (fs i) (fs j)) +
    (8 : ℤ) • (e 9 (ks i) (ks j) + e 9 (fs i) (fs j)) +
    (8 : ℤ) • (e 10 (ks i) (ks j) + e 10 (fs i) (fs j)) +
    (4 : ℤ) • (e 11 (ks i) (ks j) + e 11 (fs i) (fs j)) +
    (24 : ℤ) • (e 12 (ks i) (ks j) + e 12 (fs i) (fs j)) +
    (12 : ℤ) • (e 13 (ks i) (ks j) + e 13 (fs i) (fs j)))

end Four.Cert
