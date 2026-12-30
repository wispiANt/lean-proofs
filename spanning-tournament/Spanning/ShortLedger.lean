module

public import Init

@[expose] public section
namespace Spanning.Short

/-- Upper bounds for the sum of the largest one, two, three and four
prescriptions, their total, and the total if none exceeds one. -/
def row : Nat → Nat → List Nat
  | 9, 24 => [0, 1, 2, 2, 2, 2, 2]
  | 9, 23 => [0, 2, 3, 3, 3, 3, 3]
  | 9, 22 => [0, 2, 4, 4, 4, 4, 4]
  | 9, 21 => [0, 3, 4, 5, 5, 5, 5]
  | 9, 20 => [0, 3, 5, 5, 6, 6, 6]
  | 9, 19 => [0, 3, 5, 6, 6, 7, 7]
  | 9, 18 => [0, 3, 6, 6, 7, 8, 8]
  | 10, 24 => [0, 2, 3, 4, 4, 4, 2]
  | 10, 23 => [0, 2, 4, 4, 4, 4, 4]
  | 10, 22 => [0, 3, 4, 5, 5, 5, 5]
  | 10, 21 => [0, 3, 5, 6, 7, 8, 6]
  | 10, 20 => [0, 3, 6, 8, 9, 10, 8]
  | 11, 24 => [0, 2, 3, 4, 4, 4, 2]
  | 11, 23 => [0, 2, 4, 5, 5, 6, 4]
  | 11, 22 => [0, 3, 5, 6, 7, 8, 6]
  | 12, 24 => [0, 2, 4, 6, 8, 8, 2]
  | _, _ => [0,0,0,0,0,0,0]

def cap (d k l : Nat) := ((row d k)[min l 5]?).getD 0
def weak (d k : Nat) := ((row d k)[6]?).getD 0
def conflictsMax (d k r : Nat) := (2*d - (if r = 0 then 0 else 2))*(d-1)/(2*k+d-1)
def rest (d k r l : Nat) :=
  min (cap d k (l+1)-r) (min (r*l) (if r = 1 then weak d k - 1 else cap d k (l+1)))

def testR (d k r : Nat) : Bool :=
  let c := conflictsMax d k r
  decide (r ≤ cap d k 1) == false ||
    (decide (c ≤ 4 ∧ (c = 4 → r = 0) ∧ 2*(r-2)+c+5 ≤ d ∧
      d+(r-2)+c+4 ≤ k ∧ rest d k r 10 + 2 ≤ weak d (k-1)) &&
    (List.range 11).all fun l =>
      let q := cap d (k-1) l
      decide (rest d k r l + min l c ≤ q ∧ (c = 4 → 2*min l c ≤ q)) &&
      (List.range 4).all fun j =>
        decide (c ≥ 3 → j ≤ l → 1 ≤ j → rest d k r (l-j)+j+1 ≤ q))

def test (d k : Nat) : Bool :=
  decide (cap d k 1 ≤ 3) && (List.range 4).all (testR d k)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
private theorem t9_19 : test 9 19 = true := by decide +kernel
private theorem t9_20 : test 9 20 = true := by decide +kernel
private theorem t9_21 : test 9 21 = true := by decide +kernel
private theorem t9_22 : test 9 22 = true := by decide +kernel
private theorem t9_23 : test 9 23 = true := by decide +kernel
private theorem t9_24 : test 9 24 = true := by decide +kernel
private theorem t9_25 : test 9 25 = true := by decide +kernel
private theorem t10_21 : test 10 21 = true := by decide +kernel
private theorem t10_22 : test 10 22 = true := by decide +kernel
private theorem t10_23 : test 10 23 = true := by decide +kernel
private theorem t10_24 : test 10 24 = true := by decide +kernel
private theorem t10_25 : test 10 25 = true := by decide +kernel
private theorem t11_23 : test 11 23 = true := by decide +kernel
private theorem t11_24 : test 11 24 = true := by decide +kernel
private theorem t11_25 : test 11 25 = true := by decide +kernel
private theorem t12_25 : test 12 25 = true := by decide +kernel
theorem checked {d k : Nat} (lo : 9 ≤ d) (hi : d ≤ 12) (a : 2*d < k) (b : k ≤ 25) :
    test d k = true := by
  have cases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have p : k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 := by omega
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact t9_19
    exact t9_20
    exact t9_21
    exact t9_22
    exact t9_23
    exact t9_24
    exact t9_25
  · have p : k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 := by omega
    rcases p with rfl|rfl|rfl|rfl|rfl
    exact t10_21
    exact t10_22
    exact t10_23
    exact t10_24
    exact t10_25
  · have p : k=23 ∨ k=24 ∨ k=25 := by omega
    rcases p with rfl|rfl|rfl
    exact t11_23
    exact t11_24
    exact t11_25
  · have p : k=25 := by omega
    rcases p with rfl
    exact t12_25
end Spanning.Short
