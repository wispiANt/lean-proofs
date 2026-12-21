module

public import DebSokal.Certificate.Transitions

/-!
# A correction for the constant term

Only indices divisible by four contribute when the root list is empty. Split the surviving
signed forms into a residual and a correction for a sum of squares. Kernel computation
checks the ordered indices and nonnegative coefficients of both pieces, and the support
bounds extend the check to every state.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def live (w : W) : Bool :=
  w.1%4 == 0 && w.2.1%4 == 0 && w.2.2.1%4 == 0 && w.2.2.2%4 == 0

def admissible (t : Term) : Bool :=
  let (i,j,k,l) := t.1
  live t.1 && decide (i<j ∧ j<k ∧ k<l ∧ 0≤t.2)

def correction (i j k l : ℕ) : Form :=
  if i+j+k+l < 4 then
    match i,j,k,l with
    | 2,0,0,0 => [((8,12,16,20),6)]
    | 1,1,1,0 => [((8,12,16,20),5)]
    | 1,0,2,0 => [((4,12,16,20),4)]
    | 0,0,2,0 => [((4,8,12,16),82)]
    | 0,0,3,0 => [((4,8,12,20),36)]
    | 0,0,2,1 => [((4,8,12,16),24)]
    | _,_,_,_ => []
  else []

def times (w : ℤ) (f : Form) : Form := f.map (fun t => (t.1,w*t.2))

def residual (i j k l : ℕ) : Form :=
  norm ((table i j k l).filter (fun t => live t.1) ++
    times (-((j:ℤ)*l)) (correction i (j-1) k (l-1)) ++
    times ((k:ℤ)*(↑(k-1:ℕ))) (correction i j (k-2) l))

def passes (i j k l : ℕ) : Bool :=
  (correction i j k l).all admissible && (residual i j k l).all admissible

theorem all_pass : simplex passes = true := by decide +kernel

lemma correction_empty {i j k l : ℕ} (h : 4 ≤ i+j+k+l) : correction i j k l = [] := by
  unfold correction; rw [ite_eq_right (by omega)]

theorem corners (i j k l : ℕ) :
    (correction i j k l).all admissible = true ∧ (residual i j k l).all admissible = true := by
  by_cases h : i+j+k+l < 7
  · have u := at_simplex all_pass h; rwa [passes,Bool.and_eq_true] at u
  rw [correction_empty (by omega : 4 ≤ i+j+k+l),residual,
    table_empty (by omega : 7 ≤ i+j+k+l),
    correction_empty (by omega : 4 ≤ i+(j-1)+k+(l-1)),
    correction_empty (by omega : 4 ≤ i+j+(k-2)+l)]
  exact ⟨rfl,rfl⟩

end DebSokal.Four
