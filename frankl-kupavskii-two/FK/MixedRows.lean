module
public import FK.MixedBernstein

@[expose] public section
/-! Each row certifies three trapezoids with twelve Bernstein coefficients each.
The first two arguments give the rank and the witness distance. -/
noncomputable section
namespace FK.Mixed
open EMC.Spec

def delta (k : ℕ) := (((2*k-1).choose (k-1) : ℝ)-2)/((3*k-1).choose k : ℝ)
def lower (k d : ℕ) := (2*k-1).choose (k-1) - 2*(2*k-1-d).choose (k-1)

def checks (h a B D E z : ℝ) : Prop :=
  let F := z*29/20
  0 ≤ a ∧ 0 ≤ B ∧ 0 ≤ 4*h-2 ∧ (1+a)*(2*h*F) < h ∧
    region h a B E E 0 (D+E) 0 0 ∧
    region h a B E (z-D) (D+E) z 0 0 ∧
    region h a B (z-D) (F-D) z F 0 (F/2)

def row (k d : ℕ) (a : ℝ) : Prop :=
  checks (share k) a (normSq k a) (delta k) ((lower k d : ℝ)/((3*k-1).choose k : ℝ))
    (coordCap k - cap k)

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000


def dist (k : ℕ) := if k = 18 then 10 else (k+1)/2

macro "check_mix" : tactic => `(tactic| (
  unfold row
  norm_num [share, normSq,weight,signed,ratio,Nat.descFactorial,delta,lower,
    coordCap,cap,density,hmSize,Nat.choose_eq_factorial_div_factorial,max_def]
  norm_num [checks,region,cube,pol]))

theorem row7 : row 7 4 (161066/1000000) := by check_mix
theorem row8 : row 8 4 (155625/1000000) := by check_mix
theorem row9 : row 9 5 (151611/1000000) := by check_mix
theorem row10 : row 10 5 (148527/1000000) := by check_mix
theorem row11 : row 11 6 (146085/1000000) := by check_mix
theorem row12 : row 12 6 (144102/1000000) := by check_mix
theorem row13 : row 13 7 (142460/1000000) := by check_mix
theorem row14 : row 14 7 (141077/1000000) := by check_mix
theorem row15 : row 15 8 (139898/1000000) := by check_mix
theorem row16 : row 16 8 (138880/1000000) := by check_mix
theorem row17 : row 17 9 (137992/1000000) := by check_mix
theorem row18 : row 18 10 (137211/1000000) := by check_mix
theorem row19 : row 19 10 (136519/1000000) := by check_mix

theorem all_rows {k : ℕ} (hk : 7 ≤ k) (hk' : k ≤ 19) :
    ∃ a : ℝ, row k (dist k) a := by
  interval_cases k
  · exact ⟨_,row7⟩
  · exact ⟨_,row8⟩
  · exact ⟨_,row9⟩
  · exact ⟨_,row10⟩
  · exact ⟨_,row11⟩
  · exact ⟨_,row12⟩
  · exact ⟨_,row13⟩
  · exact ⟨_,row14⟩
  · exact ⟨_,row15⟩
  · exact ⟨_,row16⟩
  · exact ⟨_,row17⟩
  · exact ⟨_,row18⟩
  · exact ⟨_,row19⟩
end FK.Mixed
