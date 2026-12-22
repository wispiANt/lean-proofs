module

public import EH26.CellsRules

/-! Cylindrical decomposition in feature space. Projection keeps all
constant terms and every pairwise difference of height functions. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field Sweep.Scalar.Field.Uni
open scoped Classical

abbrev Row := Nat → R

def dot : Nat → Row → Row → R
  | 0, _, _ => 0
  | n+1, a, x => dot n a x + a n * x n

def height (n : Nat) (a : Row) : Row := fun i => -(a n)⁻¹ * a i

def compareRows (n : Nat) (a b : Row) : Row :=
  fun i => height n a i - height n b i

theorem dot_sub (n : Nat) (a b x : Row) :
    dot n (fun i => a i - b i) x = dot n a x - dot n b x := by
  induction n with
  | zero => rw [dot,dot,dot]; grind
  | succ n ih => rw [dot,dot,dot,ih]; grind

theorem dot_scale (n : Nat) (c : R) (a x : Row) :
    dot n (fun i => c * a i) x = c * dot n a x := by
  induction n with
  | zero => rw [dot,dot]; grind
  | succ n ih => rw [dot,dot,ih]; grind

theorem factor {n : Nat} {a : Row} (ha : a n ≠ 0) (x : Row) :
    dot (n+1) a x = a n * (x n - dot n (height n a) x) := by
  unfold height
  rw [dot,dot_scale]
  have h := R.mul_inv ha
  have : a n * (a n)⁻¹ * dot n a x = dot n a x := by rw [h]; grind
  grind

theorem sign_sub (a b c d : R) :
    sign (a-b) = sign (c-d) ↔ ((a < b ↔ c < d) ∧ (a = b ↔ c = d)) := by
  unfold sign
  repeat' split
  all_goals grind

theorem sign_times {x y : R} (c : R) (e : sign x = sign y) :
    sign (c*x) = sign (c*y) := by
  have h : sg (c*x) = sg (c*y) := by rw [sg_mul,sg_mul]; unfold sg; rw [e]
  unfold sg at h
  cases s : sign (c*x) <;> cases t : sign (c*y) <;> simp [s,t,Sign.val] at h <;> rfl

def project (n : Nat) (l : List Row) := l ++ pairs (compareRows n) l l

def Fixed (n : Nat) (l : List Row) (x y : Row) :=
  ∀ a ∈ l, sign (dot n a x) = sign (dot n a y)

theorem order {n l x y} (h : Fixed n (project n l) x y)
    {a b : Row} (ha : a ∈ l) (hb : b ∈ l) :
    dot n (height n a) x ≤ dot n (height n b) x →
      dot n (height n a) y ≤ dot n (height n b) y := by
  have e := h (compareRows n a b)
    (List.mem_append_right _ (pair_mem.mpr ⟨_,ha,_,hb,rfl⟩))
  unfold compareRows at e
  rw [dot_sub,dot_sub,sign_sub] at e
  grind

theorem lift_sign {n l x y} (h : Fixed n (project n l) x y)
    (v : ∀ a ∈ l, sign (x n - dot n (height n a) x) =
      sign (y n - dot n (height n a) y)) : Fixed (n+1) l x y := by
  intro a ha
  by_cases p : a n = 0
  · have e := h a (List.mem_append_left _ ha)
    rw [dot,dot,p]
    simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero] using e
  · rw [factor p,factor p]
    exact sign_times _ (v a ha)

end EH26.Cells
