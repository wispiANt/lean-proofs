module

public import OddHulls.D.Bound

/-! Neighbours, corners and the hull of cells with integer coordinates, and their codes. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Real Set
open Chains (ang rad)
open Search
open scoped Pointwise

/-! ### Neighbours -/

def Cell.move (c : Cell) (x y z w : ℤ) : Cell := ⟨c.a + x, c.b + y, c.c + z, c.d + w, !c.up⟩

/-- The neighbours in cyclic order, in the directions `e₀, e₂, e₄, e₆, e₈` or `e₁, e₃, e₅, e₇, e₉`. -/
def nb (c : Cell) : Fin 5 → Cell
  | 0 => if c.up then c.move 0 1 0 0 else c.move 1 0 0 0
  | 1 => if c.up then c.move 0 0 0 1 else c.move 0 0 1 0
  | 2 => if c.up then c.move (-1) 0 0 0 else c.move (-1) 1 (-1) 1
  | 3 => if c.up then c.move 0 0 (-1) 0 else c.move 0 (-1) 0 0
  | 4 => if c.up then c.move 1 (-1) 1 (-1) else c.move 0 0 0 (-1)

/-- The type as a number. -/
def Cell.z (c : Cell) : ℤ := if c.up then 1 else 0

theorem E4 (h : ℤ) : E h 4 = -E h 0 + E h 1 - E h 2 + E h 3 := by
  have := pt_dir h 4
  simp only [pt, dir] at this
  rw [show ((4 : Fin 5).val : ℤ) = 4 by rfl] at this
  rw [← this]; push_cast; module

theorem pt_move (h : ℤ) (c : Cell) (x y z w : ℤ) : pt h (c.move x y z w) =
    pt h c + ((x : ℝ) • E h 0 + (y : ℝ) • E h 1 + (z : ℝ) • E h 2 + (w : ℝ) • E h 3) := by
  simp only [pt, Cell.move]; push_cast; module

theorem pt_nb (h : ℤ) (c : Cell) (i : Fin 5) : pt h (nb c i) = pt h c + E h (2 * i.val + c.z) := by
  have o0 := E_opp h 0; have o1 := E_opp h 1; have o2 := E_opp h 2; have o3 := E_opp h 3; have o4 := E_opp h 4
  have e4 := E4 h
  norm_num at o0 o1 o2 o3 o4
  cases hu : c.up <;> fin_cases i <;> simp only [nb, Cell.z, hu, ite_true, Bool.false_eq_true, ite_false, pt_move] <;> norm_num <;>
    first | (rw [o4, e4]; module) | (rw [e4]; module) | simp only [o0, o1, o2, o3]

theorem nb_z (c : Cell) (i : Fin 5) : (nb c i).up = !c.up := by
  fin_cases i <;> simp only [nb] <;> split <;> rfl

theorem nb_small {m : ℤ} {c : Cell} (hc : Small m c) (i : Fin 5) : Small (m + 1) (nb c i) := by
  simp only [Small, abs_le] at *
  fin_cases i <;> simp only [nb] <;> split <;> simp only [Cell.move] <;> omega

theorem nb_inj (c : Cell) : Function.Injective (nb c) := by
  intro i j
  cases hu : c.up <;> fin_cases i <;> fin_cases j <;> simp [nb, Cell.move, hu]

theorem code_eq {c : Cell} (hc : Small 31 c) {n : ℕ}
    (h : (n : ℤ) = c.a + 32 + 64 * (c.b + 32) + 4096 * (c.c + 32) + 262144 * (c.d + 32) + if c.up then 16777216 else 0) :
    code c = n := by have := code_int hc; omega

theorem code_up {c : Cell} (hc : Small 31 c) : Nat.ble 16777216 (code c) = c.up := by
  have h := code_int hc
  simp only [Small, abs_le] at hc
  cases hu : c.up
  · rw [hu] at h
    have : ¬ 16777216 ≤ code c := by simp at h; omega
    cases hb : Nat.ble 16777216 (code c)
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) this
  · rw [hu] at h
    exact Nat.ble_eq_true_of_le (by simp at h; omega)

theorem nbr_code {c : Cell} (hc : Small 30 c) (f : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ) :
    nbr (code c) f = f (code (nb c 0)) (code (nb c 1)) (code (nb c 2)) (code (nb c 3)) (code (nb c 4)) := by
  have h31 : Small 31 c := hc.mono (by norm_num)
  have h := code_int h31
  have hn := fun i => nb_small hc i
  have hb := hc
  simp only [Small, abs_le] at hb
  rw [nbr, code_up h31]
  cases hu : c.up <;> rw [hu] at h <;> simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
    refine congr (congr (congr (congr (congrArg f ?_) ?_) ?_) ?_) ?_ <;> symm <;> refine code_eq (hn _) ?_ <;>
    simp only [nb, hu, Cell.move, Nat.add_eq, Nat.sub_eq, Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false] <;> omega

/-! ### Corners -/

/-- The corner offsets `r e₁, r e₃, …` or `r e₀, r e₂, …`. Corners are stored as cells of the first type. -/
def Cell.shift (c : Cell) (x y z w : ℤ) : Cell := ⟨c.a + x, c.b + y, c.c + z, c.d + w, false⟩
def co5 (c : Cell) : Fin 5 → Cell
  | 0 => if c.up then c.shift 0 0 1 (-1) else c.shift 1 (-1) 1 0
  | 1 => if c.up then c.shift 0 1 (-1) 1 else c.shift (-1) 1 0 0
  | 2 => if c.up then c.shift 0 (-1) 1 0 else c.shift 0 0 (-1) 1
  | 3 => if c.up then c.shift (-1) 1 (-1) 0 else c.shift 0 (-1) 1 (-1)
  | 4 => if c.up then c.shift 1 (-1) 0 0 else c.shift 0 1 (-1) 0

theorem pt_shift (h : ℤ) (c : Cell) (x y z w : ℤ) : pt h (c.shift x y z w) =
    pt h c + ((x : ℝ) • E h 0 + (y : ℝ) • E h 1 + (z : ℝ) • E h 2 + (w : ℝ) • E h 3) := by
  simp only [pt, Cell.shift]; push_cast; module

theorem φE (h j : ℤ) : (φ - 1) • E h (j + 1) = E h (j + 2) + E h j - E h (j + 1) := by rw [E_rec]; module

theorem pt_co (h : ℤ) (c : Cell) (i : Fin 5) : pt h (co5 c i) = pt h c + (φ - 1) • E h (2 * i.val + 1 - c.z) := by
  have o0 := E_opp h 0; have o1 := E_opp h 1; have o2 := E_opp h 2; have o3 := E_opp h 3; have o4 := E_opp h 4
  have m0 := E_opp h (-1)
  have e4 := E4 h
  have f0 := φE h (-1); have f1 := φE h 0; have f2 := φE h 1; have f3 := φE h 2; have f4 := φE h 3; have f5 := φE h 4
  have f6 := φE h 5; have f7 := φE h 6; have f8 := φE h 7; have f9 := φE h 8
  have o5 := E_opp h 5
  norm_num at o0 o1 o2 o3 o4 o5 m0 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  have m1 : E h (-1) = -E h 4 := by rw [m0, neg_neg]
  cases hu : c.up <;> fin_cases i <;> simp only [co5, Cell.z, hu, ite_true, Bool.false_eq_true, ite_false, pt_shift] <;> norm_num <;>
    simp only [↓f0, ↓f1, ↓f2, ↓f3, ↓f4, ↓f5, ↓f6, ↓f7, ↓f8, ↓f9, o5, o0, o1, o2, o3, o4, m1, e4] <;> module

theorem co_small {m : ℤ} {c : Cell} (hc : Small m c) (i : Fin 5) : Small (m + 1) (co5 c i) := by
  simp only [Small, abs_le] at *
  fin_cases i <;> simp only [co5] <;> split <;> simp only [Cell.shift] <;> omega

theorem corners_code {c : Cell} (hc : Small 30 c) (f : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ) :
    corners (code c) f = f (code (co5 c 0)) (code (co5 c 1)) (code (co5 c 2)) (code (co5 c 3)) (code (co5 c 4)) := by
  have h31 : Small 31 c := hc.mono (by norm_num)
  have h := code_int h31
  have hn := fun i => co_small hc i
  have hb := hc
  simp only [Small, abs_le] at hb
  rw [corners, code_up h31]
  cases hu : c.up <;> rw [hu] at h <;> simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
    refine congr (congr (congr (congr (congrArg f ?_) ?_) ?_) ?_) ?_ <;> symm <;> refine code_eq (hn _) ?_ <;>
    simp only [co5, hu, Cell.shift, Nat.add_eq, Nat.sub_eq, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-! ### The hull of cells -/

theorem ang_five : ang 5 = t := by simp [ang, t]

theorem rad_five : rad 5 = φ - 1 := by
  have hφ := φ_sq
  have hb := φ_bd
  have : rad 5 = 1 / φ := by unfold rad φ; rw [ang_five]
  rw [this, div_eq_iff (by linarith)]; linear_combination -hφ

theorem E_eq (h j : ℤ) : E h j = unit (((h + j : ℤ) : ℝ) * ang 5) := by rw [ang_five]; rfl

/-- The tile of a cell. -/
def body (h : ℤ) (c : Cell) : Set Point := tile 5 (pt h c) (h + c.z)

theorem body_eq (h : ℤ) (c : Cell) : body h c = convexHull ℝ {q | ∃ j : ℤ, (j - c.z) % 2 = 1 ∧ q = pt h c + (φ - 1) • E h j} := by
  unfold body tile
  congr 1; ext q; constructor
  · rintro ⟨j, h1, rfl⟩
    exact ⟨j - h, by omega, by rw [rad_five, E_eq]; congr 5; ring⟩
  · rintro ⟨j, h1, rfl⟩
    exact ⟨h + j, by omega, by rw [rad_five, E_eq]⟩

/-- The hull of the tiles around the points of `K`. -/
def shape (h : ℤ) (X : Set Cell) : Set Point := convexHull ℝ (⋃ c ∈ X, body h c)

theorem shape_deca (h : ℤ) (X : Set Cell) : shape h X ⊆ convexHull ℝ (pt h '' X) + deca h := by
  refine convexHull_min (iUnion₂_subset fun c hc => ?_) ((convex_convexHull ℝ _).add (deca_basic h).2.1)
  rw [body_eq]
  refine convexHull_min ?_ ((convex_convexHull ℝ _).add (deca_basic h).2.1)
  rintro _ ⟨j, -, rfl⟩
  exact add_mem_add (subset_convexHull ℝ _ ⟨c, hc, rfl⟩) (deca_corner h j)

theorem E_mod10 (h j : ℤ) : E h j = E h (j % 10) := by
  rw [E_eq, E_eq, ang_five]
  have : ((h + j : ℤ) : ℝ) * t = ((h + j % 10 : ℤ) : ℝ) * t + ((j / 10 : ℤ) : ℝ) * (2 * π) := by
    have : (j : ℝ) = ((j % 10 : ℤ) : ℝ) + 10 * ((j / 10 : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv j 10).symm
    push_cast; rw [this]; unfold t; push_cast; ring
  rw [this, unit, unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem shape_corners (h : ℤ) (X : Set Cell) : shape h X ⊆ convexHull ℝ (pt h '' {p | ∃ c ∈ X, ∃ i, p = co5 c i}) := by
  refine convexHull_min (iUnion₂_subset fun c hc => ?_) (convex_convexHull ℝ _)
  rw [body_eq]
  refine convexHull_mono ?_
  rintro _ ⟨j, hj, rfl⟩
  have hz : c.z = 0 ∨ c.z = 1 := by unfold Cell.z; split <;> simp
  have hi : (((j + c.z - 1) % 10 / 2).toNat) < 5 := by omega
  refine ⟨co5 c ⟨_, hi⟩, ⟨c, hc, _, rfl⟩, ?_⟩
  rw [pt_co, E_mod10 h j, E_mod10 h (2 * _ + 1 - c.z)]
  congr 3
  simp only; omega

end OddHulls.D
