module
public import Critical.CellSort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {a b : Fin k} {A : PointSet k} {X : Cells r k}

def labelWeight (A : PointSet k) := (labelSum A : ℝ)+1
def rowPot (f : PointSet k → ℝ) := ∑ A, labelWeight A*f A
def tablePot (X : Cells r k) := ∑ i, rowPot (X i)

theorem label_pos (A : PointSet k) : 0 < labelWeight A := by unfold labelWeight; positivity

theorem sort_gain (h : a < b) (f : PointSet k → ℝ) :
    rowPot f ≤ rowPot (sortRow a b f) ∧
      (rowPot f = rowPot (sortRow a b f) → ∀ A, side a b A → f A ≤ f (move a b A)) := by
  let w := fun (g : PointSet k → ℝ) A => labelWeight A*g A+labelWeight (turn a b A)*g (turn a b A)
  have z (g) : ∑ A, w g A = 2*rowPot g := pair_sum a b (fun A => labelWeight A*g A)
  have l (A) (t : side a b A) : w f A ≤ w (sortRow a b f) A ∧
      (f (move a b A) < f A → w f A < w (sortRow a b f) A) := by
    have j : labelWeight A < labelWeight (move a b A) := by
      unfold labelWeight labelSum move
      rw [sum_insert (fun u => t.2 (mem_erase.mp u).2),← add_sum_erase A _ t.1]
      exact add_lt_add_left (by exact_mod_cast Nat.add_lt_add_right h _) _
    obtain ⟨u,v,e⟩ := sort_eq t f
    unfold w
    rw [u,v,e]
    rcases le_or_gt (f A) (f (move a b A)) with p|p
    · simp [min_eq_left p,max_eq_left p,p.not_gt]
    rw [min_eq_right p.le,max_eq_right p.le]
    have g := mul_pos (sub_pos.mpr j) (sub_pos.mpr p)
    constructor <;> intros <;> linarith
  have y (A) (_ : A ∈ univ) : w f A ≤ w (sortRow a b f) A := by
    by_cases t : side a b A
    · exact (l A t).1
    by_cases v : side b a A
    · have o : side a b (turn a b A) := by rw [turn,ite_eq_right t,ite_eq_left v]; exact v.reverse
      have u := (l _ o).1
      unfold w at *
      rw [turn_turn a b A] at u
      linarith only [u]
    simp [w,sortRow,turn,t,v]
  constructor
  · have e := sum_le_sum y
    rw [z,z] at e
    linarith
  intro e A t
  by_contra! v
  have q := sum_lt_sum y ⟨A,mem_univ _,(l A t).2 v⟩
  rw [z,z,e] at q
  exact lt_irrefl _ q

theorem tests_sort (h : tests p 1 X) (l : a < b) :
    tests p 1 (fun i => sortRow a b (X i)) := by
  intro A g c f
  by_contra! u
  let U := fun i => univ.filter fun B => normalMass (p i) (c i) < X i B
  have z : UnionBound (k-1) U := by
    intro B e
    have y := card_finset_fin_le (univ.biUnion B)
    by_contra! v
    exact u.not_ge (h B (by omega) c (fun i => (mem_filter.mp (e i)).2))
  have q := z.shift_all l A (fun i => sort_cut _ _ _ _ _ (f i))
  have j := a.isLt
  omega

theorem cube_sort (h : X ∈ Set.Icc 0 1) (a b : Fin k) :
    (fun i => sortRow a b (X i)) ∈ Set.Icc (0:Cells r k) 1 := by
  have w (i A) : sortRow a b (X i) A ∈ Set.Icc (0:ℝ) 1 := by
    have y (B) : X i B ∈ Set.Icc (0:ℝ) 1 := ⟨h.1 i B,h.2 i B⟩
    unfold sortRow
    split_ifs
    · rcases min_choice (X i A) (X i (move a b A)) with e|e <;> rw [e] <;> exact y _
    · rcases max_choice (X i A) (X i (move b a A)) with e|e <;> rw [e] <;> exact y _
    exact y _
  exact ⟨fun i A => (w i A).1,fun i A => (w i A).2⟩
end Critical.TwoRow
