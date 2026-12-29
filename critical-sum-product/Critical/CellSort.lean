module
public import Critical.FaceTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {a b : Fin k} {A : PointSet k}

def side (a b : Fin k) (A : PointSet k) := a ∈ A ∧ b ∉ A
instance (a b : Fin k) (A : PointSet k) : Decidable (side a b A) := by unfold side; infer_instance

def turn (a b : Fin k) (A : PointSet k) :=
  if side a b A then move a b A else if side b a A then move b a A else A

def sortRow (a b : Fin k) (f : PointSet k → ℝ) (A : PointSet k) :=
  if side a b A then min (f A) (f (move a b A))
  else if side b a A then max (f A) (f (move b a A)) else f A

theorem side.reverse (h : side a b A) : side b a (move a b A) := by
  have u : a ≠ b := fun e => h.2 (e ▸ h.1)
  simp [side,move,u]

theorem side.neg (h : side a b A) : ¬side b a A := fun t => h.2 t.1

theorem turn_turn (a b : Fin k) : Function.Involutive (turn a b) := by
  intro A
  by_cases h : side a b A
  · simp only [turn,ite_eq_left h,ite_eq_right h.reverse.neg,ite_eq_left h.reverse,
      move_back h.1 h.2]
  by_cases u : side b a A
  · simp only [turn,ite_eq_right h,ite_eq_left u,ite_eq_left u.reverse,move_back u.1 u.2]
  simp [turn,h,u]

theorem pair_sum (a b : Fin k) (f : PointSet k → ℝ) :
    ∑ A, (f A+f (turn a b A)) = 2*∑ A, f A := by
  rw [sum_add_distrib,two_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective _ (turn_turn a b).bijective) f

theorem sort_eq (h : side a b A) (f : PointSet k → ℝ) :
    sortRow a b f A = min (f A) (f (move a b A)) ∧
    sortRow a b f (turn a b A) = max (f (move a b A)) (f A) ∧ turn a b A = move a b A := by
  simp only [sortRow,turn,ite_eq_left h,ite_eq_right h.reverse.neg,ite_eq_left h.reverse,
    move_back h.1 h.2,and_self]

theorem turn_card (a b : Fin k) (A : PointSet k) : (turn a b A).card = A.card := by
  have c {x y : Fin k} (h : side x y A) : (move x y A).card = A.card := by
    rw [move,card_insert_of_notMem (fun t => h.2 (mem_erase.mp t).2),card_erase_add_one h.1]
  unfold turn
  split_ifs with h g
  · exact c h
  · exact c g
  rfl

theorem sort_mass (a b : Fin k) (f : PointSet k → ℝ) (p : ℝ) :
    avg p (sortRow a b f) = avg p f := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  unfold avg
  rw [← pair_sum a b,← pair_sum a b]
  apply sum_congr rfl
  intro A _
  rw [atomMass,atomMass,turn_card,← mul_add,← mul_add]
  congr 1
  by_cases h : side a b A
  · obtain ⟨l,u,e⟩ := sort_eq h f
    rw [l,u,e,max_comm,min_add_max]
  by_cases g : side b a A
  · simp only [turn,sortRow,ite_eq_right h,ite_eq_left g,ite_eq_left g.reverse,move_back g.1 g.2]
    rw [min_comm,add_comm (max _ _),min_add_max]
  simp [sortRow,turn,h,g]

theorem sort_cut (a b : Fin k) (f : PointSet k → ℝ) (c : ℝ)
    (A : PointSet k) (w : c < sortRow a b f A) :
    A ∈ shift a b (univ.filter fun B => c < f B) := by
  have l (h : ¬side a b A) (t : c < f A) :
      A ∈ shift a b (univ.filter fun B => c < f B) :=
    step_stays (mem_filter.mpr ⟨mem_univ _,t⟩) fun s => h ⟨s.1,s.2.1⟩
  unfold sortRow at w
  split_ifs at w with h g
  · obtain ⟨u,v⟩ := lt_min_iff.mp w
    exact step_stays (mem_filter.mpr ⟨mem_univ _,u⟩) fun s =>
      s.2.2 (mem_filter.mpr ⟨mem_univ _,v⟩)
  · rcases lt_max_iff.mp w with t|t
    · exact l h t
    have q := moved_mem (G := univ.filter fun B => c < f B)
      (mem_filter.mpr ⟨mem_univ _,t⟩) g.reverse.1 g.reverse.2
    rwa [move_back g.1 g.2] at q
  exact l h w
end Critical.TwoRow
