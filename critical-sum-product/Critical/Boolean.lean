module
public import Critical.Density
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical.Tree
variable {r k t : ℕ} {p : Fin r → ℝ} {P : Data r}

def Binary (P : Data r) (k : ℕ) : Prop := ∀ i A, P k i A = 0 ∨ P k i A = 1

theorem all_last (hr : 2 ≤ r) (A : Fin r → PointSet k) :
    univ.biUnion (fun i => withLast (A i)) = withLast (univ.biUnion A) := by
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  ext x
  cases x using Fin.lastCases with
  | last => simp [withLast]
  | cast i => simp [withLast,Fin.castSucc_ne_last]

theorem last_card (A : PointSet k) : (withLast A).card = A.card+1 := by
  rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map]

theorem last_one (hp : Parameters p) (h : Admissible p t P) (i) (A : PointSet k)
    (e : P k i A = 1) : P (k+1) i (withLast A) = 1 := by
  apply le_antisymm (h.cube.2 _ _ _)
  change 1 ≤ P (k+1) i (withLast A)
  rw [h.law k,combine] at e
  apply le_of_mul_le_mul_left _ (hp.omit i).1
  linarith only [e,mul_le_mul_of_nonneg_left (show P (k+1) i (liftSet A) ≤ 1 from h.cube.2 _ _ _)
    (hp.valid i).1.le]

theorem no_cover {k : ℕ} (hp : Parameters p) (h : Admissible p t P) (A : Fin r → PointSet k)
    (u : k-(univ.biUnion A).card < t) (e : ∀ i, P k i (A i) = 1) : False := by
  by_cases z : k+r ≤ (∑ i, (A i).card)+t
  · have a := h.spareTest k A u z (fun _ => 1) (fun i => by dsimp only; rw [e]; exact (Phi_mem _).2)
    have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by have := hp.rows; omega)
    exact hr.not_ge (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using a)
  let B := fun i => withLast (A i)
  have g : k+1-(univ.biUnion B).card < t := by
    unfold B
    rw [all_last hp.rows,last_card]; omega
  exact no_cover hp h B g (fun i => last_one hp h i _ (e i))
termination_by k+r-((∑ i, (A i).card)+t)
decreasing_by
  simp only [last_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have := hp.rows
  omega

def winners (P : Data r) (k : ℕ) (i : Fin r) : Family k :=
  univ.filter fun A => P k i A = 1

@[simp] theorem winners_mem (P : Data r) (i) (A : PointSet k) :
    A ∈ winners P k i ↔ P k i A = 1 := by simp [winners]

theorem winners_valid (hp : Parameters p) (h : Admissible p t P) (k : ℕ) :
    Canonical t (winners P k) := by
  refine ⟨?_,?_,?_⟩
  · intro X hx
    rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp,card_compl,Fintype.card_fin]
    exact le_of_not_gt fun u => no_cover hp h _ u (fun i => (winners_mem P i _).mp (mem_dual.mp (hx i)))
  · intro i A a B b
    rw [winners_mem] at a ⊢
    exact le_antisymm (h.cube.2 _ _ _) (a.ge.trans ((h.order k).1 i b))
  intro i A a x g y xy z
  rw [winners_mem] at a ⊢
  exact le_antisymm (h.cube.2 _ _ _) (a.ge.trans ((h.order k).2 i A x g y xy z))

theorem binary_indicator (b : Binary P k) : P k = indicator (winners P k) := by
  funext i A
  rcases b i A with z|z <;> simp [indicator,z]

theorem binary_score (h : Consistent p P) (b : Binary P k) :
    score p (fun i => dual (winners P k i)) = root P := by
  apply prod_congr rfl
  intro i _
  rw [← mass_dual,dual_dual,indicator_base h (binary_indicator b)]
end Critical.Tree
