module
public import Critical.Transition
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical.Tree
variable {r k t : ℕ} {p : Fin r → ℝ} {P : Data r}

theorem split_order (hp : Parameters p) (h : Admissible p t P) (i) (A : PointSet k) :
    P (k+1) i (withLast A) ≤ P k i A ∧ P k i A ≤ P (k+1) i (liftSet A) := by
  have a : P (k+1) i (withLast A) ≤ P (k+1) i (liftSet A) :=
    (h.order (k+1)).1 i (subset_insert _ _)
  rw [h.law k,combine]
  constructor <;> linarith [mul_le_mul_of_nonneg_left a (hp.valid i).1.le,
    mul_le_mul_of_nonneg_left a (hp.omit i).1.le]

theorem flat_step (hp : Parameters p) (h : Admissible p t P) (i)
    (e : P (k+1) i ∅ = P 0 i ∅) (g : ∀ A, P k i A = P 0 i ∅) :
    ∀ A, P (k+1) i A = P 0 i ∅ := by
  intro A
  obtain ⟨B,b⟩ := split_set A
  have l := (split_order hp h i B).2
  rw [g B] at l
  have d := le_antisymm (((h.order (k+1)).1 i (empty_subset (liftSet B))).trans e.le) l
  rcases b with rfl|rfl
  · exact d
  have u := g B
  rw [h.law k,combine,d] at u
  apply mul_left_cancel₀ (hp.omit i).1.ne'
  linarith

theorem flat (hp : Parameters p) (h : Admissible p t P) (i)
    (e : P 1 i ∅ = P 0 i ∅) (k) (A : PointSet k) : P k i A = P 0 i ∅ := by
  induction k with
  | zero => rw [show A = ∅ from Subsingleton.elim _ _]
  | succ k ih =>
    refine flat_step hp h i ?_ ih A
    by_cases z : k = 0
    · subst k; exact e
    let x : Fin k := ⟨0,by omega⟩
    have a := (h.order (k+1)).2 i (liftSet {x}) x.castSucc (by simp) (Fin.last k)
      (Fin.castSucc_lt_last x) (last_out _)
    rw [show move x.castSucc (Fin.last k) (liftSet {x}) = withLast ∅ by
      simp [move,withLast,liftSet]] at a
    have b := (split_order hp h i {x}).2.trans a
    have c := (split_order hp h i (∅ : PointSet k)).1
    rw [ih] at b c
    have f := ih ∅
    rw [h.law k,combine,le_antisymm c b,show liftSet (∅ : PointSet k) = ∅ by simp [liftSet]] at f
    apply mul_left_cancel₀ (hp.valid i).1.ne'
    linarith

theorem plateau_profile (hp : Parameters p) (h : Admissible p (t+1) P)
    (e : M p t = G p) (g : root P = G p) :
    ∃ c : Fin r → ℝ, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧
      ∀ k i A, P k i A = normalMass (p i) (c i) := by
  have b (i) : P 0 i ∅ ≤ P 1 i ∅ := by
    simpa [liftSet] using (split_order hp h i (∅ : PointSet 0)).2
  have a (i) : P 1 i ∅ = P 0 i ∅ := by
    have d := prod_gap (x := fun j => P 0 j ∅) (fun j => h.cube.1 _ _ _) b
      (fun j => h.cube.2 _ _ _) i
    change (P 1 i ∅ - P 0 i ∅)*root P ≤ (∏ j, P 1 j ∅)-root P at d
    rw [g] at d
    have l := (empty_bound hp h).trans_eq e
    apply le_antisymm _ (b i)
    apply le_of_mul_le_mul_right _ (G_pos p)
    linarith
  have w := full_bound hp h
  simp_rw [flat hp h _ (a _) 1] at w
  obtain ⟨c,u,v,y⟩ := (w.optimal hp (fun i => ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩)).2 g
  exact ⟨c,u,v,fun k i A => (flat hp h i (a i) k A).trans (y i)⟩

theorem no_finite (hp : Parameters p) (e : M p t = G p) (n : ℕ)
    (z : M p (t+1) = G p) : Mn p (t+1) n < G p := by
  refine ((Mn_le_M hp (t+1) n).trans_eq z).lt_of_ne fun a => ?_
  obtain ⟨P,h,b,m⟩ := (finite_iff hp (t+1) n).mp (a.trans z.symm)
  obtain ⟨c,_,_,f⟩ := plateau_profile hp h e (m.trans z)
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  have u := b i ∅
  rw [f] at u
  exact u.elim (Phi_mem _).1.ne' (Phi_mem _).2.ne
end Critical.Tree
