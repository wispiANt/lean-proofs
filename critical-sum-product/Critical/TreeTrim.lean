module
public import Critical.Paid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Function
namespace Critical.Tree
variable {r k t : ℕ} {p : Fin r → ℝ} {P : Data r}

theorem trim_order {y : Cells r k} (h : Ordered y) (s : ℕ) (b : Fin r) {g : PointSet k → ℝ}
    (l : ∀ A, 0 ≤ g A) (u : ∀ A B, A ⊆ B → B.card = A.card+s → y b B ≤ g A)
    (e : ∀ A, g A = 0 ∨ ∃ B, A ⊆ B ∧ B.card = A.card+s ∧ g A = y b B) :
    Ordered (update y b g) := by
  constructor
  · intro i
    by_cases d : i = b
    · subst i
      rw [update_self]
      intro A B ab
      rcases e B with z|⟨X,bx,c,w⟩
      · exact z.le.trans (l A)
      obtain ⟨Y,a,f,v⟩ := exists_subsuperset_card_eq (ab.trans bx) (Nat.le_add_right A.card s)
        (by rw [c]; exact Nat.add_le_add_right (card_le_card ab) _)
      exact w.le.trans ((h.1 b f).trans (u A Y a v))
    rw [update_of_ne d]
    exact h.1 i
  intro i A x hx z xz hz
  by_cases d : i = b
  · subst i
    rw [update_self]
    rcases e A with a|⟨B,ab,c,w⟩
    · exact a.le.trans (l _)
    have m : (move x z A).card = A.card := move_card hx hz
    by_cases v : z ∈ B
    · exact w.le.trans (u _ B (insert_subset v ((erase_subset _ _).trans ab)) (by rw [c,m]))
    have m' : (move x z B).card = B.card := move_card (ab hx) v
    exact w.le.trans ((h.2 b B x (ab hx) z xz v).trans
      (u _ _ (insert_subset_insert z (erase_subset_erase _ ab)) (by rw [m',c,m])))
  rw [update_of_ne d]
  exact h.2 i A x hx z xz hz

structure Relaxed (p : Fin r → ℝ) (t m : ℕ) (P : Data r) : Prop where
  cube : P ∈ Set.Icc 0 1
  order : ∀ k, Ordered (P k)
  law : Consistent p P
  spareTest : ∀ k (A : Fin r → PointSet k), k - (univ.biUnion A).card < t →
    k+m ≤ (∑ i, (A i).card)+t → Cone p (fun i => P k i (A i))

theorem trim_relaxed {m : ℕ} (hp : Parameters p) (h : Relaxed p t m P) (k : ℕ) (b : Fin r) :
    ∃ y : Cells r k, y ∈ Set.Icc 0 1 ∧ Ordered y ∧ tests p t y ∧ y ≤ P k ∧
      (∀ i, avg (p i) (P k i) - avg (p i) (y i) ≤ window (m-1) k (1-p b)) ∧ ∀ i, i ≠ b → y i = P k i := by
  have c (i) (A) : P k i A ∈ Set.Icc (0 : ℝ) 1 := ⟨h.cube.1 k i A,h.cube.2 k i A⟩
  obtain ⟨g,hg,u,e⟩ := exists_trim (m-1) (P k b) (c b)
  let y := update (P k) b g
  have w (i) (A) : y i A ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases d : i = b
    · subst i; simpa [y] using hg A
    simpa [y,d] using c i A
  refine ⟨y,⟨fun i A => (w i A).1,fun i A => (w i A).2⟩,
    trim_order (h.order k) _ b (fun A => (hg A).1) u e,?_,?_,?_,by intro i d; simp [y,d]⟩
  · intro A a
    rcases e (A b) with z|⟨B,ab,d,v⟩
    · exact cone_zero (i := b) (by simp [y,z]) p
    let X := update A b B
    have sub : univ.biUnion A ⊆ univ.biUnion X := by
      intro x hx
      obtain ⟨i,hi,ix⟩ := mem_biUnion.mp hx
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      by_cases f : i = b
      · subst i; simpa [X] using ab ix
      simpa [X,f] using ix
    have s : k+m ≤ (∑ i, (X i).card)+t := by
      have m : (∑ i, (X i).card) + (A b).card = (∑ i, (A i).card) + B.card :=
        sum_replace A card b B
      have := hp.rows
      have := card_biUnion_le (s := univ) (t := A)
      omega
    have eq : (fun i => y i (A i)) = (fun i => P k i (X i)) := by
      funext i
      by_cases f : i = b
      · subst i; simpa [X,y] using v
      simp [X,y,f]
    rw [eq]
    exact h.spareTest k X (by have := card_le_card sub; omega) s
  · intro i A
    by_cases d : i = b
    · subst i
      simp only [y,update_self]
      rcases e A with z|⟨B,ab,_,v⟩
      · exact z.le.trans (c b A).1
      exact v.le.trans ((h.order k).1 b ab)
    simp [y,d]
  intro i
  by_cases d : i = b
  · subst i
    simp only [y,update_self]
    exact avg_loss (hp.omit b) (c b) ((h.order k).1 b) (fun A => (hg A).1) _ u
  simpa [y,d] using window_nonneg (hp.omit b) (m-1) k

theorem trim_one (hp : Parameters p) (h : Admissible p t P) (k : ℕ) (b : Fin r) :
    ∃ y : Cells r k, y ∈ Set.Icc 0 1 ∧ Ordered y ∧ tests p t y ∧ y ≤ P k ∧
      (∀ i, avg (p i) (P k i) - avg (p i) (y i) ≤ window (r-1) k (1-p b)) ∧ ∀ i, i ≠ b → y i = P k i :=
  trim_relaxed (m := r) hp ⟨h.cube,h.order,h.law,h.spareTest⟩ k b

theorem trim_level (hp : Parameters p) (h : Admissible p t P) (k : ℕ) (b : Fin r) :
    ∃ y : Cells r k, y ∈ Set.Icc 0 1 ∧ Ordered y ∧ tests p t y ∧ y ≤ P k ∧
      ∀ i, avg (p i) (P k i) - avg (p i) (y i) ≤ window (r-1) k (1-p b) := by
  obtain ⟨y,a,c,d,e,f,_⟩ := trim_one hp h k b
  exact ⟨y,a,c,d,e,f⟩
end Critical.Tree
