module
public import Critical.Window
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Function
namespace Critical
variable {r k l t : ℕ} {p : Fin r → ℝ} {D : Fin r → Family (k+l)}

theorem exists_trim (s : ℕ) (f : PointSet k → ℝ) (h : ∀ A, f A ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : PointSet k → ℝ, (∀ A, g A ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ A B, A ⊆ B → B.card = A.card+s → f B ≤ g A) ∧
    ∀ A, g A = 0 ∨ ∃ B, A ⊆ B ∧ B.card = A.card+s ∧ g A = f B := by
  have e (A : PointSet k) : ∃ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ B, A ⊆ B → B.card = A.card+s → f B ≤ z) ∧
      (z = 0 ∨ ∃ B, A ⊆ B ∧ B.card = A.card+s ∧ z = f B) := by
    let T := univ.filter (fun B : PointSet k => A ⊆ B ∧ B.card = A.card+s)
    by_cases u : T.Nonempty
    · obtain ⟨B,b,m⟩ := exists_max_image T f u
      exact ⟨f B,h B,fun X x y => m X (mem_filter.mpr ⟨mem_univ _,x,y⟩),
        Or.inr ⟨B,(mem_filter.mp b).2.1,(mem_filter.mp b).2.2,rfl⟩⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun B x y =>
      (u ⟨B,mem_filter.mpr ⟨mem_univ _,x,y⟩⟩).elim,Or.inl rfl⟩
  choose g a b c using e
  exact ⟨g,a,b,c⟩

def sections (p : Fin r → ℝ) (D : Fin r → Family (k+l)) : Cells r k :=
  fun i A => sectionProb (p i) (D i) A

theorem sections_mem (hp : Parameters p) (D : Fin r → Family (k+l)) (i) (A : PointSet k) :
    sections p D i A ∈ Set.Icc (0 : ℝ) 1 := by unfold sections sectionProb; exact mass_mem (hp.omit i) _

theorem sections_avg (p : Fin r → ℝ) (D : Fin r → Family (k+l)) (i) :
    avg (p i) (sections (k := k) p D i) = μ (1-p i) (D i) := (mass_split (k := k) (l := l) (1-p i) (D i)).symm

theorem sections_down (hp : Parameters p) (hd : ∀ i, Downward (D i)) (i) :
    Antitone (sections (k := k) p D i) := by
  intro A B h
  unfold sections sectionProb
  apply mass_mono (hp.omit i)
  intro X g
  rw [mem_fiber] at g ⊢
  exact hd i _ g _ (union_subset_union (map_subset_map.mpr h) (Subset.refl _))

theorem trim_tests (hp : Parameters p) (hu : UnionBound (k+l-t) D) (hr : ∀ i, Right (D i))
    (ht : t ≤ k+l) (hl : r ≤ l) (b : Fin r) {g : PointSet k → ℝ}
    (e : ∀ A, g A = 0 ∨ ∃ B, A ⊆ B ∧ B.card = A.card+(r-1) ∧ g A = sections p D b B) :
    tests p t (update (sections p D) b g) := by
  intro A h
  rcases e (A b) with z|⟨B,ab,c,v⟩
  · exact cone_zero (i := b) (by simp [z]) p
  let X := update A b B
  have sub : univ.biUnion A ⊆ univ.biUnion X := by
    intro x hx
    obtain ⟨i,hi,ix⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    by_cases d : i = b
    · subst i; simpa [X] using ab ix
    simpa [X,d] using ix
  have w := card_le_card sub
  have s : k+r ≤ (∑ i, (X i).card) + t := by
    have m : (∑ i, (X i).card) + (A b).card = (∑ i, (A i).card) + B.card :=
      sum_replace A card b B
    have := hp.rows
    have := card_biUnion_le (s := univ) (t := A)
    omega
  have a := spare hp hu hr ht hl X (by omega) s
  have eq : (fun i => update (sections p D) b g i (A i)) = (fun i => sectionProb (p i) (D i) (X i)) := by
    funext i
    by_cases d : i = b
    · subst i; simpa [X,sections] using v
    simp [X,sections,d]
  rw [eq]
  exact a
end Critical
