module
public import KSUglobal
@[expose] public section
namespace Pin
open Finset KS KSRandom
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Net (V : Type) := V → V → Prop
def row (E : Net V) (i : V) : Net V := rev (dropCol (rev E) i)
def erase (E : Net V) (i : V) := row (dropCol E i) i
def mask (E : Net V) (A B : Finset V) : Net V := fun i j => E i j ∧ i ∉ A ∧ j ∉ B
def Y (E : Net V) := D (rev E)
def either (E : Net V) := D E ∪ Y E
def both (E : Net V) := D E ∩ Y E
open scoped Classical in
def free (E : Net V) := univ.filter fun i => i ∈ D (dropCol E i)
def wide (E : Net V) := free E ∪ Y E
theorem mem_free {E : Net V} {i : V} : i ∈ free E ↔ i ∈ D (dropCol E i) := by
  simp [free]
theorem mem_y {E : Net V} {i : V} : i ∈ Y E ↔ nu (dropCol E i) = nu E := by
  rw [Y,rev_free,hit_iff_increment]
  have := nu_dropCol E i
  omega
theorem mem_d {E : Net V} {i : V} : i ∈ D E ↔ nu (row E i) = nu E := by
  have h := mem_y (E := rev E) (i := i)
  rwa [row,nu_rev,← nu_rev E]
omit [Fintype V] [DecidableEq V] in
theorem comm (E : Net V) (i j : V) : row (dropCol E i) j = dropCol (row E j) i := by
  funext x y
  simp [row,rev,dropCol,and_right_comm]
theorem wide_rev (E : Net V) : wide (rev E) = wide E := by
  ext i
  simp only [wide,mem_union,mem_free,mem_d,mem_y]
  have e : nu (row (dropCol (rev E) i) i) = nu (row (dropCol E i) i) := by
    rw [comm E]
    exact nu_rev (dropCol (row E i) i)
  rw [e,nu_rev,← show nu (row E i) = nu (dropCol (rev E) i) from nu_rev _]
  have := nu_dropCol E i
  have a := nu_dropCol (row E i) i
  rw [← comm] at a
  have b := nu_dropCol (rev E) i
  rw [nu_rev,← show nu (row E i) = nu (dropCol (rev E) i) from nu_rev _] at b
  have d := nu_dropCol (rev (dropCol E i)) i
  rw [nu_rev,← show nu (row (dropCol E i) i) = _ from nu_rev _] at d
  have m : nu (row E i) = nu E → nu (row (dropCol E i) i) = nu (dropCol E i) :=
    fun h => mem_d.mp (D_delete_cols E (· ≠ i) (mem_d.mpr h))
  omega

def loss (E : Net V) (i : V) := (D (dropCol E i) \ D E).card + (Y E \ Y (dropCol E i)).card
def cost (E : Net V) (i : V) := loss E i + loss (rev E) i + 2
def pot (E : Net V) : ℝ := (D E).card - ((Y E).card:ℝ)
omit [DecidableEq V] in
theorem up (E : Net V) (i : V) : D E ⊆ D (dropCol E i) := D_delete_cols E _
omit [DecidableEq V] in
theorem down (E : Net V) (i : V) {j : V} (h : j ∈ D (row E i)) (ne : j ≠ i) :
    j ∈ D E := D_delete_rows E (· ≠ i) j h ne
theorem loss_le (E : Net V) (i : V) :
    (loss E i : ℝ) ≤ pot (dropCol E i) - pot E + 1 := by
  have a := card_sdiff_of_subset (up E i)
  have b := card_sdiff_add_card (Y E) (Y (dropCol E i))
  have sub : Y E ∪ Y (dropCol E i) ⊆ insert i (Y E) := by
    intro j hj
    rw [mem_insert]
    rcases mem_union.mp hj with h|h
    · exact .inr h
    exact or_iff_not_imp_left.mpr (down (rev E) i h)
  have q := (card_le_card sub).trans (card_insert_le _ _)
  have r := card_le_card (up E i)
  unfold loss pot
  rw [Nat.cast_add,a,Nat.cast_sub r]
  have b' : ((Y E \ Y (dropCol E i)).card:ℝ) + (Y (dropCol E i)).card ≤ (Y E).card + (1:ℝ) := by
    exact_mod_cast b.le.trans q
  linarith

theorem card_bound (E : Net V) (i : V) :
    (D (erase E i) \ D E).card + (D E \ D (erase E i)).card +
    ((Y (erase E i) \ Y E).card + (Y E \ Y (erase E i)).card) ≤ cost E i := by
  have aux (F : Net V) :
      (D (erase F i) \ D F).card + (D F \ D (erase F i)).card ≤
      (D (dropCol F i) \ D F).card + (D F \ D (row F i)).card + 1 := by
    have a : D (erase F i) \ D F ⊆ insert i (D (dropCol F i) \ D F) := by
      intro x hx
      obtain ⟨h,k⟩ := mem_sdiff.mp hx
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun e => mem_sdiff.mpr ⟨down _ _ h e,k⟩)
    have b : D (row F i) ⊆ D (erase F i) := by
      rw [erase,comm]
      exact up _ _
    have c := (card_le_card a).trans (card_insert_le _ _)
    have d := card_le_card (sdiff_subset_sdiff (Subset.refl (D F)) b)
    omega
  have a := aux E
  have b := aux (rev E)
  have eq : erase (rev E) i = rev (erase E i) := by unfold erase; rw [comm E]; rfl
  rw [eq] at b
  unfold cost loss Y
  unfold row at a b
  rw [show rev (rev E) = E from rfl] at b
  change _ ≤ _ + ((D (dropCol (rev E) i) \ D (rev E)).card +
    (D E \ D (rev (dropCol (rev E) i))).card) + 2
  omega

theorem wide_le (E : Net V) (i : V) :
    (wide E \ wide (erase E i)).card ≤ 2*cost E i := by
  have sub : wide E \ wide (erase E i) ⊆
      (D (dropCol E i) \ D (erase E i)) ∪ (Y E \ Y (erase E i)) := by
    intro j hj
    obtain ⟨h,ne⟩ := mem_sdiff.mp hj
    have left (F : Net V) (g : j ∈ free F) : j ∈ free (dropCol F i) := by
      rw [mem_free]
      have eq : dropCol (dropCol F i) j = dropCol (dropCol F j) i := by
        funext x y; simp [dropCol,and_right_comm]
      rw [eq]
      exact up _ _ (mem_free.mp g)
    have right (F : Net V) (g : j ∈ wide F) (h : j ∉ wide (row F i)) : j ∈ D F := by
      rw [← wide_rev] at g
      rw [row,wide_rev] at h
      exact (mem_union.mp g).resolve_left fun m => h (mem_union_left _ (left _ m))
    have d : j ∉ D (erase E i) := fun m => ne (mem_union_left _ (mem_free.mpr (up _ j m)))
    have y : j ∉ Y (erase E i) := fun m => ne (mem_union_right _ m)
    by_cases e : j ∈ free E
    · exact mem_union_left _ (mem_sdiff.mpr ⟨right (dropCol E i) (mem_union_left _ (left _ e)) ne,d⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left e,y⟩)
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_bound E i
  have t : D (dropCol E i) \ D (erase E i) ⊆
      (D (dropCol E i) \ D E) ∪ (D E \ D (erase E i)) := by
    intro j hj
    simp only [mem_sdiff,mem_union] at *
    tauto
  have d := (card_le_card t).trans (card_union_le _ _)
  unfold cost loss at *
  omega

def shift (E : Net V) (i : V) : ℝ :=
  6*(cost E i:ℝ) + (wide (erase E i)).card - (wide E).card

theorem shift_ge (E : Net V) (i : V) : 4*(cost E i:ℝ) ≤ shift E i := by
  have a := wide_le E i
  have b := card_sdiff_add_card (wide E) (wide (erase E i))
  have h : (wide E).card ≤ (wide E \ wide (erase E i)).card + (wide (erase E i)).card :=
    (card_le_card subset_union_left).trans b.ge
  have q : ((wide E).card:ℝ) ≤ 2*(cost E i:ℝ) + (wide (erase E i)).card := by
    exact_mod_cast h.trans (Nat.add_le_add_right a _)
  unfold shift
  linarith

def accum (E : Net V) := ∑ i, shift E i
theorem shift_nn (E : Net V) (i : V) : 0 ≤ shift E i :=
  le_trans (by positivity) (shift_ge E i)

end
end Pin
