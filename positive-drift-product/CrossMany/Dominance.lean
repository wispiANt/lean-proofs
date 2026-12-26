module
public import CrossMany.Bad
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {m a : ℕ} {E : Family m} {X Y : PointSet m}

def dominates (a : ℕ) (Y X : PointSet m) : Prop :=
  ∀ s, 0 < s → s ≤ m → (X ∩ suffix m s).card + (a+1) ≤ (Y ∩ suffix m s).card + X.card

theorem dominance {X : PointSet m} (hr : Right E) (hd : Downward E)
    (hx : X ∈ E) (ha : a < X.card) (dom : dominates a Y X) : Y ∈ badSets E a := by
  classical
  by_cases high : a+1 < X.card
  · obtain ⟨x,xx,mx⟩ := exists_max_image X id (card_pos.mp (by omega))
    have c := card_erase_of_mem xx
    have d : dominates a Y (X.erase x) := by
      intro s hs sm
      have le := dom s hs sm
      have e : X.erase x ∩ suffix m s = (X ∩ suffix m s).erase x := by
        ext; simp
      rw [e]
      by_cases u : x ∈ suffix m s
      · rw [card_erase_of_mem (mem_inter.mpr ⟨xx,u⟩)]
        omega
      have z : X ∩ suffix m s = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨h1,h2⟩ := mem_inter.mp hy
        have v : y ≤ x := mx y h1
        simp only [mem_suffix] at u h2
        omega
      rw [z,erase_empty,card_empty]
      omega
    have sub : X.erase x \ Y ⊆ X \ Y := sdiff_subset_sdiff (erase_subset _ _) Subset.rfl
    have := card_le_card sub
    exact dominance (X := X.erase x) hr hd (hd X hx _ (erase_subset _ _)) (by omega) d
  have eq : X.card = a+1 := by omega
  by_cases sub : X ⊆ Y
  · exact mem_filter.mpr ⟨mem_univ _,X,hx,eq,sub⟩
  obtain ⟨x,hx',mx⟩ := exists_max_image (X \ Y) id (sdiff_nonempty.mpr sub)
  obtain ⟨xx,xy⟩ := mem_sdiff.mp hx'
  have ex : ∃ y ∈ Y, y ∉ X ∧ x < y := by
    by_contra! no
    let S := suffix m (m-x.val)
    have xS : x ∈ S := mem_suffix.mpr (by omega)
    have ss : Y ∩ S ⊂ X ∩ S := by
      constructor
      · intro y hy
        obtain ⟨u,v⟩ := mem_inter.mp hy
        refine mem_inter.mpr ⟨?_,v⟩
        by_contra out
        have le := no y u out
        have ge := mem_suffix.mp v
        have : x = y := by omega
        exact xy (this ▸ u)
      exact fun h => xy (mem_inter.mp (h (mem_inter.mpr ⟨xx,xS⟩))).1
    have u := card_lt_card ss
    unfold S at u
    have := dom (m-x.val) (by omega) (by omega)
    omega
  obtain ⟨y,yy,yx,lt⟩ := ex
  let Z := insert y (X.erase x)
  have c : Z.card = X.card := by
    unfold Z
    rw [card_insert_of_notMem (by simp [yx]),card_erase_of_mem xx]; omega
  have dz : dominates a Y Z := by
    intro s hs sm
    rw [c]
    by_cases v : x ∈ suffix m s
    · have u : y ∈ suffix m s := mem_suffix.mpr (by have := mem_suffix.mp v; omega)
      have z := shift_count xx v u
      rw [Unequal.shift,ite_eq_right yx] at z
      rw [show (Z ∩ suffix m s).card = _ from z]
      exact dom s hs sm
    have i : Z ∩ suffix m s ⊆ Y ∩ suffix m s := by
      intro w hw
      obtain ⟨u,l⟩ := mem_inter.mp hw
      refine mem_inter.mpr ⟨?_,l⟩
      rcases mem_insert.mp u with rfl|q
      · exact yy
      by_contra out
      have le : w ≤ x := mx w (mem_sdiff.mpr ⟨(mem_erase.mp q).2,out⟩)
      have := mem_suffix.mp l
      rw [mem_suffix] at v
      omega
    have := card_le_card i
    omega
  have sz : Z \ Y = (X \ Y).erase x := by
    ext w
    simp only [Z,mem_sdiff,mem_insert,mem_erase]
    grind
  have lt' : (Z \ Y).card < (X \ Y).card := by rw [sz]; exact card_erase_lt_of_mem hx'
  exact dominance hr hd (X := Z) (hr X hx x xx y lt yx) (by omega) dz
termination_by X.card + (X \ Y).card
decreasing_by
  · omega
  · unfold Z at *; omega
end CrossMany
