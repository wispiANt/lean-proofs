module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- A padded outside row passes if its real labels can be completed to
an accepted row without changing the inside labels. -/
def paddingAccepts (D : Finset (Finset ℕ × Finset ℕ)) (real : Finset ℕ)
    (X Y : Finset ℕ) : Prop :=
  ∃ Z, (X, Z) ∈ D ∧ Z ⊆ real ∧ Y ∩ real ⊆ Z

/-- Right shifts on real inside labels preserve the existence of an
outside completion, with the same completion as before. -/
theorem padding_inside_shift (D : Finset (Finset ℕ × Finset ℕ)) (real V : Finset ℕ)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ X, ∀ y ∈ V, y ∉ X → x < y →
      (insert y (X.erase x), Y) ∈ D)
    {X Y : Finset ℕ} (h : paddingAccepts D real X Y)
    {x y : ℕ} (hx : x ∈ X) (hyV : y ∈ V) (hy : y ∉ X) (hxy : x < y) :
    paddingAccepts D real (insert y (X.erase x)) Y := by
  obtain ⟨Z, H, hr, hsub⟩ := h
  exact ⟨Z, hs X Z H x hx y hyV hy hxy, hr, hsub⟩

/-- Right shifts preserve padded acceptance when all dummy labels are
larger than the real labels. If the added real label was already in the
completion, the old completion still works. -/
theorem padding_outside_shift (D : Finset (Finset ℕ × Finset ℕ)) (real dummies : Finset ℕ)
    (horder : ∀ x ∈ real, ∀ y ∈ dummies, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ real, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    {X Y : Finset ℕ} (hY : Y ⊆ real ∪ dummies) (h : paddingAccepts D real X Y)
    {x y : ℕ} (hx : x ∈ Y) (hy : y ∉ Y) (hxy : x < y) :
    paddingAccepts D real X (insert y (Y.erase x)) := by
  obtain ⟨Z, H, hz, hsub⟩ := h
  by_cases hyr : y ∈ real
  · by_cases hyz : y ∈ Z
    · refine ⟨Z, H, hz, ?_⟩
      intro u hu
      obtain ⟨huY, hur⟩ := mem_inter.mp hu
      rcases mem_insert.mp huY with rfl | huY
      · exact hyz
      · exact hsub (mem_inter.mpr ⟨(mem_erase.mp huY).2, hur⟩)
    · have hxr : x ∈ real := by
        rcases mem_union.mp (hY hx) with hr | hd
        · exact hr
        · exact (not_lt_of_ge (horder y hyr x hd).le hxy).elim
      have hxz := hsub (mem_inter.mpr ⟨hx, hxr⟩)
      refine ⟨insert y (Z.erase x), hs X Z H x hxz y hyr hyz hxy,
        insert_subset hyr ((erase_subset _ _).trans hz), ?_⟩
      intro u hu
      obtain ⟨huY, hur⟩ := mem_inter.mp hu
      rcases mem_insert.mp huY with rfl | huY
      · exact mem_insert_self _ _
      · obtain ⟨hux, huY⟩ := mem_erase.mp huY
        exact mem_insert_of_mem (mem_erase.mpr ⟨hux, hsub (mem_inter.mpr ⟨huY, hur⟩)⟩)
  · refine ⟨Z, H, hz, ?_⟩
    intro u hu
    obtain ⟨huY, hur⟩ := mem_inter.mp hu
    rcases mem_insert.mp huY with rfl | huY
    · exact (hyr hur).elim
    · exact hsub (mem_inter.mpr ⟨(mem_erase.mp huY).2, hur⟩)

/-- Passing padded rows retain coverage after replacing the dummy-containing
row by an accepted real completion. The inside labels are kept verbatim. -/
theorem lift_padded_partition {ι : Type*} [Fintype ι]
    (D : Finset (Finset ℕ × Finset ℕ)) (V real : Finset ℕ)
    (X Y : ι → Finset ℕ) (h : ∀ i, paddingAccepts D real (X i) (Y i))
    (hV : V ⊆ univ.biUnion X) (hreal : real ⊆ univ.biUnion Y) :
    ∃ Z : ι → Finset ℕ,
      (∀ i, (X i, Z i) ∈ D) ∧ V ⊆ univ.biUnion X ∧ real ⊆ univ.biUnion Z := by
  classical
  choose Z hZ _ H using h
  refine ⟨Z, hZ, hV, ?_⟩
  intro z hz
  obtain ⟨i, hi, hzY⟩ := mem_biUnion.mp (hreal hz)
  exact mem_biUnion.mpr ⟨i, hi, H i (mem_inter.mpr ⟨hzY, hz⟩)⟩

end WindowRanks
