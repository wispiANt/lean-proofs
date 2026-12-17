module

public import Target
public import Reflection

@[expose] public section

open scoped Classical

namespace GKWReflection

variable {d r : ℕ}

private theorem face_image (σ : Equiv.Perm (Fin d)) (e : Equiv.Perm (GKWPoint 2 d))
    (coord : ∀ x y i, e x (σ i) = e y (σ i) ↔ x i = y i)
    (S : Finset (Fin d)) (a : GKWPoint 2 d) :
    e '' {x | ∀ i, i ∉ S → x i = a i} =
      {x | ∀ j, j ∉ S.map σ.toEmbedding → x j = e a j} := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]
  have hm (i : Fin d) : σ i ∈ S.map σ.toEmbedding ↔ i ∈ S := by simp
  constructor
  · intro h j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact (coord x a i).mpr (h i (mt (hm i).mpr hj))
  · intro h i hi
    exact (coord x a i).mp (h (σ i) (mt (hm i).mp hi))

private theorem cube_image_of_coord (σ : Equiv.Perm (Fin d)) (e : Equiv.Perm (GKWPoint 2 d))
    (coord : ∀ x y i, e x (σ i) = e y (σ i) ↔ x i = y i)
    {F : Set (GKWPoint 2 d)} (h : gkwCube F r) : gkwCube (e '' F) r := by
  obtain ⟨S,a,hs,rfl⟩ := h
  exact ⟨S.map σ.toEmbedding,e a,by simpa using hs,face_image σ e coord S a⟩

theorem face_symmetry {B C : Set (GKWPoint 2 d)} (hB : gkwCube B r) (hC : gkwCube C r) :
    ∃ e : Equiv.Perm (GKWPoint 2 d), e '' B = C ∧
      ∀ F k, gkwCube F k ↔ gkwCube (e '' F) k := by
  obtain ⟨S,a,hs,rfl⟩ := hB
  obtain ⟨T,b,ht,rfl⟩ := hC
  let p : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simpa using hs.trans ht.symm)
  let σ := p.extendSubtype
  have map_eq : S.map σ.toEmbedding = T := by
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have mem : σ i ∈ S.map σ.toEmbedding ↔ i ∈ S := by simp
    rw [mem]
    exact ⟨p.extendSubtype_mem i, fun hi => Classical.byContradiction fun h => p.extendSubtype_not_mem i h hi⟩
  let f (j : Fin d) := Equiv.swap (a (σ.symm j)) (b j)
  let e : Equiv.Perm (GKWPoint 2 d) := {
    toFun x j := f j (x (σ.symm j))
    invFun y i := (f (σ i)).symm (y (σ i))
    left_inv x := by funext i; simp
    right_inv y := by funext j; simp }
  have coord : ∀ x y i, e x (σ i) = e y (σ i) ↔ x i = y i := by
    intro x y i
    change f (σ i) (x (σ.symm (σ i))) = f (σ i) (y (σ.symm (σ i))) ↔ _
    simp
  have ab : e a = b := by
    funext j
    exact Equiv.swap_apply_left _ _
  refine ⟨e,?_,fun F k => ⟨cube_image_of_coord σ e coord,?_⟩⟩
  · rw [face_image σ e coord S a,map_eq,ab]
  · intro hf
    have rev : ∀ x y j, e.symm x (σ.symm j) = e.symm y (σ.symm j) ↔ x j = y j := by
      intro x y j
      simpa using (coord (e.symm x) (e.symm y) (σ.symm j)).symm
    simpa [Set.image_image] using cube_image_of_coord σ.symm e.symm rev hf

theorem cube_symmetric (t : ℝ) {B C : Set (GKWPoint 2 d)}
    (hB : gkwCube B r) (hC : gkwCube C r) :
    Z (fun F => ∃ k ∈ ({0,1,2} : Set ℕ), gkwCube F k)
      (fun F => if gkwCube F 0 then t else 1) (Set.univ \ B) =
    Z (fun F => ∃ k ∈ ({0,1,2} : Set ℕ), gkwCube F k)
      (fun F => if gkwCube F 0 then t else 1) (Set.univ \ C) := by
  obtain ⟨e,he,hh⟩ := face_symmetry hB hC
  have diff : e '' (Set.univ \ B) = Set.univ \ C := by
    rw [Set.image_sdiff e.injective, he, Set.image_univ, e.surjective.range_eq]
  symm
  rw [← diff]
  apply Z_image
  · intro F
    simp only [hh F]
  · intro F _
    rw [← hh F 0]

end GKWReflection
