module

public import CubeReflection

@[expose] public section

open scoped Classical
open CubePartitions
noncomputable section
namespace GKWReflection

variable {d : ℕ}

theorem flip_injective (v : Vertex d) : Function.Injective (flip v) := by
  intro i j he
  by_contra hn
  exact rev_ne (v i) ((flip_eq v i).symm.trans
    ((congrFun he i).trans (flip_ne v hn)))

theorem edge_set (v : Vertex d) (i : Fin d) :
    cubeAt {i} v = {v, flip v i} := by
  ext x
  constructor
  · intro hx
    have same (j : Fin d) (hj : j ≠ i) : v j = x j :=
      (hx j (by simpa using hj)).symm
    by_cases he : v i = x i
    · left
      exact (funext fun j => if hj : j = i then hj.symm ▸ he else same j hj).symm
    · right
      exact (flip_back i he same).symm
  · rintro (rfl | hx)
    · exact center_mem
    · change x = flip v i at hx
      rw [hx]
      exact flip_mem_cube center_mem (by simp)

theorem edge_cube (v : Vertex d) (i : Fin d) :
    gkwCube {v, flip v i} 1 :=
  ⟨{i}, v, by simp, (edge_set v i).symm⟩

theorem edge_iff (B : Set (Vertex d)) (v : Vertex d) (hv : v ∈ B) :
    gkwCube B 1 ↔ ∃ i, B = {v, flip v i} := by
  constructor
  · rintro ⟨S,a,hs,rfl⟩
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    exact ⟨i,(recenter (S := {i}) (a := a) hv).trans (edge_set v i)⟩
  · rintro ⟨i,rfl⟩
    exact edge_cube v i

theorem square_set (v : Vertex d) (i j : Fin d) :
    cubeAt {i,j} v = {v, flip v i, flip v j, flip (flip v j) i} := by
  have decomp : cubeAt {i,j} v = cubeAt {i} v ∪ cubeAt {i} (flip v j) := by
    ext x
    constructor
    · intro hx
      by_cases he : x j = v j
      · left
        intro k hk
        by_cases h : k = j
        · exact h.symm ▸ he
        · exact hx k (by simpa [h] using hk)
      · right
        intro k hk
        by_cases h : k = j
        · rw [h, flip_eq, rev_eq_of_ne (Ne.symm he)]
        · rw [flip_ne _ h]
          exact hx k (by simpa [h] using hk)
    · rintro (hx | hx) k hk
      · exact hx k (by simp at hk; simpa using hk.1)
      · simp at hk
        exact (hx k (by simpa using hk.1)).trans (flip_ne _ hk.2)
  rw [decomp, edge_set, edge_set]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

theorem square_cube (v : Vertex d) (i j : Fin d) (h : i ≠ j) :
    gkwCube {v, flip v i, flip v j, flip (flip v j) i} 2 :=
  ⟨{i,j}, v, by simp [h], (square_set v i j).symm⟩

def holeZ (t : ℝ) (H : Set (Vertex d)) := cubeZ t (Set.univ \ H)

theorem holeZ_reflection (t : ℝ) (i : Fin d) (H : Set (Vertex d)) (b : Fin 2) :
    holeZ t H ^ 2 ≤ holeZ t (doubleSection i (Fin.rev b) H) * holeZ t (doubleSection i b H) := by
  have hc (a : Fin 2) : doubleSection i a (Set.univ \ H) =
      Set.univ \ doubleSection i a H := by
    ext x
    simp [doubleSection]
  have h := cube_reflection t i (Set.univ \ H)
  rw [hc,hc] at h
  fin_cases b
  · rw [mul_comm]
    exact h
  · exact h

theorem doubleSection_insert (i : Fin d) (b : Fin 2) (H : Set (Vertex d)) (v : Vertex d) :
    doubleSection i b (insert v H) =
      if v i = b then insert v (insert (flip v i) (doubleSection i b H))
      else doubleSection i b H := by
  ext x
  have he : Function.update x i b = v ↔ v i = b ∧ (x = v ∨ x = flip v i) := by
    constructor
    · rintro rfl
      refine ⟨by simp,?_⟩
      by_cases hx : x i = b
      · left
        rw [← hx, Function.update_eq_self]
      · right
        symm
        exact flip_back i (by simp [Ne.symm hx]) (fun j hj => by simp [hj])
    · rintro ⟨rfl,rfl | rfl⟩
      · exact Function.update_eq_self _ _
      · simp [CubePartitions.flip]
  split
  · rename_i hv
    simp only [doubleSection, Set.mem_ofPred_eq, Set.mem_insert_iff, he, hv, true_and, or_assoc]
  · rename_i hv
    simp only [doubleSection, Set.mem_ofPred_eq, Set.mem_insert_iff, he, hv, false_and, false_or]

theorem doubleSection_empty (i : Fin d) (b : Fin 2) :
    doubleSection i b (∅ : Set (Vertex d)) = ∅ := by
  ext x
  simp [doubleSection]

theorem doubleSection_singleton (i : Fin d) (b : Fin 2) (v : Vertex d) :
    doubleSection i b {v} = if v i = b then {v, flip v i} else ∅ := by
  have hh := doubleSection_insert i b ∅ v
  rw [doubleSection_empty] at hh
  simpa using hh

theorem holeZ_singleton_sq_le (t : ℝ) (v : Vertex d) (i : Fin d) :
    holeZ t {v} ^ 2 ≤ holeZ t (∅ : Set (Vertex d)) * holeZ t {v, flip v i} := by
  have h := holeZ_reflection t i {v} (v i)
  rw [doubleSection_singleton, doubleSection_singleton, ite_eq_right (rev_ne (v i)).symm,
    ite_eq_left rfl] at h
  exact h

theorem holeZ_three_sq_le (t : ℝ) (v : Vertex d) (i j : Fin d) (h : i ≠ j) :
    holeZ t {v, flip v i, flip v j} ^ 2 ≤
      holeZ t {v, flip v i} * holeZ t {v, flip v i, flip v j, flip (flip v j) i} := by
  have hh := holeZ_reflection t i {v, flip v i, flip v j} (v i)
  have hswap : ({flip v i, v} : Set (Vertex d)) = {v, flip v i} := Set.pair_comm _ _
  have back : flip (flip v i) i = v := flip_involutive i v
  have emp (x : Vertex d) : insert x ∅ = ({x} : Set (Vertex d)) := by simp
  simp only [doubleSection_insert, doubleSection_singleton, flip_eq, flip_ne _ h,
    ite_eq_right (rev_ne (v i)).symm, ite_eq_right (rev_ne (v i)),
    back, emp, hswap] at hh
  exact hh

end GKWReflection
