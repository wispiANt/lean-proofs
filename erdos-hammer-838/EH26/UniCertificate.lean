module

public import EH26.UniCount

/-! An executable verifier for algebraic witnesses. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R
open Tree

theorem Isolator.single {i : Isolator} (h : i.unique = true) {x y : R}
    (hx : i.accept x) (hy : i.accept y) : x = y := by
  obtain ⟨z,t⟩ := i.unique_iff.mp h
  exact ((t x).mp hx).trans ((t y).mp hy).symm

theorem Isolator.algebraic {i : Isolator} {x : R}
    (m : i.accept x) (u : i.unique = true) : Algebraic x := by
  obtain ⟨a,b,e⟩ := m
  refine ⟨_,?_,e⟩
  intro h
  obtain ⟨y,t,v⟩ := P.between b
  have m' : i.accept y := ⟨by grind,v,by rw [h]; rfl⟩
  have := Isolator.single u ⟨a,b,e⟩ m'
  grind

abbrev Certificate (k d : Nat) := Matrix Isolator k d
variable {k d : Nat}

theorem all_fin {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

end EH26.Sweep.Scalar.Field.Uni.R
