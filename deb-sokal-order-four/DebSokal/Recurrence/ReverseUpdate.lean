module

public import DebSokal.Recurrence.Weights

/-!
# Interior update for reversed coefficients

Express column `j + 1` of the next reversed row using columns `j` and `j + 1` of the
present row. The identity also covers the diagonal and the zero region.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

lemma source_update (s : ℝ) (n j : ℕ) :
    let A := original s 0
    A (n+1) (j+1) = (weight s n+(j+1:ℝ))*A n (j+1) + ((n:ℝ)+1-j)*A n j := by
  dsimp only
  obtain h|h|h := lt_trichotomy n j
  · simp only [(original_lower s 0).2 (n+1) (j+1) (by omega),
      (original_lower s 0).2 n (j+1) (by omega),(original_lower s 0).2 n j h,mul_zero,add_zero]
  · subst j
    simp [original,row,a_first]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n by omega)
  rw [original,original,original,ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  simp only [row,Nat.zero_add,show n+1-(j+1)=m+1 by omega,show n-j=m+1 by omega,
    show n-(j+1)=m by omega,a.eq_3 s n m,weight]
  rw [hm,Nat.cast_add,Nat.cast_succ]
  ring

end DebSokal.Peel
