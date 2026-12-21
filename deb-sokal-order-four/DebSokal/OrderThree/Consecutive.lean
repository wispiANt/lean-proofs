module

public import DebSokal.OrderThree.Coefficients

/-!
# Three consecutive rows of the variable-weight family

Expand two row updates and cancel terms proportional to earlier rows. The remaining
determinant is the main term of the invariant plus the first weight times a nonnegative
auxiliary determinant.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles Peel Translate Translate.Root Finset
variable {s : ℕ → ℝ} {n : ℕ}

lemma evolve (s : ℕ → ℝ) (n : ℕ) :
    row s (n+1) = s n • row s n + T n (row s n) := by
  funext i
  simp only [T,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : 0 ≤ i
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases k with
    | zero =>
      rw [entry,entry,family,show row s n ((↑(0:ℕ):ℤ)-1)=0 by simp [row]]
      simp
    | succ k =>
      rw [entry,entry,Nat.cast_succ,add_sub_cancel_right,entry,Int.cast_add,
        Int.cast_natCast,Int.cast_one]
      rw [family]
      ring
  simp [row,h,show ¬1 ≤ i by omega]

lemma two_steps {f g h : Vec} (a : ℝ) (n : ℕ) (p : S g = T n f)
    (q : S (S h) = T (n+1) (T n f) - T n f) :
    T (n+1) (a • f + S g) = (a+1) • S g + a • S f + S (S h) := by
  rw [p,q]
  funext i
  simp only [T,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Nat.cast_succ]
  ring

lemma drop_terms (f g h : Vec) (a b : ℝ) :
    det f (a • f + S g) (b • (a • f + S g) + ((a+1) • S g + a • S f + S (S h))) =
      E f g h + a • extra f g := by
  funext i j k
  simp only [det,E,extra,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

theorem consecutive (hs : ∀ i, 0 < s i) (n : ℕ) :
    Strong n (det (row s n) (row s (n+1)) (row s (n+2))) := by
  obtain ⟨l,hl⟩ := roots hs n
  obtain ⟨g,h,b,u,v⟩ := built l hl.2.1.all
  rw [hl.1,coeff hl] at b u v
  have a : row s (n+1) = s n • row s n + S g := by rw [evolve,u]
  rw [evolve s (n+1),a,two_steps _ n u v,drop_terms]
  have t := hs n
  constructor
  · intro i j k e r
    exact add_nonneg (b.main.1 _ _ _ e r) (mul_nonneg t.le (b.aux _ _ _ e r))
  intro i j k z e r w
  exact add_pos_of_pos_of_nonneg (b.main.2 _ _ _ z e r w)
    (mul_nonneg t.le (b.aux _ _ _ e.le r.le))

end DebSokal.Three
