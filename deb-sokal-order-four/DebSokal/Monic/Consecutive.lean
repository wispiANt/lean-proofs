module

public import DebSokal.Monic.Minors
public import DebSokal.Monic.Operators

/-!
# Consecutive triples for the normalized family

Clear the positive normalization factors from two row updates. Row cancellation leaves the
main determinant and a nonnegative multiple of the auxiliary determinant. Undoing the
scalings gives the local property.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel Translate Translate.Root Finset
variable {s : Data} {n : ℕ}

lemma evolve (s : Data) (n : ℕ) :
    s.p n • row s (n+1) = s.a n • row s n + U n (s.p n) (row s n) := by
  funext i
  simp only [U,S,T,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have nz := (s.hp n).ne'
  by_cases h : 0 ≤ i
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases k with
    | zero =>
      rw [entry,entry,family,show row s n ((↑(0:ℕ):ℤ)-1)=0 by simp [row]]
      rw [mul_inv_cancel_left₀ nz]
      simp
    | succ k =>
      rw [entry,entry,Nat.cast_succ,add_sub_cancel_right,entry,Int.cast_add,
        Int.cast_natCast,Int.cast_one]
      rw [family,mul_inv_cancel_left₀ nz]
      ring
  simp [row,h,show ¬1 ≤ i by omega]

lemma homogeneous (n : ℕ) (p a : ℝ) (f : Vec) :
    U n p (a • f) = a • U n p f := by
  funext i
  simp only [U,T,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma two_steps {f g h : Vec} (a : ℝ) (n : ℕ) {x y : ℝ} (p : S g = U n x f)
    (q : S (S h) = U (n+1) y (U n x f) - U n x f) :
    U (n+1) y (a • f + S g) = (a+1) • S g + (a*(y+1-x)) • S f + S (S h) := by
  rw [p,q]
  funext i
  simp only [U,T,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Nat.cast_succ]
  ring

lemma drop_terms (f g h : Vec) (a b d : ℝ) :
    det f (a • f + S g) (b • (a • f + S g) + ((a+1) • S g + d • S f + S (S h))) =
      E f g h + d • extra f g := by
  funext i j k
  simp only [det,E,extra,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

lemma undo {n : ℕ} {f g h : Vec} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (w : Strong n (det f (p • g) (p • q • h))) : Strong n (det f g h) := by
  have e : det f (p • g) (p • q • h) = (p*p*q) • det f g h := by
    funext i j k
    simp only [det,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e] at w
  constructor
  · intro i j k x y
    exact nonneg_of_mul_nonneg_right (w.1 i j k x y) (by positivity : 0 < p*p*q)
  intro i j k z x y r
  exact pos_of_mul_pos_right (w.2 i j k z x y r) (by positivity : 0 ≤ p*p*q)

theorem consecutive (s : Data) : Local s := by
  intro n
  obtain ⟨l,hl⟩ := roots s n
  obtain ⟨g,h,b,u,v⟩ := built l hl.2.1.all (s.hp n) (s.hp (n+1)) (s.step n)
  rw [hl.1,coeff hl] at b u v
  apply undo (s.hp n) (s.hp (n+1))
  have a : s.p n • row s (n+1) = s.a n • row s n + S g := by rw [evolve,u]
  rw [evolve s (n+1),smul_add,smul_comm (s.p n) (s.a (n+1)),← homogeneous,a,
    two_steps _ n u v,drop_terms]
  have t := mul_nonneg (s.ha n).le (sub_nonneg.mpr (s.step n))
  constructor
  · intro i j k e r
    exact add_nonneg (b.main.1 _ _ _ e r) (mul_nonneg t (b.aux _ _ _ e r))
  intro i j k z e r w
  exact add_pos_of_pos_of_nonneg (b.main.2 _ _ _ z e r w)
    (mul_nonneg t (b.aux _ _ _ e.le r.le))

end DebSokal.Three.Gen
