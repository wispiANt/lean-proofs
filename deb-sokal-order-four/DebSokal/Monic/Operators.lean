module

public import DebSokal.Monic.Invariant

/-!
# Why the parameter may fall by one

The normalized operator `U` adds a multiple of the shift to `T`. Moving two successive
updates with parameters `p` and `q` past a factor produces `d = q + 1 - p`. Its
nonnegativity is exactly what the initial corrections require.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen

def U (n : ℕ) (p : ℝ) (f : Vec) : Vec := T n f + (p-1) • S f

lemma liftU (a p : ℝ) (n : ℕ) (f : Vec) :
    U (n+1) p (A a f) = A a (U n p f) + (1+a) • S f := by
  rw [U,U,liftT,shift_A,A_add,A_mul,add_right_comm]

lemma liftUU (a p q : ℝ) (n : ℕ) (f : Vec) :
    U (n+2) q (U (n+1) p (A a f)) - U (n+1) p (A a f) =
      A a (U (n+1) q (U n p f) - U n p f) +
      (1+a) • ((q+1-p) • S (S f) + (2:ℝ) • S (U n p f)) := by
  funext k
  simp only [U,T,A,S,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ,
    Int.cast_sub,Int.cast_one]
  ring

theorem built (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : p ≤ q+1) :
    ∃ g h, Bundle (q+1-p) l.length (seed l) g h ∧ S g = U l.length p (seed l) ∧
      S (S h) = U (l.length+1) q (U l.length p (seed l)) - U l.length p (seed l) := by
  induction l with
  | nil =>
    refine ⟨_,_,start (sub_nonneg.mpr hd) hp hq,?_,?_⟩
    · funext k
      by_cases a : k=0
      · subst k;norm_num [seed,U,T,S,o]
      by_cases b : k-1=0
      · rw [show k=1 by omega];norm_num [seed,U,T,S,o]
      simp [seed,U,T,S,o,a,b]
    funext k
    by_cases a : k=0
    · subst k;norm_num [seed,U,T,S,o]
    by_cases b : k-1=0
    · rw [show k=1 by omega];norm_num [seed,U,T,S,o]
    by_cases c : k-1-1=0
    · rw [show k=2 by omega];norm_num [seed,U,T,S,o];ring
    simp only [List.length_nil,seed,U,T,S,o,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,ite_eq_right a,ite_eq_right b,ite_eq_right c,mul_zero,add_zero,sub_zero]
  | cons a l ih =>
    obtain ⟨g,h,e,u,v⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    refine ⟨_,_,e.next (hl a List.mem_cons_self),?_,?_⟩
    · simp only [seed,List.length_cons,G,shift_add,shift_A,shift_mul,u,liftU]
    simp only [seed,List.length_cons,H,shift_add,shift_A,shift_mul,v,u]
    exact (liftUU a p q _ _).symm


end DebSokal.Three.Gen
