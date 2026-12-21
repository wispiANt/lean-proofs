module

public import DebSokal.OrderThree.Invariant

/-!
# Building the three-row invariant from a root list

The operator `T` gives the part of the row update independent of the weight. Commuting one
and two updates past a linear factor identifies the shifted vectors in the invariant for
the coefficient vector `seed`.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

def T (n : ℕ) (f : Vec) : Vec := fun k => (k:ℝ)*f k + (n+2-(k:ℝ))*f (k-1)
def seed : List ℝ → Vec
  | [] => o
  | a::l => A a (seed l)

lemma liftT (a : ℝ) (n : ℕ) (f : Vec) :
    T (n+1) (A a f) = A a (T n f) + (1+a) • S f := by
  funext k
  simp only [T,A,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ,Int.cast_sub,Int.cast_one]
  ring

lemma liftTT (a : ℝ) (n : ℕ) (f : Vec) :
    T (n+2) (T (n+1) (A a f)) - T (n+1) (A a f) =
      A a (T (n+1) (T n f) - T n f) + (1+a) • (S (S f) + (2:ℝ) • S (T n f)) := by
  funext k
  simp only [T,A,S,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ,
    Int.cast_sub,Int.cast_one]
  ring

theorem built (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    ∃ g h, Bundle l.length (seed l) g h ∧ S g = T l.length (seed l) ∧
      S (S h) = T (l.length+1) (T l.length (seed l)) - T l.length (seed l) := by
  induction l with
  | nil =>
    refine ⟨o,o,start,?_,?_⟩
    · funext k
      by_cases a : k=0
      · subst k;norm_num [seed,T,S,o]
      by_cases b : k-1=0
      · rw [show k=1 by omega];norm_num [seed,T,S,o]
      simp [seed,T,S,o,a,b]
    funext k
    by_cases a : k=0
    · subst k;norm_num [seed,T,S,o]
    by_cases b : k-1=0
    · rw [show k=1 by omega];norm_num [seed,T,S,o]
    by_cases c : k-1-1=0
    · rw [show k=2 by omega];norm_num [seed,T,S,o]
    simp only [List.length_nil,seed,T,S,o,Pi.sub_apply,ite_eq_right a,ite_eq_right b,ite_eq_right c,mul_zero,add_zero,sub_zero]
  | cons a l ih =>
    obtain ⟨g,h,e,u,v⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    refine ⟨_,_,e.next (hl a List.mem_cons_self),?_,?_⟩
    · simp only [seed,List.length_cons,G,shift_add,shift_A,shift_mul,u,liftT]
    simp only [seed,List.length_cons,H,shift_add,shift_A,shift_mul,v,u]
    exact (liftTT a _ _).symm

end DebSokal.Three
