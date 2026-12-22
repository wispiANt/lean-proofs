module

public import EH26.EnumInterpolate

/-! Deciding whether a real algebraic generator has the proposed degree. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

def options (p : Z) (c : Int) := divisors (eval p c)
def short (i : Isolator) := i.coeff.length - 1

def ok (i : Isolator) (p : Z) :=
  p.all (fun a => decide (a = 0)) || decide (Sign.ofInt (i.query4 p) ≠ .zero)

def valid (i : Isolator) (c : Int) :=
  i.unique && ((List.range (short i)).all fun j => decide (eval i.coeff (c+j) ≠ 0)) &&
    (interpolate (options i.coeff) c (short i)).all (ok i)

theorem ok_iff {i : Isolator} {x : R} (u : i.unique = true) (h : i.accept x) (p : Z) :
    ok i p = true ↔ ¬Relation x p := by
  have zero : sign (val p x) = .zero ↔ val p x = 0 := by simp only [sign]; split <;> grind
  simp only [ok,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq,← zero_iff,
    Isolator.query_sign u h,ne_eq,Relation]
  rw [show sign (polynomial p x) = .zero ↔ val p x = 0 from zero]
  grind

theorem valid_iff (i : Isolator) (c : Int) :
    valid i c = true ↔
    (∀ j : Nat, j < short i → eval i.coeff (c+j) ≠ 0) ∧
    ∃ x, (∀ y, i.accept y ↔ y = x) ∧ Minimal x i.coeff := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨⟨u,s⟩,g⟩
    obtain ⟨x,h⟩ := i.unique_iff.mp u
    have a := (h x).mpr rfl
    obtain ⟨q,m,pr⟩ := minimum (Isolator.algebraic a u)
    have b : short i < q.length := by
      apply Nat.lt_of_not_ge; intro l
      obtain ⟨p,hp,f⟩ := interpolate_covers (options i.coeff) c (short i) q l
        (fun j hj => mem_divisors (divides m pr i.coeff a.2.2 _) (s j hj))
      exact (ok_iff u a p).mp (g p hp) (by unfold Relation val; rw [f]; exact m.1)
    refine ⟨s,x,h,⟨?_,a.2.2⟩,fun p hp => ?_⟩
    · intro e
      obtain ⟨y,t,v⟩ := P.between a.2.1
      have := (h y).mp ⟨lt_trans a.1 t,v,by rw [e]; rfl⟩
      grind
    · have := m.2 p hp; unfold short at b; omega
  · rintro ⟨s,x,h,m⟩
    have u := i.unique_iff.mpr ⟨x,h⟩
    refine ⟨⟨u,s⟩,fun p hp => (ok_iff u ((h x).mpr rfl) p).mpr (fun t => ?_)⟩
    have l := m.2 p t
    have b := interpolate_len _ _ _ p hp
    have z := nonempty m.1
    unfold short at b
    omega

structure Generator where
  iso : Isolator
  offset : Int

def Generator.check (g : Generator) := valid g.iso g.offset

def Generator.Denotes (g : Generator) (x : R) :=
  (∀ y, g.iso.accept y ↔ y = x) ∧ Minimal x g.iso.coeff

theorem Generator.sound {g : Generator} (h : g.check = true) : ∃ x, g.Denotes x :=
  ((valid_iff ..).mp h).2

theorem generate {x : R} (h : Algebraic x) :
    ∃ g : Generator, g.check = true ∧ g.Denotes x := by
  obtain ⟨q,m,_⟩ := minimum h
  obtain ⟨a,b,t⟩ := isolate_root m.1.1 m.1.2
  obtain ⟨c,u⟩ := avoid q m.1.1
  exact ⟨⟨⟨q,a,b⟩,c⟩,(valid_iff ..).mpr ⟨fun j _ => u (c+j) (by omega),x,t,m⟩,t,m⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
