module

public import EH26.ValuedSyntax

/-! Fourier–Motzkin for mixed strict and weak bounds. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

variable {A : Type}

def Rel (b : Bool) (x y : G) := if b then x < y else x ≤ y

theorem rel_strict {x y : G} (h : x < y) (b : Bool) : Rel b x y := by
  unfold Rel; split <;> grind

theorem rel_le {x y : G} {b : Bool} (h : Rel b x y) : x ≤ y := by
  unfold Rel at h; split at h <;> grind

theorem rel_trans {x y z : G} {b c : Bool} (h : Rel b x y) (k : Rel c y z) :
    Rel (b || c) x z := by cases b <;> cases c <;> simp [Rel] at * <;> grind

def Fits (a : A → G) (s : A → Bool) (l r : List A) (x : G) :=
  (∀ p ∈ l, Rel (s p) (a p) x) ∧ ∀ q ∈ r, Rel (s q) x (a q)

theorem fits_iff (d : Divisible G) (nz : Nonzero G) (a : A → G)
    (s : A → Bool) (l r : List A) :
    (∃ x, Fits a s l r x) ↔ ∀ p ∈ l, ∀ q ∈ r, Rel (s p || s q) (a p) (a q) := by
  constructor
  · rintro ⟨_,h,k⟩ p hp q hq
    exact rel_trans (h p hp) (k q hq)
  intro good
  obtain ⟨e,pe⟩ := nz
  by_cases t : ∃ i ∈ l, True
  · obtain ⟨p,hp,_,hi⟩ := largest a _ l t
    by_cases u : ∃ i ∈ r, True
    · obtain ⟨q,hq,_,hj⟩ := largest (fun i => -a i) _ r u
      have ab := rel_le (good p hp q hq)
      by_cases eq : a p = a q
      · refine ⟨a p,fun i h => ?_,fun i h => ?_⟩
        · rw [eq]
          have := good i h q hq
          cases si : s i <;> cases sq : s q <;> simp [si,sq,Rel] at * <;> grind
        · have := good p hp i h
          cases sp : s p <;> cases si : s i <;> simp [si,sp,Rel] at * <;> grind
      obtain ⟨x,h,k⟩ := midpoint d (show a p < a q by grind)
      exact ⟨x,fun i m => rel_strict (Preorder.lt_of_le_of_lt (hi _ m trivial) h) _,
        fun i m => rel_strict (by have := hj i m trivial; grind) _⟩
    exact ⟨a p+e,fun i m => rel_strict (by have := hi i m trivial; grind) _,
      fun i m => False.elim (u ⟨i,m,trivial⟩)⟩
  by_cases u : ∃ i ∈ r, True
  · obtain ⟨q,_,_,hj⟩ := largest (fun i => -a i) _ r u
    exact ⟨a q-e,fun i m => False.elim (t ⟨i,m,trivial⟩),
      fun i m => rel_strict (by have := hj i m trivial; grind) _⟩
  exact ⟨0,fun i m => False.elim (t ⟨i,m,trivial⟩),fun i m => False.elim (u ⟨i,m,trivial⟩)⟩

structure Bound where
  den : Nat
  num : Lin
  strict : Bool

namespace Bound
variable (d : Divisible G) (v : Valuation F G) (e : Env F) (u : Nat → G)
open Test

noncomputable def atPoint (p : Bound) := (d p.den (p.num.eval v e u)).choose

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem eq (p : Bound) : (p.den+1) • atPoint d v e u p = p.num.eval v e u :=
  (d p.den (p.num.eval v e u)).choose_spec

def cmp (p q : Bound) : Test Bool :=
  let a := Lin.scale (q.den+1 : Nat) p.num
  let b := Lin.scale (p.den+1 : Nat) q.num
  if p.strict || q.strict then less a b (.leaf true) (.leaf false)
    else less b a (.leaf false) (.leaf true)

theorem lt_iff (p q : Bound) :
    atPoint d v e u p < atPoint d v e u q ↔
      (Lin.scale (q.den+1 : Nat) p.num).eval v e u <
      (Lin.scale (p.den+1 : Nat) q.num).eval v e u := by
  rw [Lin.eval,Lin.eval,IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,
    ← eq d v e u p,← eq d v e u q,← NatModule.mul_nsmul,Nat.mul_comm,NatModule.mul_nsmul,
    scale_lt,scale_lt]

theorem cmp_iff (p q : Bound) :
    run v e u (cmp p q) = true ↔
      Rel (p.strict || q.strict) (atPoint d v e u p) (atPoint d v e u q) := by
  unfold cmp Rel
  split <;> rw [less_eq,← lt_iff d v e u] <;> simp [run] <;> grind

def all (l : List A) (f : A → Test Bool) := l.foldr (fun x a => both (f x) a) (.leaf true)

theorem all_iff (l : List A) (f : A → Test Bool) :
    run v e u (all l f) = true ↔ ∀ i ∈ l, run v e u (f i) = true := by
  induction l with
  | nil => simp [all,run]
  | cons x l ih =>
    change run v e u (both (f x) (all l f)) = true ↔ _
    simp only [both_iff,ih,List.forall_mem_cons]

def test (l r : List Bound) := all l fun p => all r (cmp p)

theorem test_iff (nz : Nonzero G) (l r : List Bound) :
    run v e u (test l r) = true ↔ ∃ x, Fits (atPoint d v e u) strict l r x := by
  simp only [test,all_iff,cmp_iff d,fits_iff d nz]

end Bound
end EH26.Valued
