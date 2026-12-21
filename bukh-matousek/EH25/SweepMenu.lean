module

public import EH25.SweepWinning

@[expose] public section

/-! A finite menu can cover all local record assignments for tests of
bounded arity. No equality test on the field or moves is needed. -/
namespace EH25.SweepPhysical
open SweepCodes SweepOnline
variable {A B J Y Z P H V : Type} {d : Nat}

def words (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun a => (words alphabet n).map (List.cons a))

theorem word_mem (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    {w : List A} (len : w.length ≤ d) : w ∈ words alphabet d := by
  induction d generalizing w with
  | zero =>
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e,words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,all a,List.mem_map.mpr ⟨w,ih (by simpa using len),rfl⟩⟩)

/-- J is the finite list of shapes. For simplicity both earlier and later
arity are bounded by d and all shorter lists are permitted. -/
structure Grid (A B J : Type) where
  d : Nat
  old : List A
  enriched : List B
  shapes : List J
  allA : ∀ a, a ∈ old
  allB : ∀ b, b ∈ enriched
  allJ : ∀ j, j ∈ shapes

namespace Grid
variable (g : Grid A B J)

abbrev Data (A B J : Type) := J × List B × A × List A

def codes : List (Data A B J) :=
  product g.shapes (product (words g.enriched g.d) (product g.old (words g.old g.d)))

abbrev Index := {u : Data A B J // u ∈ g.codes}

theorem covers (u : g.Index) : u ∈ g.codes.attach := List.mem_attach _ _

def name (j : J) (ps : List B) (a : A) (fs : List A)
    (hp : ps.length ≤ g.d) (hf : fs.length ≤ g.d) : g.Index :=
  ⟨(j,ps,a,fs),prod_mem (g.allJ j) (prod_mem (word_mem _ g.allB hp)
    (prod_mem (g.allA a) (word_mem _ g.allA hf)))⟩

private theorem right {X T : Type} {l : List X} {m : List T} {x : X × T}
    (mem : x ∈ product l m) : x.2 ∈ m := by
  obtain ⟨_,_,p⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp p
  exact h

private theorem len_word {xs : List A} {w : List A} (h : w ∈ words xs d) :
    w.length ≤ d := by
  induction d generalizing w with
  | zero => simp [words] at h; simp [h]
  | succ d ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp
    obtain ⟨_,_,p⟩ := List.mem_flatMap.mp m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p
    exact Nat.succ_le_succ (ih hv)

abbrev Test (Y Z B J V : Type) :=
  J → List (Sample Y Z B) → (Y × Z) → List Y → V

def menu (f : Test Y Z B J V) : Menu Y Z A B g.Index V where
  earlier j := j.val.2.1
  candidate j := j.val.2.2.1
  later j := j.val.2.2.2
  eval j := f j.val.1

theorem arity (f : Test Y Z B J V) (j : g.Index) :
    ((g.menu f).later j).length ≤ g.d :=
  len_word (right (right (right j.property)))

/-- Build the stage before selecting its public strategy or the functions
evaluating its tests. The type of older trajectory samples is not needed. -/
abbrev stage [DecidableEq A] [DecidableEq B] [DecidableEq J]
    (P H Z V : Type) (prior : B → A) (extend : A → B) (legal : ∀ a, prior (extend a) = a)
    (back : Bool) (dummy : B) (values : List V) (padding : V) (allV : ∀ v, v ∈ values) :
    Stage P A where
  History := H
  Move := Z
  Letter := B
  Index := g.Index
  Value := V
  prior := prior
  extend := extend
  legal := legal
  back := back
  d := g.d
  alphabet := g.enriched
  dummy := dummy
  full := g.allB
  indices := g.codes.attach
  eq := inferInstance
  covers := g.covers
  values := values
  padding := padding
  exhaustive := allV

variable [DecidableEq P]

/-- The same menu agreement now applies to every shape and every pair
of selected tuples having identical pre-answer records. -/
theorem compare_all (q : Field P H Z A B) (i : Input Y P A) (f : Test Y Z B J V)
    (zs : List (Marks Y P H B (g.Index → V) g.d)) (h : q.Coherent i (g.menu f) zs)
    (j : J) (ps qs : List (Marks Y P H B (g.Index → V) g.d)) (a b)
    (fs gs : List (Marks Y P H B (g.Index → V) g.d))
    (s : (ps ++ a::fs).Sublist zs) (t : (qs ++ b::gs).Sublist zs)
    (hp : ps.length ≤ g.d) (hf : fs.length ≤ g.d)
    (past : ps.map Prod.snd = qs.map Prod.snd) (now : q.prior a.2 = q.prior b.2)
    (future : fs.map (fun x => q.prior x.2) = gs.map (fun x => q.prior x.2)) :
    f j (ps.map (q.observe i)) (q.observe i a).1 (fs.map (q.old i)) =
    f j (qs.map (q.observe i)) (q.observe i b).1 (gs.map (q.old i)) := by
  let u := g.name j (ps.map Prod.snd) (q.prior a.2) (fs.map (fun x => q.prior x.2))
    (by simpa) (by simpa)
  exact h u ps qs a b fs gs s t ⟨rfl,rfl,rfl⟩ ⟨past.symm,now.symm,future.symm⟩

end Grid
end EH25.SweepPhysical
