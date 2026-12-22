module

public import EH26.Report68

/-! Pivot blocks use traversal ranks. Put both colors and roles back
in physical order before generating nonzero observations. -/

@[expose] public section
namespace EH26.Frame.Marks68
open Std Cert50 Pass62 Describe60 Report68
open EH25.SweepOnline (orient orient_map orient_twice)
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Field (Sign)
variable {k d a n A : Nat} {B : Type} [DecidableEq B]
  (l : Block k d) (u : Truth67.Menu B a) (T : Tests)
  (back : Bool) (decode : Fin A → B)

def roles (n : Nat) (xs : List Nat) :=
  (orient back xs).filterMap fun i =>
    if h : pos back n i < n then some (⟨pos back n i,h⟩ : Fin n) else none

def observations (cs : List B) :=
  (Lead52.termsAt T cs.length).map (Truth67.observe u cs)

def observe (n : Nat) (xs : List Nat) (cs : List (Fin A)) :=
  let colors := (orient back cs).map decode
  (Cert50.nonzero (observations u T colors)).map (Truth67.column l (roles back n xs))

def signList (cs : List B) :=
  (parts cs).flatMap fun ys => (observations u T ys).map Prod.fst

def atVisit (n : Nat) (i : Fin n) := pos back n i.val

theorem physical_indices (n : Nat) :
    orient back (List.range n) = (List.finRange n).map (atVisit back n) := by
  cases back <;> apply List.ext_getElem <;> simp [orient,atVisit,pos,List.getElem_reverse]

theorem roles_eq (is : List (Fin n)) :
    roles back n (orient back (is.map (atVisit back n))) = is := by
  rw [roles,orient_twice,List.filterMap_map]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons,Function.comp_apply,atVisit,inv _ i.isLt,i.isLt,dif_pos,
      Fin.eta,ih]

variable (f : Nat → B)

omit [DecidableEq B] in
theorem lookup (is : List (Fin n)) :
    (is.filterMap fun i => (physical back n f)[i.val]?) =
      is.map (f ∘ atVisit back n) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.filterMap_cons,ih]
    simp [physical,i.isLt,atVisit]

omit [DecidableEq B] in
theorem colors (code : B → Fin A) (inverse : ∀ b, decode (code b) = b)
    (is : List (Fin n)) :
    (orient back ((orient back (is.map (atVisit back n))).map (code ∘ f))).map decode =
    is.map (f ∘ atVisit back n) := by
  rw [orient_map back (code ∘ f),orient_twice]
  simp [List.map_map,Function.comp_def,inverse]

variable (x : Matrix R k d) (h : Independent x l)

theorem recombine {M : Type} [Zero M] (ms : Marks M)
    (z : ∀ q ∈ ms, q.1 = .zero → q.2 = 0) :
    Symbols62.mark (ms.map Prod.fst) (Cert50.nonzero ms) = ms := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    have t := ih (fun q h => z q (.tail _ h))
    obtain ⟨s,y⟩ := p
    by_cases e : s = .zero
    · have zero : y = 0 := z (s,y) (.head _) e
      simp [Symbols62.mark,Cert50.nonzero,e,zero] at t ⊢
      exact t
    simp [Symbols62.mark,Cert50.nonzero,e] at t ⊢
    exact t

end EH26.Frame.Marks68
