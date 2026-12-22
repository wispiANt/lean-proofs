module

public import EH26.Columns74
public import EH26.Run72

@[expose] public section
namespace EH26.Frame.Records74
open Std Trajectory Cert50 Truth67 Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
open EH26.Sweep.Scalar.Field (Sign Tree)
variable {A B : Type} {a k d : Nat} (l : Block k d) [DecidableEq A] [DecidableEq B]
  (C : Syntax60.Cert A B) (u : Menu B a)

/-! ### Columns of the previous stage at the new records -/

/-- The packet fixes the columns at canonical extensions. The columns V at
the other records are arbitrary. -/
def patch (z : Round A B) (v : Menu A a) (V : B → List (Expr a)) (b : B) : List (Expr a) :=
  if b = z.extend (z.prior b) then Truth67.slots v (some (z.prior b)) else V b

theorem patch_canonical (z : Round A B) (v : Menu A a) (V : B → List (Expr a)) (x : A) :
    patch z v V (z.extend x) = Truth67.slots v (some x) := by simp [patch,z.legal]

section recipes
open Cert64
variable {X Y : Type}

/-- Read the row of a term from a recipe. -/
def lookup (D : Syntax60.Cert X Y) : Graph Y := fun cs t =>
  (D.recipe.table cs)[(Lead52.termsAt D.priorTests cs.length).idxOf t]?.getD (.zero,0,[])

/-- One row per term, with the empty row at a zero sign. -/
def Sane (D : Syntax60.Cert X Y) (T : Tests) : Prop :=
  D.priorTests = T ∧ ∃ h : Graph Y, Clean h ∧
    ∀ cs, D.recipe.table cs = (Lead52.termsAt T cs.length).map (h cs)

theorem lookup_eq {D : Syntax60.Cert X Y} {T : Tests} {h : Graph Y}
    (eq : D.priorTests = T)
    (rows : ∀ cs, D.recipe.table cs = (Lead52.termsAt T cs.length).map (h cs))
    (cs : List Y) (t : Term) (mem : t ∈ Lead52.termsAt T cs.length) :
    lookup D cs t = h cs t := by
  subst T
  simp [lookup,rows,Word53.lookup mem]

theorem lookup_table {D : Syntax60.Cert X Y} {T : Tests} (ok : Sane D T) (cs : List Y) :
    D.recipe.table cs = (Lead52.termsAt T cs.length).map (lookup D cs) := by
  obtain ⟨eq,h,_,rows⟩ := ok
  rw [rows]
  exact List.map_congr_left fun t mem => (lookup_eq eq rows cs t mem).symm

theorem lookup_clean {D : Syntax60.Cert X Y} {T : Tests} (ok : Sane D T) : Clean (lookup D) := by
  obtain ⟨eq,h,clean,rows⟩ := ok
  intro cs t z
  by_cases mem : t ∈ Lead52.termsAt T cs.length
  · rw [lookup_eq eq rows cs t mem] at z ⊢
    exact clean cs t z
  · subst T
    have out := List.idxOf_eq_length mem
    simp [lookup,rows,out]

theorem generated [DecidableEq Y] (C : Syntax60.Cert X Y) (L : Table64.Basis C)
    (proposal : List Y → Term → Nat) :
    Sane (Table64.generate C L proposal) C.priorTests := by
  refine ⟨rfl,fun cs t => Table64.recipe (Table64.prepare C L) cs (Table64.prepared C L) proposal t,?_,
    fun _ => rfl⟩
  intro cs t z
  simp only [Table64.recipe] at z ⊢
  split at z
  · rfl
  · rename_i nz _
    exact False.elim (nz z)

variable [DecidableEq Y] (s : Schedule X) (z : Round X Y) (ans : Answer) (p : Step) (T : Tests)

theorem raw_sane : Sane (Table66.raw s z ans p T) T := generated _ _ _
theorem pass_sane : Sane (Table66.pass s z ans p T) T := raw_sane s z ans p T
end recipes

section top
open Run70

def columns : {Y : Type} → Top a Y → Menu Y a
  | _, .start _ => ⟨[],[],[]⟩
  | _, .answer _ _ D _ write rows os => Slots68.menu D write rows os

def graph : {Y : Type} → Top a Y → Graph Y
  | _, .start _ => fun _ t => (Sign.ofInt (Start66.constant t),0,[])
  | _, .answer _ _ D _ _ _ _ => lookup D

def Ready : {Y : Type} → Top a Y → Tests → Prop
  | _, .start S, T => S = T
  | _, .answer _ _ D _ _ _ _, T => Sane D T

/-- The observations of the next stage. Between two stages the terms may be
renamed by f, which skips the removed tape. -/
def incoming (f : Term → Term) (q : Top a A) (z : Round A B) (V : B → List (Expr a))
    (T : Tests) :=
  table z.prior (columns q).common (patch z (columns q) V) (fun cs t => graph q cs (f t)) z.new T

theorem edge_ok (f : Term → Term) (q : Top a A) (V : B → List (Expr a)) (T : Tests)
    (ready : Ready q T)
    (terms : ∀ n, Lead52.termsAt T n = (Lead52.termsAt C.tests n).map f)
    (made : u.observations = incoming f q C.l V C.tests) :
    edge l u q C = true ∧ Marks68.check C u q.chain = true := by
  cases q with
  | start S =>
    cases ready
    refine ⟨start _ _ C u _ (fun _ _ => rfl) made,
      signs _ _ _ C u (fun _ _ _ => rfl) _ made ?_⟩
    intro cs
    simp only [Top.chain,Marks68.previous,Start66.signs,terms,List.map_map]
    rfl
  | answer prev step D read write rows os =>
    have clean : Clean (fun cs t => lookup D cs (f t)) := fun cs t => lookup_clean ready cs (f t)
    have table : ∀ cs, D.recipe.table cs =
        (Lead52.termsAt C.tests cs.length).map fun t => lookup D cs (f t) := by
      intro cs
      rw [lookup_table ready,terms,List.map_map]
      rfl
    refine ⟨seeds l _ _ C u clean _ _ _ made (patch_canonical _ _ _) table,
      signs _ _ _ C u clean _ made ?_⟩
    intro cs
    simp only [Top.chain,Marks68.previous,table,List.map_map]
    rfl
end top

end EH26.Frame.Records74
