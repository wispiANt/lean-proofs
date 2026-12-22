module

public import EH26.Truth66Read

@[expose] public section
namespace EH26.Frame.Truth66
open Std Lean.Grind Cert50 Word53 Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Tree Sign)
open Truth64 Describe60
variable {C G : Type} [IntModule G] [LT G] {n : Nat}
local instance : DecidableEq Term := fun p q =>
  decidable_of_iff (Tree.same p q = true) (Tree.same_iff p q)

theorem local_site {D : Type} (w : Slate C G) (common : List D) (site : Fin n → List D)
    (zero : D) (read : D → G) (z : read zero = 0) (base : w.common = common.map read)
    (f : Fin n → Fin w.report.colors.length) (sites : ∀ i,
      ((w.sites.map Prod.snd)[(f i).val]?).getD [] = (site i).map read)
    (u : Valued.Indexed.Key Unit) (is : List (Fin n)) (j : Nat) :
    read (atSite common site zero u is j) =
      Word53.fetch w.vector (Word53.env w.report u (is.map f) j) := by
  induction u generalizing is j with
  | pair k u v ih jh =>
    simp only [atSite,Word53.env,Valued.Indexed.zip,← List.map_take,← List.map_drop]
    split
    · exact ih _ _
    · exact jh _ _
  | base =>
    have a (i : Fin n) :
        (segmentAt w.report ((f i).val+1)).map (fetch w.vector) =
          (site i).map read := by
      rw [segment_ok];exact sites i
    have e : (segmentAt w.report 0 ++ (is.map f).flatMap (fun i => segmentAt w.report (i.val+1))).map
        (fetch w.vector) = (common ++ is.flatMap site).map read := by
      simp only [List.map_append,List.map_flatMap,List.flatMap_map,a]
      rw [segment_ok];exact congrArg (· ++ _) base
    have k := congrArg (fun xs => xs[j]?) e
    simp only [List.getElem?_map] at k
    simp only [atSite,Word53.env]
    cases a1 : (segmentAt w.report 0 ++ (is.map f).flatMap (fun i => segmentAt w.report (i.val+1)))[j]? <;>
      cases a2 : (common ++ is.flatMap site)[j]? <;>
      rw [a1,a2] at k <;> first | contradiction | exact z | exact (Option.some.inj k).symm

variable {k d : Nat} {J : Type} (l : Block k d) (x : Matrix R k d)
  (h : Independent x l) (js : List J)

/-- Site columns use the pattern's ranks. Symbol order may also depend on
the pattern. Only one observation tuple (the distinct argument roles)
is needed, regardless of how many other sites occur in the pattern. -/
structure Chart (J : Type) (b : Pattern C) where
  keys : List J
  common : List (Column (J:=J) l)
  site : Fin b.r → List (Column (J:=J) l)
  mark : Term → Sign × Column (J:=J) l

variable (T : Tests) (charts : (b : Pattern C) → Chart l J b)

def packets : Packets l J C := fun u _ b =>
  let g := charts b
  let obs := fun t =>
    let p := specialize u b.order t
    if ((cover b.order).length,p) ∈ T then g.mark p else (.zero,Sweep.Flags.zero _ _)
  ⟨g.keys,fun t => (obs t).1,fun t => (obs t).2,
    atSite g.common g.site (Sweep.Flags.zero _ _) u b.order⟩

open scoped Classical
variable (w : Slate C (Formal Nat R)) (ms : Label w.report.colors.length → Sign × Formal Nat R)

def Realizes (b : Pattern C) (f : Fin b.r → Fin w.report.colors.length) : Prop :=
  let g := charts b
  ∃ r : J → Nat, ∃ ord : g.keys.Pairwise fun i j => r j < r i,
    let rd := (symbols (basis x l h) r g.keys ord).value
    w.common = g.common.map rd ∧
    (∀ i, ((w.sites.map Prod.snd)[(f i).val]?).getD [] = (g.site i).map rd) ∧
    (∀ t, ((cover b.order).length,t) ∈ T →
      ((g.mark t).1,rd (g.mark t).2) = ms ((cover b.order).map f,t))

theorem localized (test : w.tests = (labels T w.report.colors.length).map ms)
    (zero : ∀ p, (ms p).1 = .zero → (ms p).2 = 0)
    (cs : Sweep.Enum C) (p : Search57.Program (Search57.Guard C))
    (aligned : Uses (fun _ n _ => ∀ b ∈ patterns cs n,
      ∀ f : Fin b.r → Fin w.report.colors.length,
      (∀ i j, i < j → f i < f j) →
      (∀ i, b.colors[i.val]? = some (w.report.colors.get (f i))) →
      Realizes l x h T charts w ms b f) p) :
    Covered l x h w T (packets l T charts) cs p := by
  induction p with
  | literal | guard => trivial
  | neg _ ih | block _ _ ih => exact ih aligned
  | both _ _ ih jh => exact ⟨ih aligned.1,jh aligned.2⟩
  | atom u args q =>
    intro is _ b hb occ
    obtain ⟨y,inc,col,rfl⟩ := occ
    let f := fun i : Fin b.r => y i.val
    have lt (i j : Fin b.r) (ij : i < j) : f i < f j := by
      have k := List.pairwise_iff_getElem.mp inc i.val j.val
        (by simp [Valued.Indexed.args]) (by simp [Valued.Indexed.args]) ij
      simpa [Valued.Indexed.args,f] using k
    have cols (i : Fin b.r) : b.colors[i.val]? = some (w.report.colors.get (f i)) := by
      rw [← col]
      simp [Valued.Indexed.args,i.isLt,f]
    obtain ⟨r,ord,base,sites,marks⟩ := aligned b hb f lt cols
    let rd := (symbols (basis x l h) r (charts b).keys ord).value
    have z : rd (Sweep.Flags.zero _ _) = 0 :=
      ((symbols (basis x l h) r (charts b).keys ord).side []).at_zero
    let a := packets l T charts u q b
    have eq (t : Term) : (a.sign t,rd (a.observation t)) =
        deref w.vector (Truth64.address w T u (b.order.map f) t) := by
      rw [Truth64.address,observe w T _ test zero _ (cover_ok _).1,cover_map f lt,spec_map f lt]
      simp only [a,packets,List.length_map]
      split
      · exact marks _ (by assumption)
      · exact Prod.ext rfl z
    refine ⟨fun t => congrArg Prod.fst (eq t),r,ord,
      fun t _ => congrArg Prod.snd (eq t),?_⟩
    exact local_site w _ _ _ _ z base f sites u b.order

end EH26.Frame.Truth66
