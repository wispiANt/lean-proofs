module

public import EH26.Cell48Extension

/-! Copying a cell (R3). Store a single scalar formula, with
finite lists for X-only and completed supports. Move every position in
those lists and any further guards into the reserve. No ambient field
automorphism is needed. Full indiscernibility transfers the universally
quantified implications on finite supports. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Gap45 Min47 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C : Type} (M : Model C)

def ForcesCut (cut : Index → Prop) (bs : List (Band M.F)) :=
  Forces (Fiber.language (fun _ => cutField M.r cut)) 0 M.vs bs

def Earlier (E : Window) (cut : Index → Prop) := ∀ i, cut i → i ≤ E.a

structure CopyAt (E : Window) (s : Support) (p : Sentence) (bs : List (Band M.F)) : Prop where
  localRows : ∀ i ∈ positions s, E.In i
  rep : Represents M.vs.length p (ctx M.r s) bs
  inside : Inside bs M.vs
  forces : ∀ cut, Earlier E cut → ForcesCut M cut bs

/-- The same formula and support pattern work in every reserved interval.
Additional marks can include positions bounding all the intermediate cuts. -/
def Reserved (cuts : Nat → Index → Prop) :=
  ∃ (s : Support) (p : Sentence) (bs : List (Band M.F)),
    (∀ i ∈ s.zs, cuts M.vs.length i) ∧ Represents M.vs.length p (ctx M.r s) bs ∧
    Inside bs M.vs ∧ ForcesCut M (cuts 0) bs ∧
    ∀ (E : Window) (marks : List Index), ∃ (σ : Auto M.r.color) (cs : List (Band M.F)),
      (∀ i ∈ marks, E.In (σ.toFun i)) ∧
      (∀ i, i ≤ E.a → cuts 0 (σ.inv i)) ∧ CopyAt M E (image σ.toFun s) p cs

theorem copy_forces (σ : Auto M.r.color) (s : Support) (p : Sentence)
    {bs cs : List (Band M.F)}
    (old : Represents M.vs.length p (ctx M.r s) bs)
    (new : Represents M.vs.length p (ctx M.r (image σ.toFun s)) cs)
    (base cut : Index → Prop) (before : ∀ i, cut i → base (σ.inv i))
    (forces : ForcesCut M base bs) : ForcesCut M cut cs := by
  intro D hd actual ys inside
  obtain ⟨t,q,early,eq⟩ := present M.r cut M.vs.length D (hd _)
  let u := image σ.inv t
  have prev : ∀ i ∈ u.zs, base i := by
    intro i hi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
    exact before j (early j m)
  have mapped : image σ.toFun u = t := image_inv σ t
  have truth : test q (ctx M.r u) M.vs := by
    apply (contains M.r M.vs M.good σ u q).mpr
    rw [mapped]
    exact (eq _ rfl).mp actual
  have imp : Imp M.vs.length p q (ctx M.r s) (ctx M.r u) :=
    fun xs len h => forces _ (express M.r base u prev q) truth xs ((old.2.2 xs len).mpr h)
  have k := (transfer M.r M.vs M.good σ s u p q _).mp imp
  rw [mapped] at k
  have len := (inside_length inside).trans new.1
  exact (eq _ len).mpr (k ys len ((new.2.2 _ len).mp inside))

theorem reserve (cuts : Nat → Index → Prop) (stack : Stack M cuts)
    (start : ∃ a, ∀ i, i < a → cuts 0 i) : Reserved M cuts := by
  obtain ⟨a,before⟩ := start
  obtain ⟨bs,len,av,mem,open',force⟩ := stack
  obtain ⟨s,p,early,eq⟩ := present M.r (cuts M.vs.length) bs.length (Inside bs) (cell bs av)
  rw [len] at eq
  have old : Represents M.vs.length p (ctx M.r s) bs := ⟨len,open',eq⟩
  have forced : ForcesCut M (cuts 0) bs := force
  refine ⟨s,p,bs,early,old,mem,forced,fun E marks => ?_⟩
  obtain ⟨σ,local'⟩ := move M.good.paint E (a::(marks ++ positions s))
  have guard : ∀ i, i ≤ E.a → cuts 0 (σ.inv i) := by
    intro i hi
    apply before
    apply (σ.order _ _).mp
    rw [σ.right]
    exact Lean.Grind.Preorder.lt_of_le_of_lt hi (local' a (.head _)).1
  have shaped := (rawSame M.r M.vs M.good σ s (shape M.vs.length p)).mp
    ((shape_iff _ _ _).mpr ⟨bs,old⟩)
  obtain ⟨cs,new⟩ := (shape_iff _ _ _).mp shaped
  refine ⟨σ,cs,fun i m => local' i (.tail _ (List.mem_append_left _ m)),guard,?_,new,
    (new.2.2 M.vs rfl).mpr ((contains M.r M.vs M.good σ s p).mp ((eq _ rfl).mp mem)),
    fun cut left => copy_forces M σ s p old new _ cut (fun i m => guard i (left i m)) forced⟩
  intro i hi
  change i ∈ s.xs.map σ.toFun ++ s.zs.map σ.toFun at hi
  rw [← List.map_append] at hi
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
  exact local' j (.tail _ (List.mem_append_right _ m))

/-- All the earlier cut languages at once in an arbitrary extension.
The old support values are embedded and the new cell is evaluated on
the entire extended field. -/
theorem CopyAt.extend {E : Window} {s : Support} {p : Sentence}
    {bs : List (Band M.F)} (h : CopyAt M E s p bs)
    {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K]
    [Lean.Grind.OrderedRing K] (iv : P.IVT K) (f : Map M.F K) :
    ∃ cs, Represents M.vs.length p (f.env (ctx M.r s)) cs ∧ Inside cs (M.vs.map f.map) ∧
      ∀ cut, Earlier E cut → Forces (Fiber.language (fun _ => over f (cutField M.r cut)))
        0 (M.vs.map f.map) cs := by
  obtain ⟨cs,rep⟩ := map_shape M.iv iv f h.rep
  obtain ⟨mem,all⟩ := extension M.iv iv f h.rep h.inside rep
  refine ⟨cs,rep,mem,fun cut prev => all _ ?_ (h.forces cut prev)⟩
  simpa only [Subst.zero] using! (Field47.closed (Field47.raw M.r.X M.r.Z M.r.base cut)).int 0

end EH26.Frame.Cell48
