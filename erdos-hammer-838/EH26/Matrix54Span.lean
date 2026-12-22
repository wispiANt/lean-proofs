module

public import EH26.Matrix54SpanTest

/-! Choose a single auxiliary table for the word. Its fixed
spaces describe the images of the normalized matrices throughout both
cells at every rank. In the lifted model these are the raw sample spans. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix54Span
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Seed48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K]
open Matrix54 Cert50
variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

def source : Word53.Source B :=
  Sweep53.fields P.m (.neg (.block 1 (.neg (.atom () [0] (.pure (blockTest w))))))

theorem source_iff (c' : Index → B) (v' : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :
    Word53.holds (source w) c' v' a xs ↔
      ∃ z, ∀ i : Fin xs.length, Common w (read [v' (xs.get i)]) z := by
  unfold source Word53.holds
  simp only [Sweep53.fields_iff,Valued.Indexed.Source.holds,not_exists,Classical.not_not]
  constructor
  · intro h
    by_cases empty : xs.length = 0
    · exact ⟨fun _ => 0,fun i => False.elim (by have u := i.isLt; omega)⟩
    obtain ⟨zs,len,p⟩ := h ⟨0,Nat.pos_of_ne_zero empty⟩
    have eq : List.ofFn (fun i : Fin P.m => zs[i.val]?.getD 0) = zs := by
      apply List.ext_getElem <;> simp [len]
    refine ⟨fun i => zs[i.val]?.getD 0,fun i => (block_iff w _ _).mp ?_⟩
    rw [eq]
    exact p (fun _ => i)
  rintro ⟨z,h⟩ _
  exact ⟨List.ofFn z,List.length_ofFn,fun ρ => (block_iff w _ z).mpr (h (ρ 0))⟩

theorem fixed_actual (f : Map P.N.F K) (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (ys : List K) {k : Option Index} (dec : D.Decoded f k ys)
    (b : B) (x : Col K (width (.play s l) deg)) :
    fixed P.layout b (Chart50.read D f ys) x ↔ Chart50.span D f w.samples b x := by
  have fr : Chart50.frame D f ys := ⟨k,dec⟩
  have pos : ∀ j, 0 < divisors (rows P f) P.layout (Chart50.read D f ys)
      D.blocks.plan.ref b j := by
    obtain ⟨t,u,p,_⟩ := Review49.Ready.normal_decoded D f k ys dec
    rw [show Chart50.read D f ys = t from funext fun i => Fiber.value (u i)]
    exact p b
  rw [Chart50.span_iff D f ivK w.samples fr,fixed,← Place49.recover _
    (fun j => Lean.Grind.Preorder.ne_of_gt (pos j))]
  constructor
  · exact fun r => ⟨_,r⟩
  rintro ⟨u,rfl⟩
  change applyMat (Chart50.inverse D f b ys) (applyMat (Chart50.forward D f b ys)
    (applyMat (Chart50.inverse D f b ys) u)) = _
  rw [apply_compose (Chart50.forward D f b ys),Chart50.identity D f fr]
  exact congrArg (applyMat (Chart50.inverse D f b ys)) (funext (Det48.apply_delta u))

theorem holds (a : Entries (Group (w.U.Power P.N.F))) (xs : List Index) :
    Word53.holds (source w) (Profile50.colors D) w.lifted a xs := by
  let f := diagonal w.U
  obtain ⟨bs,h⟩ := Profile50.Auxiliary.cells D w.samples.positions f w.auxiliary w.ivK
  let start := P.N.vs.map f.map
  have dec₀ := (h true J.a).2.2.2 start (h true J.a).2.1
  refine (source_iff w _ _ _ _).mpr ⟨Chart50.read D f start,fun i => ?_⟩
  rw [Sweep53.physical_eq]
  intro init ys len mem
  let j := direction l.back (xs.get i)
  have m := h init j
  have dec := (m.2.2.2 ys ((m.1.2.2 ys len).mpr mem)).1
  exact ⟨Chart50.read D f ys,(good_actual w [] f j ys len dec).1,fun b x =>
    (fixed_actual w f w.ivK ys dec b x).trans (fixed_actual w f w.ivK start dec₀.1 b x).symm⟩

end EH26.Frame.Matrix54Span
