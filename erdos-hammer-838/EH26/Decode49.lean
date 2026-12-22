module

public import EH26.Decode49Step

/-! Uniform definable decoding along a finite chain of reductions.
The restrictions, embeddings and scalar formulas are independent of
the solution. Only the fixed exterior and the current Y are read. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]

structure SameRows (r s : World C F) : Prop where
  color : r.color = s.color
  colors : r.colors = s.colors
  X : r.X = s.X
  Z : r.Z = s.Z

def Solution (r : World C F) (n : Nat) (ws : List F) :=
  ws.length = n ∧ (∀ a ∈ ws, -1 < a ∧ a < 1) ∧ Meets r ws

def Returns (r s : World C F) (m n : Nat) (θ : Nat → Sentence) :=
  ∀ ws, Solution s n ws → ∃ us, Solution r m us ∧
    ∀ i, Fiber.Unique (θ i) (env s ws []) (us[i]?.getD 0)

theorem Returns.step {r w : World C F} {s : Support} {t : List Bool}
    {k m n : Nat} {g : Sentence} {θ : Nat → Sentence}
    (h : Returns w (restrict r t) k (m+(n+1)) θ) :
    Returns w (reduce r s t m g) k (m+n) (restore m g ∘ θ) := by
  rintro ws ⟨len,b,meets⟩
  let v := ws.take m
  let xs := ws.drop m
  have l : v.length = m := by simp [v,len]
  have d : xs.length = n := by simp [xs,len]
  have eq : v ++ xs = ws := List.take_append_drop _ _
  have u : Meets (reduce r s t v.length g) (v ++ xs) := by rw [l,eq]; exact meets
  obtain ⟨z,hz,a,recover⟩ := expanded r s t g v xs u
  have bounds : ∀ c ∈ v ++ z::xs, -1 < c ∧ c < 1 := by
    rw [← eq] at b
    simp only [List.forall_mem_append,List.forall_mem_cons] at b ⊢
    exact ⟨b.1,hz,b.2⟩
  obtain ⟨us,ok,names⟩ := h _ ⟨by simp [l,d],bounds,a⟩
  refine ⟨us,ok,fun i => ?_⟩
  have p := recover _ _ (names i)
  rw [l,eq] at p
  exact p

theorem decodeUniform {M N : Model C} (h : Reach M N) :
    ∃ θ : Nat → Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K]
      (e : Map N.F K) (u : List Bool), ∃ (j : Map M.F K) (t : List Bool),
      SameRows (transport j M.r t) (transport e N.r u) ∧
      Returns (transport j M.r t) (transport e N.r u) M.vs.length N.vs.length θ := by
  induction h with
  | start =>
    refine ⟨fun i => .equal (.var 0 0 0) (.var 1 0 i),?_⟩
    intro K _ _ e u
    exact ⟨e,u,⟨rfl,rfl,rfl,rfl⟩,
      fun ws ok => ⟨ws,ok,fun _ _ => Iff.rfl⟩⟩
  | @next R S _ step ih =>
    cases step with
    | remove v y xs eq p q J s out t inside x g defn U iv a ok =>
      obtain ⟨θ,run⟩ := ih
      refine ⟨restore v.length g ∘ θ,?_⟩
      intro K _ _ e u
      obtain ⟨j,z,rows,k⟩ := run (compose U e) (t++u)
      refine ⟨j,z,?_,?_⟩
      · change SameRows _ (transport e (liftWorld U (reduce R.r s t v.length g)) u)
        rw [commute]
        have r := shift (compose U e) R.r [] (t++u)
        rw [List.nil_append] at r
        rw [← r] at rows
        exact ⟨rows.color,rows.colors,rows.X,rows.Z⟩
      change Returns _ (transport e (liftWorld U (reduce R.r s t v.length g)) u)
        _ (free U a xs).length _
      rw [commute]
      simp only [free,List.length_append,List.length_map,List.length_ofFn]
      apply Returns.step
      rw [shift,List.nil_append]
      rw [eq,List.length_append,List.length_cons] at k
      exact k

end EH26.Frame.Min47
