module

public import EH26.Decode49
public import EH26.Seed48

/-! Compose the decoder with the inverse of the bounded
encoding. A single table works on the entire surviving profile. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C F K : Type} [Lean.Grind.Field F] [LT F] {m n : Nat}

/-- Unbox a uniquely named scalar. -/
def unboxGraph (p : Sentence) : Sentence :=
  .ex 1 1 (.both (Subst.apply Fiber.skip p) (graph (.var 1 0 0) (.var 0 0 0)))

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem unbox_ok (p : Sentence) (e : Env F) (x : F) (u : Fiber.Unique p e (box x)) :
    Fiber.Unique (unboxGraph p) e x := by
  intro y
  unfold Fiber.Eval unboxGraph
  rw [Fiber.one]
  change (∃ z, Fiber.Eval (Subst.apply Fiber.skip p) (Fiber.push y e) z ∧
    (graph _ _).holds (ops F) (Fiber.push z (Fiber.push y e))) ↔ _
  unfold Fiber.Unique at u
  simp only [Fiber.skipped,u,exists_eq_left,graph_ok]
  exact ⟨fun h => (inj h).symm,fun h => by subst y; rfl⟩

variable [DecidableEq C]
variable (d : Data C F) (L : Layout C n m) (a : Fin m → F) (iv : P.IVT F) (t : List Bool)
  (g : Good (program d t m (L.tests d.colors)) (boxed a)) {N : Model C}
  (h : Reach (model d L a iv t g) N)

omit [DecidableEq C] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem works_rows {r s : World C F} (rows : SameRows r s) (b : Fin m → F) (J : Window)
    (ok : Works (Cell48.data r) L b J) : Works (Cell48.data s) L b J := by
  cases r
  cases s
  cases rows with
  | mk c cs x z =>
    simp only at c cs x z
    subst_vars
    exact ⟨ok.inverse,ok.column,ok.pair⟩

theorem recover_all (r : World C F) (us : List F)
    (goals : r.goals = fun cs => (L.tests r.colors cs).map (swap m true))
    (full : ∀ c, c ∈ r.colors) (paint : Index.painted r.color) (ok : Meets r us) :
    ∃ b : Fin m → F, (∀ i : Fin m, us[i.val]?.getD 0 = box (b i)) ∧
      ∀ J, Works (Cell48.data r) L b J := by
  have run (J : Window) :
      ∃ b : Fin m → F, (∀ i : Fin m, us[i.val]?.getD 0 = box (b i)) ∧
        Works (Cell48.data r) L b J := by
    apply recover _ _ _ _ full
    intro is hi p hp
    apply ok is hi.1
    rw [goals]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨x,_,hx,_⟩ := paint.2 ⟨[]⟩ (r.color ⟨[]⟩)
  obtain ⟨b,bn,_⟩ := run ⟨x,_,hx⟩
  refine ⟨b,bn,fun J => ?_⟩
  obtain ⟨c,cn,w⟩ := run J
  have e : b = c := funext fun i => inj ((bn i).symm.trans (cn i))
  rwa [e]

include h

/-- The formulas are chosen before the new solution and even work at
arbitrary solutions over any extension of the final field. -/
theorem matrixFormulas :
    ∃ θ : Fin m → Sentence, ∀ {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
      [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] (f : Map N.F K)
      (ws : List K), Solution (transport f N.r []) N.vs.length ws →
      ∃ b : Fin m → K, (∀ i, Fiber.Unique (θ i) (env (transport f N.r []) ws []) (b i)) ∧
        ∀ J, Works (Cell48.data (transport f N.r [])) L b J := by
  obtain ⟨θ,run⟩ := decodeUniform h
  refine ⟨fun i => unboxGraph (θ i.val),?_⟩
  intro K _ _ _ _ _ _ f ws ok
  obtain ⟨j,t',rows,k⟩ := run f []
  obtain ⟨us,⟨_,_,meets⟩,names⟩ := k ws ok
  have full : ∀ c, c ∈ (transport j (model d L a iv t g).r t').colors := by
    rw [rows.colors]
    exact N.good.full
  have paint : Index.painted (transport j (model d L a iv t g).r t').color := by
    rw [rows.color]
    exact N.good.paint
  obtain ⟨b,bn,w⟩ := recover_all L _ us rfl full paint meets
  refine ⟨b,fun i => unbox_ok _ _ _ ?_,fun J => works_rows L rows b J (w J)⟩
  rw [← bn]
  exact names i.val

theorem matrices :
    ∃ (θ : Fin m → Sentence) (b : Fin m → N.F),
      (∀ i, Fiber.Unique (θ i) (env N.r N.vs []) (b i)) ∧
      ∀ J, Works (Cell48.data N.r) L b J := by
  obtain ⟨θ,run⟩ := matrixFormulas d L a iv t g h
  exact ⟨θ,run (identityMap N.F) N.vs ⟨rfl,N.good.box,N.good.goals⟩⟩

end EH26.Frame.Seed48
