module

public import EH26.Decode49Cell

/-! The same matrix graphs are defined and single-valued
throughout every copied cell. The inverse identities, and all other
field tests using only previously completed rows, still hold. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Gap45 Min47 Cells Seed48 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C K : Type} {m n : Nat} {N : Model C} {E : Window} {s : Support} {p : Sentence}
  {bs : List (Band N.F)} (h : CopyAt N E s p bs)
  [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K] [IsLinearOrder K]
  [Lean.Grind.OrderedRing K] (iv : P.IVT K) (f : Map N.F K)
  (ws : List K) (len : ws.length = N.vs.length) (point : test p (f.env (ctx N.r s)) ws)
  {θ : Fin m → Sentence} {a : Fin m → N.F}
  (ha : ∀ i, Fiber.Unique (θ i) (env N.r N.vs []) (a i))

/-- Equality of table types over all rows through the left end of E. -/
def TableType (N : Model C) (E : Window) (f : Map N.F K) (a : Fin m → N.F) (b : Fin m → K) :=
  ∀ is, (∀ i ∈ is, i ≤ E.a) → ∀ q : Sentence,
    q.holds (ops N.F) (env N.r (List.ofFn a) is) ↔
      q.holds (ops K) (env (transport f N.r []) (List.ofFn b) is)

include h iv len point ha

theorem CopyAt.table :
    ∃ b : Fin m → K, (∀ i, Fiber.Unique (θ i) (env (transport f N.r []) ws []) (b i)) ∧
      TableType N E f a b := by
  have actual := (table_ok [] ha (.truth true)).mpr rfl
  have transferred := (h.agree iv f ws len point [] (by simp) _).mp actual
  obtain ⟨b,hb,_⟩ := (table_iff _ _ _ _ _).mp transferred
  exact ⟨b,hb,fun is prev => table_transfer ha hb is is (h.agree iv f ws len point is prev)⟩

omit h iv len point ha [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem TableType.works {b : Fin m → K} (same : TableType N E f a b)
    {L : Layout C n m} {J : Window} (before : J.b ≤ E.a) (w : Works (data N.r) L a J) :
    Works (data (transport f N.r [])) L b J := by
  have prev (i : Index) (hi : J.In i) : i ≤ E.a :=
    Lean.Grind.Preorder.le_of_lt (Lean.Grind.Preorder.lt_of_lt_of_le hi.2 before)
  constructor
  · intro c
    apply (L.inv_ok c (data (transport f N.r [])) b (transport f N.r []).goals).mp
    apply (same [] (by simp) _).mp
    exact (L.inv_ok c (data N.r) a N.r.goals).mpr (w.inverse c)
  · intro i hi
    apply (L.col_ok _ _ b (transport f N.r []).goals i).mp
    apply (same [i] (by simp [prev i hi]) _).mp
    exact (L.col_ok _ (data N.r) a N.r.goals i).mpr (w.column i hi)
  intro i j hi hj lt eq
  apply (L.grow_ok _ _ b (transport f N.r []).goals i j).mp
  apply (same [i,j] (by simp [prev i hi,prev j hj]) _).mp
  exact (L.grow_ok _ (data N.r) a N.r.goals i j).mpr (w.pair i j hi hj lt eq)

theorem CopyAt.matrices {L : Layout C n m} (w : ∀ J, Works (data N.r) L a J) :
    ∃ b : Fin m → K, (∀ i, Fiber.Unique (θ i) (env (transport f N.r []) ws []) (b i)) ∧
      TableType N E f a b ∧
      (∀ c, EH26.Frame.compose (L.readD c b) (L.readB c b) = delta K) ∧
      ∀ J : Window, J.b ≤ E.a → Works (data (transport f N.r [])) L b J := by
  obtain ⟨b,hb,same⟩ := h.table iv f ws len point ha
  refine ⟨b,hb,same,?_,fun J prev => same.works f prev (w J)⟩
  intro c
  apply (L.inv_ok c (data (transport f N.r [])) b (transport f N.r []).goals).mp
  apply (same [] (by simp) _).mp
  exact (L.inv_ok c (data N.r) a N.r.goals).mpr ((w E).inverse c)

end EH26.Frame.Cell48
