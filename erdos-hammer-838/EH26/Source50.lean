module

public import EH26.Sweep49

/-! Two facts about reduction chains.

1. `Reach.source`. Along any chain of reductions every fixed entry of the
   final program is zero, an original fixed entry, an original X entry at a
   position outside the surviving range (on either side), or an original Z
   entry at a position strictly before every surviving position. The rows are the original rows read through one composite
   address. This is the provenance needed to put the common frame data
   into W as raw profile tuples (coherence of X,W) and to let the pivot
   maps φ fix them.
2. `Ready.normal_decoded`. The reference normalization holds at
   every point of every copied cell, in every ordered-field extension
   with polynomial IVT, on one window containing all references and
   lying before every reserve block.

The decoding lemma now takes the specific cell witness directly. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Review49
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Move49 Basis49 Natural Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

section Source
variable {C : Type}

/-- Origin of one fixed entry `z` of a reduced program, relative to the
original world `r`, embedding `j` and composite address `t`. -/
def Origin {F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]
    (j : Map F K) (r : World C F) (t : List Bool) (z : K) : Prop :=
  z = 0 ∨ (∃ a k, z = j.map (r.base a k)) ∨
    (∃ i k, ((∀ x, i < copy t x) ∨ ∀ x, copy t x < i) ∧ z = j.map (r.X i k)) ∨
    ∃ i k, (∀ x, i < copy t x) ∧ z = j.map (r.Z i k)

theorem copy_append (t u : List Bool) (x : Index) : copy (t ++ u) x = copy t (copy u x) := by
  simp [copy,List.append_assoc]

theorem Origin.mono {F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]
    {j : Map F K} {r : World C F} {t : List Bool} (u : List Bool) {z : K}
    (h : Origin j r t z) : Origin j r (t ++ u) z := by
  rcases h with h|h|⟨i,k,b|b,e⟩|⟨i,k,b,e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr (.inl ⟨i,k,.inl fun x => ?_,e⟩))
    rw [copy_append]
    exact b _
  · refine .inr (.inr (.inl ⟨i,k,.inr fun x => ?_,e⟩))
    rw [copy_append]
    exact b _
  · refine .inr (.inr (.inr ⟨i,k,fun x => ?_,e⟩))
    rw [copy_append]
    exact b _

theorem map_zero {F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]
    (f : Map F K) : f.map 0 = 0 := by
  simpa only [Subst.zero] using f.int 0

/-- Provenance of rows and fixed data along a finite chain of reductions.
The embedding and the composite address are independent of the further
restriction `u`, as in `decodeUniform`. -/
theorem Reach.source {M N : Model C} (h : Reach M N) :
    ∀ {K : Type} [Lean.Grind.Field K] [LT K] (e : Map N.F K),
      ∃ (j : Map M.F K) (t : List Bool),
        (∀ u, SameRows (transport j M.r (t ++ u)) (transport e N.r u)) ∧
        ∀ a k, Origin j M.r t (e.map (N.r.base a k)) := by
  induction h with
  | start =>
    intro K _ _ e
    exact ⟨e,[],fun u => ⟨rfl,rfl,rfl,rfl⟩,fun a k => .inr (.inl ⟨a,k,rfl⟩)⟩
  | @next R S _ step ih =>
    cases step with
    | remove v y xs eq p q J s out t inside x g defn U iv a ok =>
      intro K _ _ e
      obtain ⟨j,tR,rows,orig⟩ := ih (Min47.compose U e)
      refine ⟨j,tR ++ t,fun u => ?_,fun b k => ?_⟩
      · change SameRows _ (transport e (liftWorld U (reduce R.r s t v.length g)) u)
        rw [commute]
        have r := shift (Min47.compose U e) R.r [] (t++u)
        rw [List.nil_append] at r
        have k := rows (t ++ u)
        rw [← r,← List.append_assoc] at k
        exact ⟨k.color,k.colors,k.X,k.Z⟩
      -- The new fixed entries read the previous world through `exterior`.
      have base0 := rows []
      rw [List.append_nil] at base0
      have rx (i : Index) (n : Nat) :
          (Min47.compose U e).map (R.r.X i n) = j.map (M.r.X (copy tR i) n) :=
        (congrFun (congrFun base0.X i) n).symm
      have rz (i : Index) (n : Nat) :
          (Min47.compose U e).map (R.r.Z i n) = j.map (M.r.Z (copy tR i) n) :=
        (congrFun (congrFun base0.Z i) n).symm
      change Origin j M.r (tR ++ t) ((Min47.compose U e).map (Min47.exterior R.r s b k))
      unfold Min47.exterior
      split
      · exact (orig _ _).mono t
      · unfold Data.rows
        split
        · rename_i i m
          have w (z : Index) : J.In (copy t z) := (inside [z] (by simp [Increasing])).2 _ (by simp)
          rcases out.1 i (List.mem_of_getElem? m) with side|side
          · refine .inr (.inr (.inl ⟨_,k,.inl fun z => ?_,rx i k⟩))
            rw [copy_append,reflects]
            exact Lean.Grind.Preorder.lt_of_le_of_lt side (w z).1
          · refine .inr (.inr (.inl ⟨_,k,.inr fun z => ?_,rx i k⟩))
            rw [copy_append,reflects]
            exact Lean.Grind.Preorder.lt_of_lt_of_le (w z).2 side
        · exact .inl (map_zero _)
      · unfold Data.rows
        split
        · rename_i i m
          have left : i ≤ J.a := out.2 i (List.mem_of_getElem? m)
          refine .inr (.inr (.inl ⟨_,k,.inl fun z => ?_,rx i k⟩))
          rw [copy_append,reflects]
          have w : J.In (copy t z) := (inside [z] (by simp [Increasing])).2 _ (by simp)
          exact Lean.Grind.Preorder.lt_of_le_of_lt left w.1
        · exact .inl (map_zero _)
      · unfold Data.rows
        split
        · rename_i i m
          have left : i ≤ J.a := out.2 i (List.mem_of_getElem? m)
          refine .inr (.inr (.inr ⟨_,k,fun z => ?_,rz i k⟩))
          rw [copy_append,reflects]
          have on := inside [z] (by simp [Increasing])
          have w : J.In (copy t z) := on.2 _ (by simp)
          exact Lean.Grind.Preorder.lt_of_le_of_lt left w.1
        · exact .inl (map_zero _)

end Source

section Sweep
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat}

/-- For the actual sweep, the fixed data of the minimized program are raw
older or current tuples of the coherent trajectory. Current tuples occur
only strictly before every surviving position, in traversal order. -/
theorem Placed.source (P : Placed s l c v iv J deg) :
    ∃ (j : Map F P.N.F) (t : List Bool),
      (∀ i, P.N.r.color i = (input s l c v).color (copy t i)) ∧
      (∀ i n, P.N.r.X i n = j.map ((input s l c v).X (copy t i) n)) ∧
      (∀ i n, P.N.r.Z i n = j.map ((input s l c v).Z (copy t i) n)) ∧
      ∀ a k, P.N.r.base a k = 0 ∨
        (∃ i n, ((∀ x, i < copy t x) ∨ ∀ x, copy t x < i) ∧
          P.N.r.base a k = j.map ((input s l c v).X i n)) ∨
        ∃ i n, (∀ x, i < copy t x) ∧ P.N.r.base a k = j.map ((input s l c v).Z i n) := by
  obtain ⟨j,t,rows,orig⟩ := Reach.source P.reach (identityMap P.N.F)
  have k := rows []
  rw [List.append_nil] at k
  refine ⟨j,P.address ++ t,fun i => ?_,fun i n => ?_,fun i n => ?_,fun a n => ?_⟩
  · have e := congrFun k.color i
    simp only [transport] at e
    rw [copy_append]
    exact e.symm
  · have e := congrFun (congrFun k.X i) n
    simp only [transport] at e
    rw [copy_append]
    exact e.symm
  · have e := congrFun (congrFun k.Z i) n
    simp only [transport] at e
    rw [copy_append]
    exact e.symm
  rcases orig a n with z|⟨b,m,z⟩|⟨i,m,b,z⟩|⟨i,m,b,z⟩
  · exact .inl z
  · refine .inl (z.trans (map_zero j))
  · refine .inr (.inl ⟨copy P.address i,m,?_,z⟩)
    rcases b with b|b
    · exact .inl fun x => by rw [copy_append,reflects]; exact b x
    · exact .inr fun x => by rw [copy_append,reflects]; exact b x
  · refine .inr (.inr ⟨copy P.address i,m,fun x => ?_,z⟩)
    rw [copy_append,reflects]
    exact b x

end Sweep
section Cells
open Lean.Grind.Preorder
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

/-- The window from the left end of the working range to the reserve.
It contains every reference and ends before every reserve block. -/
def front (D : Ready P) : Window :=
  ⟨D.V.J.a,D.blocks.plan.reserve.a,
    Lean.Grind.Preorder.lt_trans D.blocks.plan.rIn.1 (Lean.Grind.Preorder.lt_trans D.blocks.plan.refs.lt D.blocks.plan.rb)⟩

theorem front_ref (D : Ready P) (b : B) : (front D).In (D.blocks.plan.ref b) :=
  ⟨Lean.Grind.Preorder.lt_trans D.blocks.plan.rIn.1 (D.blocks.plan.reference b).1.1,
    Lean.Grind.Preorder.lt_trans (D.blocks.plan.reference b).1.2 D.blocks.plan.rb⟩

theorem front_before (D : Ready P) (k : Option Index) :
    (front D).b ≤ (D.blocks.plan.block k).a :=
  Lean.Grind.Preorder.le_of_lt (D.blocks.plan.reserved k).1

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Normalization at every point of every copied cell, including new
points in an ordered-field extension with polynomial IVT. The divisors are
read from the fixed references, which precede every reserve block. The
normalized table has unit reference coordinates, inverse identities,
positive coordinates and pair growth on `front`. -/
theorem Ready.normal_decoded (D : Ready P) (f : Map P.N.F K)
    (k : Option Index) (ys : List K) (dec : D.Decoded f k ys) :
      ∃ a : Fin P.m → K,
        (∀ i, Fiber.Unique (D.θ i) (env (transport f P.N.r []) ys []) (a i)) ∧
        (∀ b i, 0 < divisors (data (transport f P.N.r [])) P.layout a D.blocks.plan.ref b i) ∧
        Normalized (data (transport f P.N.r [])) P.layout (front D) D.blocks.plan.ref
          (fun b => divideRows (divisors (data (transport f P.N.r [])) P.layout a
            D.blocks.plan.ref b) (P.layout.readD b a))
          (fun b => scaleCols (divisors (data (transport f P.N.r [])) P.layout a
            D.blocks.plan.ref b) (P.layout.readB b a)) := by
  obtain ⟨a,un,_,_,works⟩ := dec
  have w := works (front D) (front_before D k)
  let d := data (transport f P.N.r [])
  let u := divisors d P.layout a D.blocks.plan.ref
  have pos (b : B) : ∀ i, 0 < u b i := by
    have t := (w.column (D.blocks.plan.ref b) (front_ref D b)).2
    have e : d.color (D.blocks.plan.ref b) = b := (D.blocks.plan.reference b).2
    rw [e] at t
    exact t
  have nz (b : B) (i : Fin (P.layout.dim b)) : u b i ≠ 0 :=
    Lean.Grind.Preorder.ne_of_gt (pos b i)
  refine ⟨a,un,pos,fun b => inverse _ (nz b) _ _ (w.inverse b),
    fun b => reference _ _ (nz b),?_,?_⟩
  · intro i hi
    refine ⟨(recover _ (nz _) _ _ _).trans (w.column i hi).1,fun j => ?_⟩
    rw [divide_eval]
    exact Lean.Grind.OrderedRing.mul_pos
      (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr (pos _ j)) ((w.column i hi).2 j)
  exact fun i j x y t e => growth _ (pos _) _ _ _ (w.pair i j x y t e)

end Cells
end EH26.Frame.Review49
