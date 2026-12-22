module

public import EH26.Option50Common
public import EH26.Option50Realize

/-! The full pivot comparison for the raw packet.
The vector order agrees with Cert50.Scheme.Pivots. Comparisons include
arbitrarily many observations and earlier positions together. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable {V : Type} [Lean.Grind.Field V] [LT V] [LE V] [LawfulOrderLT V]
  [IsLinearOrder V] [Lean.Grind.OrderedRing V]

open Natural Cert50 Linear

private theorem prefixes {ps qs : List Index} {xs ys : List Index}
    (eq : ps.map P.N.r.color = qs.map P.N.r.color)
    (sub : ps.zip qs ⊆ xs.zip ys)
    (a b : Index → List (Group V))
    (h : ∀ i j, (i,j) ∈ xs.zip ys → i ∈ ps → P.N.r.color i = P.N.r.color j → a i = b j) :
    ps.reverse.flatMap a = qs.reverse.flatMap b := by
  induction ps generalizing qs with
  | nil =>
    have u : qs = [] := by simpa using eq.symm
    simp [u]
  | cons i ps ih =>
    cases qs with
    | nil => simp at eq
    | cons j qs =>
      obtain ⟨u,v⟩ := List.cons.inj eq
      rw [List.reverse_cons,List.reverse_cons,List.flatMap_append,List.flatMap_append,
        ih v (fun _ m => sub (.tail _ m)) (fun _ _ m n => h _ _ m (.tail _ n))]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
        h i j (sub (.head _)) (.head _) u]

theorem Comparison.earlier {D : Ready P} {samples ps qs fs gs : List Index} {i j : Index}
    {f φ : Map P.N.F K} {g h : Map K V}
    (m : Comparison D (Profile50.left D samples) (Profile50.right D)
      (ps ++ i::fs) (qs ++ j::gs) i (P.N.r.color j) f φ g h)
    (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (x : Increasing (ps ++ i::fs)) (p : ps.map P.N.r.color = qs.map P.N.r.color) :
    (earlierU D f ps).map (Cert50.embedded g).apply =
      (earlierU D f qs).map (Cert50.embedded h).apply := by
  have len : ps.length = qs.length := by simpa using congrArg List.length p
  have sub : ps.zip qs ⊆ (ps ++ i::fs).zip (qs ++ j::gs) := by
    rw [List.zip_append len]; exact fun _ => List.mem_append_left _
  rw [earlierU,earlierU,List.map_flatMap,List.map_flatMap]
  exact prefixes (P:=P) p sub _ _ (fun u v uv hu eq =>
    m.old_eq ivK (ref_mem D samples) uv ((List.pairwise_append.mp x).2.2 u hu i (.head _)) eq)

def lower (D : Ready P) (f : Map P.N.F K) (samples : List Index)
    (fixed : List (Nat × Nat)) (T : Tests) (back : Bool) :=
  marks T back (copyTape f ∘ Profile50.word D (Profile50.packet D samples fixed))

theorem pivots (D : Ready P) (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (samples : List Index) (ok : ∀ i ∈ samples, D.blocks.plan.refs.In i)
    (fixed : List (Nat × Nat)) (T : Tests) (back : Bool) (coeff : Polys P)
    {ps qs fs gs : List Index} {i j : Index} {f φ : Map P.N.F K}
    (shift : Shift D i (P.N.r.color j) f φ)
    (x : Increasing (ps ++ i::fs)) (y : Increasing (qs ++ j::gs))
    (p : ps.map P.N.r.color = qs.map P.N.r.color)
    (q : fs.map P.N.r.color = gs.map P.N.r.color) :
    let obs := lower D f samples fixed T back
    let a := obs (ps ++ i::fs)
    let b := obs (qs ++ j::gs)
    a.map Prod.fst = b.map Prod.fst ∧
    cone (nonzero a ++ (vector (optionU D φ i (P.N.r.color j)) ++
      (earlierU D f ps ++ qValues D coeff φ))) =
    cone (nonzero b ++ (vector (localU D f j) ++ (earlierU D f qs ++ qValues D coeff f))) := by
  intro obs a b
  have legal := Profile50.legal D samples ok
  have len : ps.length = qs.length := by simpa using congrArg List.length p
  have len' : fs.length = gs.length := by simpa using congrArg List.length q
  obtain ⟨U,g,z⟩ := align D ivK φ f (expanded_order D legal x i (P.N.r.color j))
    (Profile50.ordered_word D legal y) (expanded_eq D x p q)
  have m : Comparison D (Profile50.left D samples) (Profile50.right D)
      (ps ++ i::fs) (qs ++ j::gs) i (P.N.r.color j) f φ g (diagonal U) :=
    ⟨legal,by simp [len,len'],shift,z⟩
  obtain ⟨signs,values⟩ := m.marks _ (Profile50.packet_valid D samples fixed) T back
  have pos : (i,j) ∈ (ps ++ i::fs).zip (qs ++ j::gs) := by
    rw [List.zip_append len]
    exact List.mem_append_right _ (.head _)
  have pivot : (vector (optionU D φ i (P.N.r.color j))).map (Cert50.embedded g).apply =
      (vector (localU D f j)).map (Cert50.embedded (diagonal U)).apply := by
    have e := m.weights_eq (ref_mem D samples) pos (P.N.r.color j)
    rw [altered,if_pos rfl] at e
    exact e
  have obsEq : (nonzero a).map (Cert50.embedded g).apply =
      (nonzero b).map (Cert50.embedded (diagonal U)).apply := values
  refine ⟨signs,?_⟩
  apply Eq.trans ((Cert50.embedded g).type_eq _).symm
  apply Eq.trans _ ((Cert50.embedded (diagonal U)).type_eq _)
  simp only [List.map_append,obsEq,pivot,m.earlier ivK x p,m.q (U.ivt ivK) coeff]

end EH26.Frame.Option50
