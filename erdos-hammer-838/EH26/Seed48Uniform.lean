module

public import EH26.Seed48Pairs

/-! Obtain the common sign and integer comparison laws for every color
from ordinary ordered-field indiscernibility of the raw rows. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Min47 Det48 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {n : Nat}
variable (d : Gap45.Data C F) (terms : Fin n → Term)

abbrev Color (b : C) := { i : Index // d.color i = b }
def columns (b : C) (x : Color d b) := col d terms x.val

theorem at_row (xs : List Index) (i : Nat) (x : Index) (h : xs[i]? = some x)
    (p : Term) :
    (Subst.term (fun l _ j => if l = 0 then .var 0 i j else .var 1 i j) p).eval
      (ops F) (raw d xs) = p.eval (ops F) (fun l _ k => if l = 0 then d.X x k else d.Z x k) := by
  apply Subst.eval
  intro l u j
  dsimp only
  split <;> simp [Term.eval,raw,Gap45.Data.ctx,Gap45.Data.rows,h]

theorem aligned (b : C) (xs ys : List (Color d b)) (len : xs.length = ys.length) :
    Aligned (raw d (xs.map Subtype.val)) (raw d (ys.map Subtype.val))
      (xs.map (columns d terms b)) (ys.map (columns d terms b)) := by
  suffices ∀ (as bs : List (Color d b)) (k : Nat), as.length = bs.length →
      (∀ i, xs[k+i]? = as[i]?) → (∀ i, ys[k+i]? = bs[i]?) →
      Aligned (raw d (xs.map Subtype.val)) (raw d (ys.map Subtype.val))
        (as.map (columns d terms b)) (bs.map (columns d terms b)) from
    this xs ys 0 len (by simp) (by simp)
  intro as
  induction as with
  | nil =>
    intro bs k l _ _
    have : bs = [] := by simpa using l.symm
    subst bs; exact .nil
  | cons a as ih =>
    intro bs k l u v
    cases bs with
    | nil => simp at l
    | cons b bs =>
      refine .cons ?_ (ih bs (k+1) (Nat.succ.inj l) ?_ ?_)
      · intro j
        have x : (xs.map Subtype.val)[k]? = some a.val := by
          rw [List.getElem?_map]; simp [show xs[k]? = some a from u 0]
        have y : (ys.map Subtype.val)[k]? = some b.val := by
          rw [List.getElem?_map]; simp [show ys[k]? = some b from v 0]
        exact ⟨_,at_row d _ _ _ x (terms j),at_row d _ _ _ y (terms j)⟩
      · intro i; rw [show k+1+i=k+(i+1) by omega,u]; rfl
      · intro i; rw [show k+1+i=k+(i+1) by omega,v]; rfl

def Coherent :=
  ∀ xs ys, Increasing xs → Increasing ys → xs.map d.color = ys.map d.color →
    Same (raw d xs) (raw d ys)

theorem same (coh : Coherent d) (b : C) (xs ys : List (Color d b))
    (len : xs.length = ys.length) (a : xs.Pairwise (· < ·)) (c : ys.Pairwise (· < ·)) :
    Same (raw d (xs.map Subtype.val)) (raw d (ys.map Subtype.val)) := by
  apply coh _ _ (List.pairwise_map.mpr a) (List.pairwise_map.mpr c)
  have eq (zs : List (Color d b)) :
      (zs.map Subtype.val).map d.color = List.replicate zs.length b := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp,?_⟩
    intro z m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.property
  rw [eq,eq,len]

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem signs (coh : Coherent d) (b : C) : SameSigns (columns d terms b) := by
  intro rows xs ys l r x y t ht
  have len := l.trans r.symm
  exact (Pair.z.lt ((Pair.sg t ht).mul (minor_pair (aligned d terms b xs ys len) rows))
    (same d coh b xs ys len x y)).mp

omit [Lean.Grind.OrderedRing F] in
theorem cross (coh : Coherent d) (b : C) : SameCross (columns d terms b) := by
  intro rows t ht A B _ l x y r u v w z h k c
  have eq := same d coh b _ _ (by simp) h k
  simp only [List.map_append,List.map_cons] at eq
  have al := aligned d terms b (A ++ l::x::y::r::B) (A ++ u::v::w::z::B) (by simp)
  simp only [List.map_append,List.map_cons] at al
  obtain ⟨pre,mid⟩ := divide _ _ _ al
  cases mid with | cons a mid =>
   cases mid with | cons b' mid =>
    cases mid with | cons c' mid =>
     cases mid with | cons d' post =>
      have ac := (Pair.sg t ht).mul (minor_pair (join pre (.cons a (.cons c' post))) rows)
      have bd := (Pair.sg t ht).mul (minor_pair (join pre (.cons b' (.cons d' post))) rows)
      have ab := (Pair.sg t ht).mul (minor_pair (join pre (.cons a (.cons b' post))) rows)
      have cd := (Pair.sg t ht).mul (minor_pair (join pre (.cons c' (.cons d' post))) rows)
      have test := ((ab.mul cd).scale c).lt (ac.mul bd) eq
      exact fun bound => not_lt.mp
        (fun lt => (not_lt.mpr bound) (test.mpr lt))

end EH26.Frame.Seed48
