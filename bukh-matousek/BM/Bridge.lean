module

public import BM.Rational

@[expose] public section

/-! Passing between rational Cauchy presentations in the statement and
the quotient field used by the decision proof. -/
namespace BM.Rational
open EH26.Sweep.Scalar.Field.Uni
open Std
noncomputable section
variable {k d : Nat}

def pointOf (x : Fin d → RealCode) : Point d :=
  fun j => R.ofSeq ⟨(x j).val,(x j).cauchy⟩

theorem presents (x : Point d) : ∃ y, pointOf y = x := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice (fun i => R.rep (x i))
  exact ⟨fun j => ⟨(a j).val,(a j).ok⟩,funext fun j => (h j).symm⟩

theorem Poly.limit (xs : List (Fin d → RealCode)) (p : Poly k d) :
    ∃ a : Seq, p.eval (xs.map pointOf) = R.ofSeq a ∧ ∀ n, p.sample xs n = a.val n := by
  induction p with
  | rat r => exact ⟨Seq.const r,rfl,fun _ => rfl⟩
  | coord i j =>
    simp only [eval,sample,List.getElem?_map]
    cases xs[i.val]? with
    | none => exact ⟨Seq.const 0,rfl,fun _ => rfl⟩
    | some x => exact ⟨⟨(x j).val,(x j).cauchy⟩,rfl,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha,fa⟩ := hp
    obtain ⟨b,hb,fb⟩ := hq
    exact ⟨a.add b,by rw [eval,ha,hb]; rfl,fun n => by rw [sample,fa,fb]; rfl⟩
  | mul p q hp hq =>
    obtain ⟨a,ha,fa⟩ := hp
    obtain ⟨b,hb,fb⟩ := hq
    exact ⟨a.mul b,by rw [eval,ha,hb]; rfl,fun n => by rw [sample,fa,fb]; rfl⟩

theorem strict (xs : List (Fin d → RealCode)) (p q : Poly k d) :
    below xs p q ↔ p.eval (xs.map pointOf) < q.eval (xs.map pointOf) := by
  obtain ⟨a,ha,fa⟩ := p.limit xs
  obtain ⟨b,hb,fb⟩ := q.limit xs
  simp only [below,ha,hb,fa,fb]
  rfl

theorem Formula.limit (xs : List (Fin d → RealCode)) (p : Formula k d) :
    p.test xs ↔ p.eval (xs.map pointOf) := by
  induction p <;> simp_all only [test,eval,strict] <;> grind

def indexed {X : Type} (a : Input) (P : Predicate a.dim → List X → Prop) :=
  ∀ n : Nat, ∃ N : Nat, ∀ xs : List X, xs.length = N →
    ∃ is : List (Fin xs.length), is.Pairwise (· < ·) ∧ is.length = n ∧
      ∃ p ∈ a.family, ∀ js : List (Fin (is.map xs.get).length),
        js.Pairwise (· < ·) → js.length = p.arity → P p (js.map (is.map xs.get).get)

theorem indexed_iff {X : Type} (a : Input) (P : Predicate a.dim → List X → Prop) :
    indexed a P ↔ ES Predicate.arity P a.family := by
  constructor
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,?_⟩
    intro xs l
    obtain ⟨is,s,k,p,hp,t⟩ := H xs l
    obtain ⟨sub,len⟩ := (indices xs (is.map xs.get) n).mpr ⟨is,s,k,rfl⟩
    refine ⟨_,sub,len,p,hp,?_⟩
    intro ys u v
    obtain ⟨js,j,b,rfl⟩ := (indices _ _ _).mp ⟨u,v⟩
    exact t js j b
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,?_⟩
    intro xs l
    obtain ⟨ys,u,v,p,hp,t⟩ := H xs l
    obtain ⟨is,s,k,rfl⟩ := (indices _ _ _).mp ⟨u,v⟩
    refine ⟨is,s,k,p,hp,?_⟩
    intro js j b
    exact t _ (List.map_getElem_sublist j) (by simpa using b)

theorem presentation (a : Input) : a.erdosSzekeres ↔ a.isES := by
  change indexed a (fun p xs => p.body.test xs) ↔ indexed a (fun p xs => p.body.eval xs)
  rw [indexed_iff,indexed_iff]
  constructor
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,fun xs len => ?_⟩
    have surj : ∀ l : List (Point a.dim), ∃ ys : List (Fin a.dim → RealCode), ys.map pointOf = l := by
      intro l
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons x l ih =>
        obtain ⟨y,rfl⟩ := presents x
        obtain ⟨ys,rfl⟩ := ih
        exact ⟨y::ys,rfl⟩
    obtain ⟨ys,rfl⟩ := surj xs
    obtain ⟨s,sub,k,p,hp,t⟩ := H ys (by simpa using len)
    refine ⟨_,sub.map pointOf,by simpa using k,p,hp,fun u hu lu => ?_⟩
    obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp hu
    exact (p.body.limit v).mp (t v hv (by simpa using lu))
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,fun xs len => ?_⟩
    obtain ⟨s,sub,k,p,hp,t⟩ := H (xs.map pointOf) (by simpa using len)
    obtain ⟨ys,ss,rfl⟩ := List.sublist_map_iff.mp sub
    exact ⟨ys,ss,by simpa using k,p,hp,fun u hu lu =>
      (p.body.limit u).mpr (t _ (hu.map pointOf) (by simpa using lu))⟩

end
end BM.Rational
