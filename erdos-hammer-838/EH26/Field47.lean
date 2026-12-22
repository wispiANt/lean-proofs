module

public import EH26.Field47Roots

/-! The least Fiber.Closed set on the cut generators has
only finitely supported elements. Unite supports of the coefficients
before applying the numbered-root construction. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Field47
open Std Trajectory Gap45 Cells.Fiber EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]
  (d : Data C F) (cut : Index → Prop)

private theorem row_ref (s t : List Index) (h : s ⊆ t) (v : Index → Nat → F) (i j : Nat)
    (e : Env F) (l : Nat) (read : ∀ n, e l n j = Data.rows v t n j) :
    ∃ u : Term, u.eval (ops F) e = Data.rows v s i j := by
  cases k : s[i]? with
  | none => exact ⟨.int 0,by simp [Term.eval,Subst.zero,Data.rows,k]⟩
  | some x =>
    obtain ⟨n,m⟩ := List.getElem?_of_mem (h (List.mem_of_getElem? k))
    exact ⟨.var l n j,by simp [Term.eval,read,Data.rows,m,k]⟩

theorem enlarge {s t : Support} (xs : s.xs ⊆ t.xs) (zs : s.zs ⊆ t.zs)
    {x : F} (h : d.Defines s x) : d.Defines t x := by
  have entry (l i j : Nat) : ∃ u : Term,
      u.eval (ops F) (d.ctx t []) = d.ctx s [] l i j := by
    match l with
    | 0 | 1 | _+6 => exact ⟨.int 0,Subst.zero⟩
    | 2 => exact ⟨.var 2 i j,rfl⟩
    | 3 => exact row_ref _ _ xs d.X i j _ 3 (fun _ => rfl)
    | 4 => exact row_ref _ _ zs d.X i j _ 4 (fun _ => rfl)
    | 5 => exact row_ref _ _ zs d.Z i j _ 5 (fun _ => rfl)
  let f : Env Term := fun l i j => (entry l i j).choose
  have r : Subst.Realizes f (d.ctx t []) (d.ctx s []) := fun l i j => (entry l i j).choose_spec
  obtain ⟨p,hp⟩ := h
  exact ⟨Subst.apply (Subst.lift f) p,fun z =>
    (Subst.holds (Subst.extend_ok r (fun (_ _ : Fin 1) => z)) p).trans (hp z)⟩

def HasSupport (x : F) := ∃ s : Support, (∀ i ∈ s.zs, cut i) ∧ d.Defines s x

theorem unite (l : List F) (h : ∀ x ∈ l, HasSupport d cut x) :
    ∃ t : Support, (∀ i ∈ t.zs, cut i) ∧ ∀ x ∈ l, d.Defines t x := by
  induction l with
  | nil => exact ⟨⟨[],[]⟩,by simp⟩
  | cons x l ih =>
    obtain ⟨⟨s,m,defn⟩,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨t,n,defs⟩ := ih rest
    refine ⟨⟨s.xs ++ t.xs,s.zs ++ t.zs⟩,
      fun i hi => (List.mem_append.mp hi).elim (m i) (n i),List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact enlarge d (fun _ k => List.mem_append_left _ k)
        (fun _ k => List.mem_append_left _ k) defn
    · exact fun y hy => enlarge d (fun _ k => List.mem_append_right _ k)
        (fun _ k => List.mem_append_right _ k) (defs y hy)

theorem raw_support (a : F) (h : raw d.X d.Z d.fixed cut a) : HasSupport d cut a := by
  rcases h with ⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨i,m,j,rfl⟩
  · exact ⟨⟨[],[]⟩,by simp,term_def _ (.var 2 i j)⟩
  · exact ⟨⟨[i],[]⟩,by simp,term_def _ (.var 3 0 j)⟩
  · exact ⟨⟨[],[i]⟩,by simpa using m,term_def _ (.var 5 0 j)⟩

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem supports_closed : Closed (HasSupport d cut) := by
  refine ⟨fun z => ⟨⟨[],[]⟩,by simp,term_def _ (.int z)⟩,?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨s,m,t⟩ := unite d cut [a,b] (by simp [ha,hb])
    exact ⟨s,m,add_def (e:=d.ctx s []) (t a (by simp)) (t b (by simp))⟩
  · intro a b ha hb
    obtain ⟨s,m,t⟩ := unite d cut [a,b] (by simp [ha,hb])
    exact ⟨s,m,mul_def (e:=d.ctx s []) (t a (by simp)) (t b (by simp))⟩
  · intro l h nz x zero
    obtain ⟨s,m,t⟩ := unite d cut l h
    exact ⟨s,m,(defined_closed (d.ctx s [])).root l t nz x zero⟩

theorem support : Supported d cut (field d cut) :=
  fun _ h => h _ (supports_closed d cut) (raw_support d cut)

theorem supportP : Supported (assign d) (assign d).p (assign d).Lp := support d d.p
theorem supportQ : Supported (assign d) (assign d).q (assign d).Lq := support d d.q

end EH26.Frame.Field47
