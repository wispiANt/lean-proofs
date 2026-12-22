module

public import EH26.Move49Link

/-! Transport the generated fields. The graph picks a root and the
transported polynomial proves membership in the target field. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {r : World C F} {vs : List F} {σ : Auto r.color} {p q : Index → Prop}

theorem named {x : F} (h : cutField r p x) (vs : List F) :
    ∃ l, Defined (env r vs l) x := by
  obtain ⟨s,_,a,ha⟩ := support (data r) p x h
  obtain ⟨g,k⟩ := reindex r vs s (positions s) (fun _ m => m)
  have e := k id
  rw [List.map_id,image_id] at e
  exact ⟨_,Subst.apply (Subst.lift g) a,fun z =>
    (Subst.holds (Subst.extend_ok e (fun (_ _ : Fin 1) => z)) a).trans (ha z)⟩

theorem exists_link {x : F} (h : cutField r p x) (vs : List F) (σ : Auto r.color) :
    ∃ y, Link r vs σ x y := by
  obtain ⟨l,g,u⟩ := named h vs
  refine ⟨endpoint g (env r vs (l.map σ.toFun)),l,graph g,?_,Cells.Fiber.graph_ok _ _⟩
  intro z
  rw [Cells.Fiber.graph_ok,Cells.Fiber.value u]

private theorem roots {x y : F} (good : Good r vs) (xy : Link r vs σ x y)
    (l : List F) (h : ∀ a ∈ l, ∃ b, cutField r q b ∧ Link r vs σ a b) :
    ∃ t, (∀ b ∈ t, cutField r q b) ∧ (P.H l = 0 ↔ P.H t = 0) ∧
      Link r vs σ (ev l x) (ev t y) := by
  induction l with
  | nil => exact ⟨[],by simp, Iff.rfl,by rw [ev_nil,ev_nil]; exact Link.zero⟩
  | cons a l ih =>
    obtain ⟨⟨b,m,e⟩,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨t,k,n,v⟩ := ih rest
    refine ⟨b::t,List.forall_mem_cons.mpr ⟨m,k⟩,?_,e.add (xy.mul v)⟩
    rw [P.split_zero,P.split_zero]
    exact and_congr (Link.compare good e Link.zero).1 n

theorem fieldMove (good : Good r vs) (cut : ∀ i, p i → q (σ.toFun i))
    {x : F} (hx : cutField r p x) : ∃ y, cutField r q y ∧ Link r vs σ x y := by
  let K := fun a => cutField r p a ∧ ∃ b, cutField r q b ∧ Link r vs σ a b
  have cp : Closed (cutField r p) := closed _
  have cq : Closed (cutField r q) := closed _
  have cl : Closed K := by
    refine ⟨fun z => ⟨cp.int z,_,cq.int z,Link.int z⟩,?_,?_,?_⟩
    · rintro a b ⟨ma,u,mu,l⟩ ⟨mb,v,mv,k⟩
      exact ⟨cp.add _ _ ma mb,_,cq.add _ _ mu mv,l.add k⟩
    · rintro a b ⟨ma,u,mu,l⟩ ⟨mb,v,mv,k⟩
      exact ⟨cp.mul _ _ ma mb,_,cq.mul _ _ mu mv,l.mul k⟩
    intro l h nz a e
    have ma := cp.root l (fun z m => (h z m).1) nz a e
    obtain ⟨b,link⟩ := exists_link ma vs σ
    obtain ⟨t,m,n,v⟩ := roots good link l (q:=q) (fun z u => (h z u).2)
    exact ⟨ma,b,cq.root t m (mt n.mpr nz) b ((Link.compare good v Link.zero).1.mp e),link⟩
  refine (hx K cl ?_).2
  rintro a h
  refine ⟨mem h,?_⟩
  rcases h with ⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨i,m,j,rfl⟩
  · exact ⟨_,mem (.inl ⟨i,j,rfl⟩),Link.term [] (.var 3 i j)⟩
  · exact ⟨_,mem (.inr (.inl ⟨σ.toFun i,j,rfl⟩)),Link.term [i] (.var 1 0 j)⟩
  · exact ⟨_,mem (.inr (.inr ⟨σ.toFun i,cut i m,j,rfl⟩)),Link.term [i] (.var 2 0 j)⟩

end EH26.Frame.Move49
