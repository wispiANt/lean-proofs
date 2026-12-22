module

public import EH26.FrameProject

/-! Simultaneous projection of all option blocks from a joint lift. -/

@[expose] public section
namespace EH26.Frame.Linear
open Lean.Grind Std

variable {G M C : Type} [IntModule G] [IntModule M]

omit [IntModule G] [IntModule M] in
theorem split {xs : List G} {a b : List M} (len : xs.length = (a ++ b).length) :
    ∃ u v, xs = u ++ v ∧ u.length = a.length ∧ v.length = b.length := by
  rw [List.length_append] at len
  exact ⟨xs.take a.length,xs.drop a.length,(List.take_append_drop _ _).symm,
    by rw [List.length_take]; omega,by rw [List.length_drop]; omega⟩

theorem block (cs : List C) (f : C → List M) {xs : List G}
    (len : xs.length = (cs.flatMap f).length) (c : C) (mem : c ∈ cs) :
    ∃ z, Project xs (cs.flatMap f) z (f c) := by
  induction cs generalizing xs with
  | nil => contradiction
  | cons b cs ih =>
    rw [List.flatMap_cons] at len ⊢
    obtain ⟨u,v,rfl,lu,lv⟩ := split len
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨u,Project.head lu⟩
    obtain ⟨z,h⟩ := ih lv m
    exact ⟨z,(Project.tail lu lv).trans h⟩

structure Bundle (cs : List C) (a b : C → List M) (zs : List G) where
  col : C → List G
  common : C → List G
  first : ∀ c ∈ cs, Project zs (cs.flatMap (fun i => a i ++ b i)) (col c) (a c)
  second : ∀ c ∈ cs, Project zs (cs.flatMap (fun i => a i ++ b i)) (common c) (b c)
theorem bundles (cs : List C) (a b : C → List M) (zs : List G)
    (len : zs.length = (cs.flatMap (fun i => a i ++ b i)).length) :
    Nonempty (Bundle cs a b zs) := by
  let all := cs.flatMap fun i => a i ++ b i
  have atColor (c : C) : ∃ p : List G × List G, c ∈ cs →
      Project zs all p.1 (a c) ∧ Project zs all p.2 (b c) := by
    by_cases m : c ∈ cs
    · obtain ⟨z,h⟩ := block cs (fun i => a i ++ b i) len c m
      obtain ⟨u,v,rfl,lu,lv⟩ := split h.1
      exact ⟨(u,v),fun _ => ⟨h.trans (Project.head lu),h.trans (Project.tail lu lv)⟩⟩
    exact ⟨([],[]),fun t => False.elim (m t)⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice atColor
  exact ⟨⟨fun c => (p c).1,fun c => (p c).2,fun c m => (hp c m).1,fun c m => (hp c m).2⟩⟩

variable [LT G] [LT M] {xs u v : List G} {ys u' v' : List M}
  {cs : List C} {a b : C → List M}

theorem Bundle.project {zs : List G} (B : Bundle cs a b zs)
    (len : zs.length = (cs.flatMap (fun c => a c ++ b c)).length)
    (all : cone (zs ++ (xs ++ (u ++ v))) =
      cone (cs.flatMap (fun c => a c ++ b c) ++ (ys ++ (u' ++ v'))))
    (old : xs.length = ys.length) (past : u.length = u'.length)
    (common : v.length = v'.length) (c : C) (mem : c ∈ cs) :
    cone (xs ++ (B.col c ++ (u ++ B.common c))) =
      cone (ys ++ (a c ++ (u' ++ b c))) := by
  have left := Project.head (c:=xs ++ (u ++ v)) (d:=ys ++ (u' ++ v')) len
  have uv : (u ++ v).length = (u' ++ v').length := by simp [past,common]
  have right := Project.tail (c:=xs ++ (u ++ v)) (d:=ys ++ (u' ++ v')) len
    (by simp only [List.length_append,old,past,common])
  have prev := right.trans ((Project.tail old uv).trans (Project.head past))
  exact ((right.trans (Project.head old)).append
    ((left.trans (B.first c mem)).append (prev.append (left.trans (B.second c mem))))).same all

end EH26.Frame.Linear
