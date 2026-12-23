module

public import InducedPlanar.Links

@[expose] public section

open SimpleGraph List
namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V} {m : Prop} {v x y z a b c : V}

/-- The endpoints have at most two common neighbors. -/
def Thin (G : SimpleGraph V) (v a : V) :=
  ∃ x y, ∀ t, G.Adj v t → G.Adj a t → t = x ∨ t = y

def Sun (G : SimpleGraph V) (v : V) :=
  ∃ x y z a b c, [x,y,z,a,b,c].Nodup ∧
    (∀ t, G.Adj v t ↔ t = x ∨ t = y ∨ t = z ∨ t = a ∨ t = b ∨ t = c) ∧
    G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    G.Adj a x ∧ G.Adj a y ∧ G.Adj b y ∧ G.Adj b z ∧ G.Adj c z ∧ G.Adj c x ∧
    Thin G v a ∧ Thin G v b ∧ Thin G v c ∧
    ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj c a

set_option maxHeartbeats 2000000 in
private theorem sun6 {p q r s t w : V}
    (hp : G.IsWagnerPlanar) (hf : G.IsInducedSubgraphFree (fan m))
    (hn : [p,q,r,s,t,w].Nodup) (ch : Closed G [p,q,r,s,t,w])
    (hx : ∀ u, u ∈ [p,q,r,s,t,w] ↔ G.Adj v u) : Sun G v := by
  have h := check6 hp hf hn ch (fun a => (hx a).mp)
  have chain := isChain_cons_append_singleton_iff_forall₂.mpr
    (show Forall₂ G.Adj [p,q,r,s,t,w] [q,r,s,t,w,p] from ch)
  simp only [cons_append,nil_append,isChain_cons_cons] at chain
  simp only [nodup_cons,mem_cons,mem_nil_iff,not_false_eq_true,and_true,not_or] at hn
  simp only [mem_cons,mem_nil_iff,or_false] at hx
  have sym (i j : V) (e : G.Adj i j) : G.Adj j i := e.symm
  have ir (i : V) : ¬ G.Adj i i := G.loopless.irrefl i
  rcases h with h|h
  · refine ⟨p,r,t,q,s,w,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨p,r,?_⟩,⟨r,t,?_⟩,⟨t,p,?_⟩,?_,?_,?_⟩
    · simp only [nodup_cons,mem_cons,mem_nil_iff,nodup_nil]; grind
    · intro i; specialize hx i; grind
    all_goals grind only
  refine ⟨q,s,w,r,t,p,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨q,s,?_⟩,⟨s,w,?_⟩,⟨w,q,?_⟩,?_,?_,?_⟩
  · simp only [nodup_cons,mem_cons,mem_nil_iff,nodup_nil]; grind
  · intro i; specialize hx i; grind
  all_goals grind only

theorem highSun [Fintype V] [DecidableRel G.Adj]
    (hp : G.IsWagnerPlanar) (hf : G.IsInducedSubgraphFree (fan m))
    (h : High G v) : G.degree v = 6 ∧ Sun G v := by
  obtain ⟨hd,l,hl,hn,ch,hx⟩ := h
  match l with
  | p::q::r::s::t::w::u::o::tail =>
    exact (check8 hp hf hn ch (fun i => (hx i).mp)).elim
  | [p,q,r,s,t,w,u] =>
    exact (check7 hp hf hn ch (fun i => (hx i).mp)).elim
  | [p,q,r,s,t,w] => exact ⟨hl.symm,sun6 hp hf hn ch hx⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp at hl; omega

end PlanarTuran
