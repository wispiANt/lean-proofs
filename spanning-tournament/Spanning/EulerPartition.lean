module

public import Spanning.EulerEvent
public import Spanning.EulerExpose
public import Spanning.EulerForestCount

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n : Nat} {D : Digraph n} {P X : List (Fin n)} {W : List (Option (Fin n))}

private theorem distinct {I : TokenEdges n} (sub : I ⊆ tokens D P) (nd : (ends I).Nodup) :
    I.Pairwise (fun e r => ¬ Joins Prod.fst e.1.1 e.2.1 r) := by
  induction I with
  | nil => simp
  | cons e I ih =>
    obtain ⟨x,y⟩ := e
    have eq := (tokens_pair (sub (by simp : (x,y) ∈ (x,y)::I))).1
    subst y
    simp only [ends,List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨_,nx⟩,ny,tail⟩ := nd
    have inc : I ⊆ tokens D P := fun _ h => sub (.tail _ h)
    refine List.pairwise_cons.mpr ⟨?_,ih inc tail⟩
    rintro ⟨u,v⟩ mem join
    have eq := (tokens_pair (inc mem)).1
    subst v
    have hu := (Triple.mem_ends _ _ mem).1
    simp only [Joins,Prod.fst_swap] at join
    rcases join with h|h
    · exact nx ((Prod.ext h.1 h.2 : u = x) ▸ hu)
    exact ny ((Prod.ext h.1 h.2 : u = x.swap) ▸ hu)

private theorem on_ends {E : TokenEdges n} {Q : Token n → Prop}
    (h : ∀ x y, (x,y) ∈ E → Q x ∧ Q y) : ∀ x ∈ ends E, Q x := by
  induction E with
  | nil => simp [ends]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb⟩ := h a b (by simp)
    exact List.forall_mem_cons.mpr ⟨ha,List.forall_mem_cons.mpr ⟨hb,
      ih (fun x y m => h x y (.tail _ m))⟩⟩

theorem euler_partition (sc : Semicomplete D) (np : P.Nodup)
    (inside : ∀ i j, D i j → D j i → i ∈ P ∧ j ∈ P)
    (_nx : X.Nodup) (mw : ∀ i, i ∈ W ↔ i ∉ X.map some) :
    ∃ E I : TokenEdges n, (tokens D P).Perm (E++I) ∧
      SimpleInternal Prod.fst (X.map some) I ∧ (ends I).Nodup ∧
      (∀ x ∈ ends I, x.1 ∈ X.map some ∧ x.2 ∈ X.map some) ∧
      (∀ i j, (some i,some j) ∈ ends I ↔ i ∈ X ∧ j ∈ X ∧ digons D j i) ∧
      ∀ R : TokenEdges n, (ends R).Perm (off Prod.fst W (ends E)) →
        (ends R).Nodup ∧
        (∀ i j, (some i,some j) ∈ ends R ↔ i ∈ X ∧ j ∉ X ∧ digons D j i) := by
  let p := fun e : Token n × Token n => decide (¬(e.1.1 ∈ X.map some ∧ e.2.1 ∈ X.map some))
  let E := (tokens D P).filter p
  let I := (tokens D P).filter fun e => !p e
  have pm : (tokens D P).Perm (E++I) := (List.filter_append_perm p _).symm
  have ep := ends_perm pm
  rw [ends_append] at ep
  obtain ⟨ne,ni,_⟩ := List.nodup_append.mp (ep.nodup_iff.mp (tokens_nodup sc np))
  have sub : I ⊆ tokens D P := fun _ h => (List.mem_filter.mp h).1
  have inner : ∀ x ∈ ends I, x.1 ∈ X.map some ∧ x.2 ∈ X.map some := by
    apply on_ends
    intro x y h
    have e := (tokens_pair (sub h)).1
    subst y
    simp [I,p,-List.mem_map] at h
    exact ⟨h.2,h.2.symm⟩
  have outer : ∀ x ∈ ends E, ¬(x.1 ∈ X.map some ∧ x.2 ∈ X.map some) := by
    apply on_ends
    intro x y h
    have e := (tokens_pair (List.mem_filter.mp h).1).1
    subst y
    have h' := of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨h',fun h => h' h.symm⟩
  have si : SimpleInternal Prod.fst (X.map some) I := by
    refine ⟨?_,distinct sub ni⟩
    rintro ⟨x,y⟩ h
    obtain ⟨eq,link⟩ := tokens_pair (sub h)
    subst y
    have both := inner x (Triple.mem_ends _ _ h).1
    exact ⟨both.1,both.2,fun (eq : x.1 = x.2) => link_irrefl sc x.2 (eq ▸ link)⟩
  have mem (i j) : (some i,some j) ∈ ends E ∨ (some i,some j) ∈ ends I ↔ digons D j i := by
    rw [← List.mem_append,← ep.mem_iff,tokens_link sc np inside]
    simp [Link,digons,and_comm]
  refine ⟨E,I,pm,si,ni,inner,?_,?_⟩
  · intro i j
    constructor
    · intro h
      have both := inner _ h
      simp at both
      exact ⟨both.1,both.2,(mem i j).mp (.inr h)⟩
    rintro ⟨hi,hj,g⟩
    exact ((mem i j).mpr g).resolve_left fun h => outer _ h (by simp [hi,hj])
  intro R rp
  refine ⟨rp.nodup_iff.mpr (ne.filter _),?_⟩
  intro i j
  rw [rp.mem_iff,off,List.mem_filter]
  simp only [decide_eq_true_eq,mw,not_not]
  constructor
  · rintro ⟨h,hi⟩
    have out := outer _ h
    simp at hi out
    exact ⟨hi,out hi,(mem i j).mp (.inl h)⟩
  rintro ⟨hi,hj,g⟩
  refine ⟨((mem i j).mpr g).resolve_right ?_,by simp [hi]⟩
  intro h
  have both := inner _ h
  simp [hj] at both

end Spanning.Euler
