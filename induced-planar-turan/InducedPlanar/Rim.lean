module

public import InducedPlanar.Contractible
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.FinCases

@[expose] public section

open SimpleGraph List

namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V}

def Closed (G : SimpleGraph V) (l : List V) :=
  Forall₂ G.Adj l (l.drop 1 ++ l.take 1)

theorem Closed.chain {l : List V} (h : Closed G l) : l.IsChain G.Adj := by
  cases l with
  | nil => simp
  | cons a l => exact (isChain_cons_append_singleton_iff_forall₂.mpr
      (show Forall₂ G.Adj (a::l) (l++[a]) from h)).left_of_append

theorem Closed.rot {l : List V} (h : Closed G l) (i : ℕ) : Closed G (l.rotate i) := by
  induction i generalizing l with
  | zero => simpa
  | succ i ih =>
    cases l with
    | nil => simpa
    | cons a t =>
      rw [rotate_cons_succ]
      apply ih
      cases t with
      | nil => exact h
      | cons b t =>
        change Forall₂ G.Adj (a::b::t) (b::(t++[a])) at h
        obtain ⟨e,f⟩ := forall₂_cons.mp h
        change Forall₂ G.Adj ((b::t) ++ [a]) ((t++[a]) ++ [b])
        exact List.rel_append f (.cons e .nil)

def blk (s : List V) := {v | v ∈ s}

theorem connected_blk {s : List V} (hc : s.IsChain G.Adj) (h : s ≠ []) :
    (G.induce (blk s)).Connected := by
  have go (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∈ S) (t : List V)
      (ht : (a::t).IsChain G.Adj) (hs : ∀ u ∈ a::t, u ∈ S) (hm : b ∈ a::t) :
      (G.induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
    induction t generalizing a with
    | nil =>
      simp at hm
      subst b
      exact .refl _
    | cons c t ih =>
      rcases mem_cons.mp hm with rfl|hm
      · exact .refl _
      have hcs := hs c (by simp)
      have e : (G.induce S).Adj ⟨a,ha⟩ ⟨c,hcs⟩ := (isChain_cons_cons.mp ht).1
      exact e.reachable.trans (ih c hcs ht.tail (fun u hu => hs u (mem_cons_of_mem _ hu)) hm)
  cases s with
  | nil => contradiction
  | cons a s =>
    have ha : a ∈ blk (a::s) := mem_cons_self
    rw [connected_iff]
    refine ⟨?_,⟨⟨a,ha⟩⟩⟩
    intro x y
    exact (go _ a _ ha x.property s hc (fun _ h => h) x.property).symm.trans
      (go _ a _ ha y.property s hc (fun _ h => h) y.property)

def Touch (G : SimpleGraph V) (s t : List V) :=
  ∃ a ∈ blk s, ∃ b ∈ blk t, G.Adj a b

theorem Touch.flip {s t : List V} (h : Touch G s t) : Touch G t s := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,e.symm⟩

private theorem touch {s t : List V} (h : (s++t).IsChain G.Adj) (hs : s ≠ []) (ht : t ≠ []) :
    Touch G s t :=
  ⟨_,getLast_mem hs,_,head_mem ht,h.rel_getLast_head_of_append hs ht⟩

private theorem wrap {s t : List V} (h : Closed G (s++t)) (hs : s ≠ []) (ht : t ≠ []) :
    Touch G t s := by
  have hh := h.rot s.length
  rw [rotate_append_length_eq] at hh
  exact touch hh.chain ht hs

private theorem apart {s t : List V} (h : (s++t).Nodup) : Disjoint (blk s) (blk t) :=
  Set.disjoint_left.mpr fun a ha hb => (nodup_append.mp h).2.2 a ha a hb rfl

private theorem segment {s : List V} (h : s.IsChain G.Adj) (hs : s ≠ []) :
    (blk s).Nonempty ∧ (G.induce (blk s)).Connected :=
  ⟨⟨_,head_mem hs⟩,connected_blk h hs⟩

private theorem sing (G : SimpleGraph V) (x : V) :
    (blk [x]).Nonempty ∧ (G.induce (blk [x])).Connected := segment (by simp) (by simp)

theorem spoke {x a : V} {A : List V} (h : G.Adj x a) (ha : a ∈ A) :
    Touch G [x] A := ⟨x,mem_singleton_self _,a,ha,h⟩

private theorem nd {s t : List V} :
    (s ++ t).Nodup ↔ s.Nodup ∧ t.Nodup ∧ Disjoint (blk s) (blk t) := by
  rw [nodup_append]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.disjoint_left]
  exact ⟨fun h a ha hb => h a ha a hb rfl,fun h _ ha _ hb e => h ha (e.symm ▸ hb)⟩

private theorem sep {s t u : List V} :
    Disjoint (blk s) (blk (t++u)) ↔ Disjoint (blk s) (blk t) ∧ Disjoint (blk s) (blk u) := by
  have eq : blk (t++u) = blk t ∪ blk u := by ext; simp [blk]
  rw [eq,Set.disjoint_union_right]

set_option maxHeartbeats 1500000 in
theorem noAlt {x y a b c d : V} {l : List V}
    (hp : G.IsWagnerPlanar) (e : G.Adj x y) (hn : (x::y::l).Nodup)
    (hc : Closed G l) (hs : [a,b,c,d] <+ l)
    (ea : G.Adj x a) (eb : G.Adj y b) (ec : G.Adj x c) (ed : G.Adj y d) : False := by
  obtain ⟨A,r,rfl,ha,h⟩ := cons_sublist_iff.mp hs
  obtain ⟨B,s,rfl,hb,h'⟩ := cons_sublist_iff.mp h
  obtain ⟨C,D,rfl,hc',hd⟩ := cons_sublist_iff.mp h'
  have hd' := mem_of_cons_sublist hd
  have na := ne_nil_of_mem ha
  have nb := ne_nil_of_mem hb
  have nc := ne_nil_of_mem hc'
  have nd' := ne_nil_of_mem hd'
  have ch := hc.chain
  have ca := ch.left_of_append
  have cb := ch.right_of_append.left_of_append
  have cc := ch.right_of_append.right_of_append.left_of_append
  have cd := ch.right_of_append.right_of_append.right_of_append
  have ab := touch (s := A) (t := B) (by rw [← append_assoc] at ch; exact ch.left_of_append) na nb
  have bc := touch (s := B) (t := C) (by
    have q := ch.right_of_append
    rw [← append_assoc] at q
    exact q.left_of_append) nb nc
  have cd' := touch ch.right_of_append.right_of_append nc nd'
  have da : Touch G D A := by
    have r := hc.rot (A++B++C).length
    rw [← append_assoc,← append_assoc,rotate_append_length_eq,append_assoc,← append_assoc] at r
    exact touch r.chain.left_of_append nd' na
  have xy := spoke e (mem_singleton_self _)
  have xa := spoke ea ha
  have xc := spoke ec hc'
  have yb := spoke eb hb
  have yd := spoke ed hd'
  let L : Fin 3 → List V := ![[x],B,D]
  let R : Fin 3 → List V := ![[y],A,C]
  have link (i j : Fin 3) : Touch G (L i) (R j) := by
    fin_cases i <;> fin_cases j <;> first | assumption | apply Touch.flip; assumption
  let F : Fin 3 ⊕ Fin 3 → List V := Sum.elim L R
  have seg (i) : (blk (F i)).Nonempty ∧ (G.induce (blk (F i))).Connected := by
    cases i with
    | inl i =>
      fin_cases i
      exacts [sing G x,segment cb nb,segment cd nd']
    | inr i =>
      fin_cases i
      exacts [sing G y,segment ca na,segment cc nc]
  change ([x] ++ ([y] ++ (A ++ (B ++ (C ++ D))))).Nodup at hn
  simp only [nd,sep] at hn
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,_,d1⟩,d2,d3⟩,d4,d5,d6⟩,d7,d8,d9,d10⟩,d11,d12,d13,d14,d15⟩ := hn
  apply hp.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨fun i => blk (F i),fun i => (seg i).1,fun i => (seg i).2,?_,?_⟩
  · intro i j hne
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply Disjoint.symm; assumption
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · simp [completeBipartiteGraph] at h
    · exact link i j
    · exact (link j i).flip
    · simp [completeBipartiteGraph] at h

set_option maxHeartbeats 1500000 in
theorem noFive {x y : V} {A B C : List V}
    (hp : G.IsWagnerPlanar) (e : G.Adj x y) (hn : (x::y::(A++(B++C))).Nodup)
    (ch : (A++(B++C)).IsChain G.Adj)
    (xa : Touch G [x] A) (xb : Touch G [x] B) (xc : Touch G [x] C)
    (ya : Touch G [y] A) (yb : Touch G [y] B) (yc : Touch G [y] C)
    (ca' : Touch G C A) : False := by
  have nonempty {S : List V} (h : Touch G [x] S) : S ≠ [] := by
    obtain ⟨_,_,b,hb,_⟩ := h
    exact ne_nil_of_mem hb
  have na := nonempty xa
  have nb := nonempty xb
  have nc := nonempty xc
  have xy := spoke e (mem_singleton_self _)
  have ca := ch.left_of_append
  have cb := ch.right_of_append.left_of_append
  have cc := ch.right_of_append.right_of_append
  have ab := touch (s := A) (t := B) (by rw [← append_assoc] at ch; exact ch.left_of_append) na nb
  have bc := touch ch.right_of_append nb nc
  let F : Fin 5 → List V := ![[x],[y],A,B,C]
  have seg (i) : (blk (F i)).Nonempty ∧ (G.induce (blk (F i))).Connected := by
    fin_cases i
    exacts [sing G x,sing G y,segment ca na,segment cb nb,segment cc nc]
  change ([x] ++ ([y] ++ (A ++ (B ++ C)))).Nodup at hn
  simp only [nd,sep] at hn
  obtain ⟨_,⟨_,⟨_,⟨_,_,d1⟩,d2,d3⟩,d4,d5,d6⟩,d7,d8,d9,d10⟩ := hn
  apply hp.not_isMinor_completeGraph_fin5
  refine ⟨fun i => blk (F i),fun i => (seg i).1,fun i => (seg i).2,?_,?_⟩
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply Disjoint.symm; assumption
  · intro i j hne
    change Touch G (F i) (F j)
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply Touch.flip; assumption

set_option maxHeartbeats 1500000 in
theorem noWheel {x : V} {A B C D : List V}
    (hp : G.IsWagnerPlanar) (hn : (x::(A++(B++(C++D)))).Nodup)
    (ch : Closed G (A++(B++(C++D))))
    (xa : Touch G [x] A) (xb : Touch G [x] B) (xc : Touch G [x] C) (xd : Touch G [x] D)
    (ac : Touch G A C) (bd : Touch G B D) : False := by
  have nonempty {S : List V} (h : Touch G [x] S) : S ≠ [] := by
    obtain ⟨_,_,b,hb,_⟩ := h
    exact ne_nil_of_mem hb
  have na := nonempty xa
  have nb := nonempty xb
  have nc := nonempty xc
  have nt := nonempty xd
  have h := ch.chain
  have ca := h.left_of_append
  have cb := h.right_of_append.left_of_append
  have cc := h.right_of_append.right_of_append.left_of_append
  have cd := h.right_of_append.right_of_append.right_of_append
  have ab := touch (s := A) (t := B) (by rw [← append_assoc] at h; exact h.left_of_append) na nb
  have bc := touch (s := B) (t := C) (by
    have hh := h.right_of_append
    rw [← append_assoc] at hh; exact hh.left_of_append) nb nc
  have ctd := touch h.right_of_append.right_of_append nc nt
  have da : Touch G D A := by
    have r := ch.rot (A++(B++C)).length
    rw [← append_assoc B,← append_assoc,rotate_append_length_eq,← append_assoc] at r
    exact touch r.chain.left_of_append nt na
  let F : Fin 5 → List V := ![[x],A,B,C,D]
  have seg (i) : (blk (F i)).Nonempty ∧ (G.induce (blk (F i))).Connected := by
    fin_cases i
    exacts [sing G x,segment ca na,segment cb nb,segment cc nc,segment cd nt]
  change ([x] ++ (A ++ (B ++ (C ++ D)))).Nodup at hn
  simp only [nd,sep] at hn
  obtain ⟨_,⟨_,⟨_,⟨_,_,d1⟩,d2,d3⟩,d4,d5,d6⟩,d7,d8,d9,d10⟩ := hn
  apply hp.not_isMinor_completeGraph_fin5
  refine ⟨fun i => blk (F i),fun i => (seg i).1,fun i => (seg i).2,?_,?_⟩
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply Disjoint.symm; assumption
  · intro i j hne
    change Touch G (F i) (F j)
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | apply Touch.flip; assumption

theorem noTriple {x y a b c : V} {l : List V}
    (hp : G.IsWagnerPlanar) (e : G.Adj x y) (hn : (x::y::l).Nodup)
    (hc : Closed G l) (hs : [a,b,c] <+ l)
    (ea : G.Adj x a) (eb : G.Adj x b) (ec : G.Adj x c)
    (fa : G.Adj y a) (fb : G.Adj y b) (fc : G.Adj y c) : False := by
  obtain ⟨A,r,rfl,ha,h⟩ := cons_sublist_iff.mp hs
  obtain ⟨B,C,rfl,hb,h'⟩ := cons_sublist_iff.mp h
  have hc' := mem_of_cons_sublist h'
  have na := ne_nil_of_mem ha
  have nb := ne_nil_of_mem hb
  have nc := ne_nil_of_mem hc'
  have ch := hc.chain
  have ca' : Touch G C A := by
    have r := hc.rot (A++B).length
    rw [← append_assoc,rotate_append_length_eq,← append_assoc] at r
    exact touch r.chain.left_of_append nc na
  exact noFive hp e hn ch (spoke ea ha) (spoke eb hb) (spoke ec hc')
    (spoke fa ha) (spoke fb hb) (spoke fc hc') ca'

end PlanarTuran
