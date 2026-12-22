module

public import EH26.GeoMin

/-!
The product-trace theorem applies to the actual planar minimum
without any chain-family or cardinality hypotheses.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

variable {n : Nat} {p : Product n}

private theorem fin_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  rw [List.getElem_finRange,List.getElem_finRange]
  exact lt

def realization (p : Product n) := (List.finRange n).map p.point

theorem trace_valid (v : p.Valid) : Valid (realization p) := by
  constructor
  · unfold Ordered realization
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => v.horizontalOrder h) (fin_order _)
  · have reflects (i j : Fin n) (lt : (p.point i).x < (p.point j).x) : i < j := by
      rcases Nat.lt_trichotomy i.val j.val with a|a|a
      · exact a
      · have e := Fin.ext a
        grind
      · have := v.horizontalOrder (u:=j) (v:=i) a
        grind
    intro a ha b hb c hc ab bc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    exact v.generalPosition (reflects _ _ ab) (reflects _ _ bc)

private theorem after (v : p.Valid) {d : Dir} {u w : Fin n} {l : List (Fin n)}
    (o : (u::w::l).Pairwise (· < ·)) (t : Homogeneous ((u::w::l).map p.point) d) :
    p.After d u w l := by
  induction l generalizing u w with
  | nil => exact True.intro
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    have uw := a w List.mem_cons_self
    have wx := (List.pairwise_cons.mp b).1 x List.mem_cons_self
    refine ⟨wx,t _ (by simp) _ (by simp) _ (by simp)
      (v.horizontalOrder uw) (v.horizontalOrder wx),ih b ?_⟩
    exact hom_sub t (by simp)

private theorem lift_list {α β : Type} (l : List α) (f : β → α) (P : β → Prop)
    (nd : l.Nodup) (all : ∀ a ∈ l, ∃ b, P b ∧ f b = a) :
    ∃ r : List β, r.map f = l ∧ r.Nodup ∧ ∀ b ∈ r, P b := by
  induction l with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨b,hb,rfl⟩ := all a List.mem_cons_self
    obtain ⟨r,e,n,t⟩ := ih nl (fun x hx => all x (List.mem_cons_of_mem _ hx))
    refine ⟨b::r,by simp [e],List.nodup_cons.mpr ⟨?_,n⟩,?_⟩
    · intro m
      exact na (e ▸ List.mem_map_of_mem (f:=f) m)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact hb
      · exact t x h

theorem family (v : p.Valid) (d : Dir) :
    ∃ l : List (Fin n × List (Fin n)), l.length = count (realization p) d ∧
      l.Nodup ∧ ∀ z ∈ l, p.Good d z.1 z.2 := by
  let f := fun z : Fin n × List (Fin n) => (z.1 :: z.2).map p.point
  have ex : ∀ a ∈ chains (realization p) d, ∃ z, p.Good d z.1 z.2 ∧ f z = a := by
    intro a ha
    obtain ⟨s,ne,t⟩ := mem_chains.mp ha
    obtain ⟨l,sub,rfl⟩ := List.sublist_map_iff.mp s
    have o := List.Pairwise.sublist sub (fin_order _)
    match l with
    | [] => contradiction
    | [x] => exact ⟨(x,[]),True.intro,rfl⟩
    | x::y::l => exact ⟨(x,y::l),⟨(List.pairwise_cons.mp o).1 _ List.mem_cons_self,
        after v o t⟩,rfl⟩
  obtain ⟨l,e,h⟩ := lift_list _ f (fun z => p.Good d z.1 z.2)
    (chains_nd (trace_valid v).order d) ex
  exact ⟨l,by rw [count,← e,List.length_map],h⟩

theorem code_upper {charge : Nat → Nat → Nat → Nat} (e : p.Code charge) (v : p.Valid)
    {a b : Nat → Nat} (cup : p.Bounds charge .cup a) (cap : p.Bounds charge .cap b) :
    g n ≤ n*n*2^(subtotal a p.copies + subtotal b p.copies) := by
  obtain ⟨us,eu,du,gu⟩ := family v .cup
  obtain ⟨ws,ew,dw,gw⟩ := family v .cap
  have bound := e.upper v cup cap us ws du dw gu gw
  rw [eu,ew] at bound
  have t := Nat.le_trans (g_le (trace_valid v)) bound
  simpa only [realization,List.length_map,List.length_finRange] using t

end EH26.Geo
