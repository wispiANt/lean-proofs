module

public import EH26.LawsByBand
public import EH26.LawsChoose
public import EH26.ParamSample

/-! The exact multiplicities required by Account.Selection. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X A : Type} {k d : Nat}

private theorem shuffle (as : List A) (f g : A → List X) :
    (as.flatMap fun a => f a ++ g a).Perm (as.flatMap f ++ as.flatMap g) := by
  induction as with
  | nil => exact .refl _
  | cons a as ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    have u := (List.perm_append_comm (l₁:=g a) (l₂:=as.flatMap f)).append_right (as.flatMap g)
    rw [List.append_assoc,List.append_assoc] at u
    exact ((ih.append_left (g a)).trans u).append_left (f a)

theorem distribute (as : List A) (ts : List Nat) (f : Nat → X) (p : A → Nat → Bool) (r : Nat)
    (hits : ∀ t ∈ ts, (as.filter fun a => p a t).length = r) :
    (as.flatMap (fun a => (ts.filter (p a)).map f)).Perm
      (List.replicate r (ts.map f)).flatten := by
  induction ts with
  | nil => simp
  | cons i is ih =>
    have h := ih (fun t ht => hits t (List.mem_cons_of_mem _ ht))
    let u (a : A) := if p a i then [f i] else []
    let v (a : A) := (is.filter (p a)).map f
    have eq (a : A) : ((i::is).filter (p a)).map f = u a ++ v a := by
      cases e : p a i <;> simp [u,v,e]
    have e : as.flatMap u = List.replicate r (f i) := by
      rw [← hits i List.mem_cons_self]
      clear h hits ih
      induction as with
      | nil => rfl
      | cons a as inner =>
        rw [List.flatMap_cons,inner]
        cases z : p a i <;> simp [z,u,List.replicate_succ]
    simp only [eq,List.map_cons]
    refine (shuffle as u v).trans ?_
    rw [e]
    refine ((List.Perm.refl _).append h).trans ?_
    clear h hits ih e
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ,List.replicate_succ,List.replicate_succ,List.flatten_cons,
        List.flatten_cons,List.cons_append,List.cons_append]
      apply List.Perm.cons
      rw [← List.append_assoc]
      have a := (List.perm_append_comm (l₁:=List.replicate r (f i)) (l₂:=is.map f)).append_right
        (List.replicate r (is.map f)).flatten
      rw [List.append_assoc (is.map f)] at a
      exact a.trans (ih.append_left _)

namespace Source
variable (s : Source X k d) (w : s.Sample)

def chosen (a : List Nat) := s.times.filter fun i => pick a (s.band i)
def listing (a : List Nat) := (s.chosen a).map (s.event w (pick a))
def family (h : Nat) := (selections s.F.q h).map (s.listing w)

theorem ordered (a : List Nat) : (s.listing w a).Pairwise (Follows w.xs) := by
  apply List.pairwise_map.mpr
  have o : (s.chosen a).Pairwise (· < ·) := s.sorted.filter _
  apply o.imp_of_mem
  intro i j hi hj lt
  obtain ⟨mi,act⟩ := List.mem_filter.mp hi
  exact s.follows w mi (List.mem_filter.mp hj).1 lt _ act

theorem balance (h : Nat) :
    ((s.family w (h+1)).flatten.map (fun e => e.loss w.xs)).Perm
      (List.replicate (size (s.F.q-1) h)
        ((s.ledger w).all.map (fun e => e.loss w.xs))).flatten := by
  have e : ((s.family w (h+1)).flatten.map (fun e => e.loss w.xs)) =
      (selections s.F.q (h+1)).flatMap fun a =>
        (s.chosen a).map fun i => (s.event w none i).loss w.xs := by
    simp only [family,listing,List.map_flatten,List.map_map,List.flatMap_def,Function.comp_def]
    rfl
  rw [e,s.all,List.map_map]
  apply distribute _ _ _ (fun a i => pick a (s.band i))
  intro t ht
  change count s.F.q (h+1) (s.band t) = _
  have v := s.valid t ht
  generalize s.F.q = q at *
  cases q
  · contradiction
  · exact count_eq _ _ _ v

end Source
end EH26.Laws
