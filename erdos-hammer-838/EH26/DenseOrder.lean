module

public import EH26.LawsDecorate

/-! A first split on the left and right cannot be reversed on a prefix.
In particular every prefix class is an interval of the actual atom list. -/

@[expose] public section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
variable {X : Type} {x y z : X} {ts us : List (Test X)}

theorem distinct (h : Divides ts x y) : Process.agrees ts x y ≠ true := by
  obtain ⟨p,t,u,rfl,_,_,l,r⟩ := h
  simp [Process.agrees,l,r]

theorem asymmetric (h : Divides ts x y) (e : Divides ts y x) : False := by
  induction ts with
  | nil => obtain ⟨p,t,q,b,_⟩ := h; simp at b
  | cons t ts ih =>
    have step {a b : X} (u : Divides (t::ts) a b) :
        (t.take a = true ∧ t.take b = false) ∨ (t.take a = t.take b ∧ Divides ts a b) := by
      obtain ⟨p,c,q,r,f,g,m,n⟩ := u
      cases p with
      | nil => simp at r; cases r.1; exact .inl ⟨m,n⟩
      | cons d p =>
        simp at r
        obtain ⟨rfl,rfl⟩ := r
        simp [Process.agrees] at f
        exact .inr ⟨f.1,p,c,q,rfl,by simpa [Process.agrees] using f.2,g,m,n⟩
    rcases step h with a|⟨a,u⟩ <;> rcases step e with b|⟨b,v⟩
    · grind
    · grind
    · grind
    · exact ih u v

theorem convex (a : Divides (ts++us) x y) (b : Divides (ts++us) y z)
    (e : Process.agrees ts x z = true) : Process.agrees ts x y = true := by
  rcases divides_append a with h|⟨h,_⟩
  · rcases divides_append b with g|⟨g,_⟩
    · apply False.elim
      apply asymmetric g
      obtain ⟨p,t,q,rfl,ok,v,l,r⟩ := h
      obtain ⟨u,w⟩ := (agree_append ..).mp e
      simp [Process.agrees] at w
      refine ⟨p,t,q,rfl,?_,v,w.1.symm.trans l,r⟩
      apply List.all_eq_true.mpr
      intro j hj
      exact beq_iff_eq.mpr ((beq_iff_eq.mp (List.all_eq_true.mp u j hj)).symm.trans
        (beq_iff_eq.mp (List.all_eq_true.mp ok j hj)))
    · apply False.elim
      apply distinct h
      apply List.all_eq_true.mpr
      intro j hj
      exact beq_iff_eq.mpr ((beq_iff_eq.mp (List.all_eq_true.mp e j hj)).trans
        (beq_iff_eq.mp (List.all_eq_true.mp g j hj)).symm)
  · exact h

theorem lookup {Y : Type} [DecidableEq Y] {f : X → Y} {xs : List X}
    (hx : x ∈ xs) : ∃ i, ∃ p : i < xs.length, code xs f x = i ∧ f xs[i] = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : f y = f x
    · exact ⟨0,by simp,by simp [code,h],h⟩
    · have e : x ≠ y := fun e => h (congrArg f e.symm)
      obtain ⟨i,p,r,s⟩ := ih ((List.mem_cons.mp hx).resolve_left e)
      refine ⟨i+1,by simpa,?_,s⟩
      simp [code,List.idxOf_cons,cond_eq_if,h] at r ⊢
      exact r

theorem before {Y : Type} [DecidableEq Y] (f : X → Y) (xs : List X)
    (i : Nat) (hi : i < xs.length) : code xs f xs[i] ≤ i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => simp [code]
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [code,List.map_cons,List.getElem_cons_succ,List.idxOf_cons,cond_eq_if] at h ⊢
      split <;> omega

theorem name_order {xs : List X} (h : xs.Pairwise (Divides (ts++us))) :
    xs.Pairwise (fun x y => Laws.transcript xs ts x ≤ Laws.transcript xs ts y) := by
  have d := List.pairwise_iff_getElem.mp h
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  let f (x : X) := ts.map fun t => t.take x
  obtain ⟨a,ha,e,t⟩ := lookup (f:=f) (List.getElem_mem (l:=xs) (n:=j) hj)
  change code xs f xs[i] ≤ code xs f xs[j]
  rw [e]
  rcases Nat.lt_or_ge a i with lt|ge
  · have z : Laws.transcript xs ts xs[j] = Laws.transcript xs ts xs[a] := by
      change code xs f _ = code xs f _
      exact (code_eq _ _ (List.getElem_mem ..) (List.getElem_mem ..)).mpr t.symm
    have w := convex (d a i ha hi lt) (d i j hi hj ij)
      ((transcript_eq (List.getElem_mem ..) (List.getElem_mem ..) ts).mp z)
    have r := (transcript_eq (List.getElem_mem ..) (List.getElem_mem ..) ts).mpr w
    exact Nat.le_of_eq (r.trans (z.symm.trans e))
  · exact Nat.le_trans (before f xs i hi) ge

theorem ordered_leaves {xs : List X} (p : 0 < xs.length) {T : Law X}
    (m : Occurs (compile ts xs p).trees T) :
    (T.atoms.map Prod.fst).Pairwise (Divides ts) :=
  List.pairwise_map.mpr (tagged (separated ts xs p _ (fun _ _ _ _ h => h)) m)

end EH26.Dense
