module

public import EH26.SweepOccurrences
public import EH26.SweepTrack

/-! Order validation and the link between sorted rational rows and
semantic leading-name reports. -/

@[expose] public section
namespace EH26.Sweep.Pivot
open Erdos838.Group Flags
variable {A : Nat} {D L I : Type}

abbrev OrderTable (L : Type) := Bool → L → L → Ordering → Bool

def reader (d : Directions I) (o : OrderTable L) : Reading L (Coef I) Bool :=
  ⟨o,fun x => (d.sign x).getD false⟩

def syms (ls : Enum L) (n : Nat) : List (L × Nat) :=
  EH25.SweepCodes.product ls.list (List.range n)

@[simp] theorem mem_syms (ls : Enum L) (n : Nat) (x : L × Nat) :
    x ∈ syms ls n ↔ x.2 < n := by
  obtain ⟨l,i⟩ := x
  simp [syms,EH25.SweepCodes.product,ls.all]

variable (d : Directions I) (o : OrderTable L) (ls : Enum L)

def valid [DecidableEq L] :=
  let lt := (reader d o).beats
  let xs := syms ls 3
  DFA.bits.list.all fun s =>
    (xs.all fun x => !lt s x x) &&
    (xs.all fun x => xs.all fun y => lt s x y || decide (x = y) || lt s y x) &&
    (xs.all fun x => xs.all fun y => xs.all fun z =>
      decide (lt s x y = true → lt s y z = true → lt s x z = true))

theorem valid_iff [DecidableEq L] : valid d o ls = true ↔ OrderChecks (reader d o) 3 := by
  simp only [valid,List.all_eq_true,DFA.bits.all,true_implies,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',mem_syms]
  constructor
  · intro ok
    exact ⟨fun s => (ok s).1.1,fun s x y hx hy => or_assoc.mp ((ok s).1.2 x hx y hy),
      fun s x y z hx hy hz => (ok s).2 x hx y hy z hz⟩
  · intro h s
    exact ⟨⟨h.irr s,fun x hx y hy => or_assoc.mpr (h.total s x y hx hy)⟩,
      fun x hx y hy z hz => h.trans s x y z hx hy hz⟩

def ordered (n : Nat) (s : Bool) : List (L × Fin n) :=
  (EH25.SweepCodes.product ls.list (List.finRange n)).mergeSort
    (fun x y => !(reader d o).beats s (y.1,y.2) (x.1,x.2))

theorem all_names (n : Nat) (s : Bool) (x : L × Fin n) : x ∈ ordered d o ls n s := by
  exact (List.mergeSort_perm _ _).mem_iff.mpr
    (EH25.SweepCodes.prod_mem (ls.all x.1) (by rw [List.mem_iff_getElem]; exact ⟨x.2.val,by simp,by simp⟩))

theorem sorted (n : Nat) (s : Bool) (h : OrderChecks (reader d o) n) :
    (ordered d o ls n s).Pairwise (fun x y =>
      ¬ (reader d o).beats s (y.1,y.2) (x.1,x.2)) := by
  let rel := fun x y : L × Fin n => !(reader d o).beats s (y.1,y.2) (x.1,x.2)
  have no (x y : L × Fin n) (p : (reader d o).beats s (x.1,x.2) (y.1,y.2)) :
      ¬(reader d o).beats s (y.1,y.2) (x.1,x.2) := by
    intro q
    have xx := h.trans s _ _ _ x.2.isLt y.2.isLt x.2.isLt p q
    rw [h.irr s _ x.2.isLt] at xx
    contradiction
  have tr (x y z : L × Fin n) (p : rel x y) (q : rel y z) : rel x z := by
    simp only [rel,Bool.not_eq_true',← Bool.not_eq_true] at *
    intro hzx
    rcases h.total s (x.1,x.2) (y.1,y.2) x.2.isLt y.2.isLt with hxy | e | hyx
    · exact q (h.trans s _ _ _ z.2.isLt x.2.isLt y.2.isLt hzx hxy)
    · rw [e] at hzx; exact q hzx
    · exact p hyx
  have tot (x y : L × Fin n) : (rel x y || rel y x) = true := by
    simp only [rel,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
    by_cases hxy : (reader d o).beats s (x.1,x.2) (y.1,y.2)
    · exact .inl (no x y hxy)
    · exact .inr hxy
  exact (List.pairwise_mergeSort tr tot _).imp (fun p => by
    simpa only [rel,Bool.not_eq_true',← Bool.not_eq_true] using p)

def names (n : Nat) (s : Bool) :=
  (ordered d o ls n s).map fun x => (s,x.1,x.2.val)

theorem vanish_iff (x : Coef I) : d.sign x = none ↔ x = 0 := by
  rw [d.vanishes]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem leading_report {t : Base A D L I} {w : Word A} {e : Expr (D × Rat)}
    (s : Bool) (h : OrderChecks (reader d o) w.n)
    {i : Nat} {out : Option Bool} (rep : Reports (weighted t) (reader d o) w e s i out) :
    d.leading (column t w e) (names d o ls w.n s) = out := by
  cases out with
  | none =>
    apply (d.all_zero _ _).mpr
    intro l hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact (vanish_iff d _).mpr (rep.2 x.1 _ x.2.isLt)
  | some b =>
    obtain ⟨hi,l,nz,sg,above⟩ := rep
    let z : L × Fin w.n := (l,⟨i,hi⟩)
    have eq : d.sign (column t w e (s,l,i)) = some b := by
      change d.sign (coeff (weighted t) w e s l i) = some b
      cases hit : d.sign (coeff (weighted t) w e s l i) with
      | none => exact False.elim (nz ((vanish_iff d _).mp hit))
      | some c => simpa [reader,hit] using sg
    obtain ⟨before,after,split⟩ := List.append_of_mem (all_names d o ls w.n s z)
    have ord := sorted d o ls w.n s h
    rw [split,List.pairwise_append] at ord
    have pre (x : L × Fin w.n) (mem : x ∈ before) :
        d.sign (column t w e (s,x.1,x.2.val)) = none ∨ x = z := by
      rcases h.total s (x.1,x.2) (l,i) x.2.isLt hi with hx | hx | hx
      · exact .inl ((vanish_iff d _).mpr (above x.1 _ x.2.isLt hx))
      · exact .inr (Prod.ext (Prod.mk.inj hx).1 (Fin.ext (Prod.mk.inj hx).2))
      · exact False.elim (ord.2.2 x mem z (by simp) hx)
    unfold names
    rw [split]
    clear ord split
    induction before with
    | nil => simp [Directions.leading,z,eq]
    | cons x xs ih =>
      simp only [List.cons_append,List.map_cons]
      rcases pre x (by simp) with zero | rfl
      · rw [d.lead_skip _ _ _ zero]
        exact ih (fun y hy => pre y (by simp [hy]))
      · simp [Directions.leading,z,eq]

end EH26.Sweep.Pivot
