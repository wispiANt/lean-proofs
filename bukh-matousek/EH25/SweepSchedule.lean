module

public import EH25.SweepOrder

@[expose] public section

/-! Executable chronological schedule, including padding by empty visits. -/
namespace EH25.SweepOrder
variable {A : Type} [DecidableEq A]

def within (t : Pattern A) (a b : A) := decide (a = b ∨ t .eq a b = true)

def members (l : List A) (t : Pattern A) (k : Nat) :=
  (l.mergeSort (within t)).filter (fun a => rank l t a == k)

def forwards (l : List A) (t : Pattern A) (k : Nat) :=
  (members l t k).any (fun a => t .lt a a)

def visit (l : List A) (t : Pattern A) (k i : Nat) : List (Event A) :=
  (members l t k).map (fun a => (i,a))

def passList (l : List A) (t : Pattern A) (n k : Nat) : List (List (Event A)) :=
  let positions := if forwards l t k then List.range n else (List.range n).reverse
  positions.map (visit l t k)

/-- The number of passes is the number of names. Empty classes are harmless
because a visit with no decisions yields a single empty response. -/
def runs (l : List A) (t : Pattern A) (n : Nat) : List (List (Event A)) :=
  (List.range l.length).flatMap (passList l t n)

variable {l : List A} {t req : Pattern A} {n k i : Nat}

theorem visit_mem {x : Event A} :
    x ∈ visit l t k i ↔ x.1 = i ∧ x.2 ∈ l ∧ rank l t x.2 = k := by
  rcases x with ⟨j,a⟩
  simp [visit,members]
  rw [and_comm, eq_comm (a := i)]

theorem pass_mem {x : Event A} :
    x ∈ (passList l t n k).flatten ↔ x.1 < n ∧ x.2 ∈ l ∧ rank l t x.2 = k := by
  unfold passList
  rw [← List.flatMap_def]
  split <;> simp [visit_mem] <;> grind

private theorem flatten_flatMap {B C : Type} (xs : List B) (f : B → List (List C)) :
    (xs.flatMap f).flatten = xs.flatMap (fun x => (f x).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

namespace Valid
variable (h : Valid t req 3) (full : ∀ a, a ∈ l) (nd : l.Nodup)
include h

theorem sorted_names (l : List A) (nd : l.Nodup) :
    (l.mergeSort (within t)).Pairwise (fun a b => t .eq a b = true) := by
  have s : (l.mergeSort (within t)).Pairwise (fun a b => within t a b = true) := by
    apply List.pairwise_mergeSort
    · simp only [within, decide_eq_true_eq]
      intro a b c p q
      rcases p with rfl | p
      · exact q
      rcases q with rfl | q
      · exact Or.inr p
      exact Or.inr (h.chain (x := (0,a)) (y := (0,b)) (z := (0,c)) p q)
    · intro a b
      simp only [within, Bool.or_eq_true, decide_eq_true_eq]
      rcases h.total (0,a) (0,b) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) with e | e | e
      · exact Or.inl (Or.inl (congrArg Prod.snd e))
      · exact Or.inl (Or.inr e)
      · exact Or.inr (Or.inr e)
  have ne := (List.mergeSort_perm l (within t)).symm.nodup nd
  exact (s.and (List.nodup_iff_pairwise_ne.mp ne)).imp (fun e =>
    (of_decide_eq_true e.1).resolve_left e.2)

include full

theorem dir {a b : A} (ha : rank l t a = k) (hb : rank l t b = k) :
    if forwards l t k then fwd t a b else rev t a b := by
  have p := (h.rank_iff full).mp (ha.trans hb.symm)
  split
  next yes =>
    obtain ⟨c,hc,hcc⟩ := List.any_eq_true.mp yes
    have he : rank l t c = k := by simpa [members,full] using hc
    rcases (h.rank_iff full).mp (he.trans ha.symm) with q | q
    · exact p.resolve_right (h.no_mixed q)
    · exact False.elim (h.no_mixed (a := c) (b := c) ⟨hcc,hcc⟩ q)
  next no =>
    apply p.resolve_left
    intro q
    exact no (List.any_eq_true.mpr ⟨a,by simp [members,full,ha],
      (h.fwd_trans q ⟨q.2,q.1⟩).1⟩)

include nd

theorem sorted_pass (n k : Nat) : (passList l t n k).flatten.Pairwise (rel t) := by
  unfold passList
  rw [List.pairwise_flatten, List.pairwise_map]
  constructor
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    apply List.pairwise_map.mpr
    exact ((h.sorted_names l nd).filter _).imp (by
      intro a b e
      simpa [rel] using e)
  · split
    next yes =>
      apply List.pairwise_lt_range.imp
      intro i j ij x hx y hy
      obtain ⟨xi,_,rx⟩ := visit_mem.mp hx
      obtain ⟨yj,_,ry⟩ := visit_mem.mp hy
      have f : fwd t x.2 y.2 := by simpa [yes] using h.dir full rx ry
      simpa only [rel,xi,yj,Nat.compare_eq_lt.mpr ij] using f.1
    next no =>
      apply List.pairwise_reverse.mpr
      apply List.pairwise_lt_range.imp
      intro i j ij x hx y hy
      obtain ⟨xj,_,rx⟩ := visit_mem.mp hx
      obtain ⟨yi,_,ry⟩ := visit_mem.mp hy
      have r : rev t x.2 y.2 := by simpa [no] using h.dir full rx ry
      simpa only [rel,xj,yi,Nat.compare_eq_gt.mpr ij] using r.1

theorem sorted_runs (n : Nat) : (runs l t n).flatten.Pairwise (rel t) := by
  unfold runs
  rw [flatten_flatMap, List.pairwise_flatMap]
  refine ⟨fun k _ => h.sorted_pass full nd n k, List.pairwise_lt_range.imp ?_⟩
  intro k k' lt x hx y hy
  have p : sep t x.2 y.2 := (h.lt_iff full).mp (by
    rw [(pass_mem.mp hx).2.2,(pass_mem.mp hy).2.2]
    exact lt)
  exact h.sep_all p x.1 y.1

omit nd in
theorem runs_mem (n : Nat) (x : Event A) :
    x ∈ (runs l t n).flatten ↔ x.1 < n := by
  unfold runs
  rw [flatten_flatMap]
  simp only [List.mem_flatMap,List.mem_range,pass_mem,full,true_and]
  exact ⟨fun ⟨_,_,p,_⟩ => p, fun p => ⟨_,h.rank_bound full x.2,p,rfl⟩⟩

theorem runs_nodup (n : Nat) : (runs l t n).flatten.Nodup := by
  apply (h.sorted_runs full nd n).imp
  rintro x _ p rfl
  exact h.noCycle p p

end Valid
end EH25.SweepOrder
