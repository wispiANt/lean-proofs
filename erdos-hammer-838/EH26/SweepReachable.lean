module

public import EH26.SweepHereditary

/-! Trim states before building the next powerset. The fuel is only an
upper bound. Exhaustion of fresh transitions returns immediately. -/

@[expose] public section
namespace EH26.Sweep.DFA
variable {X : Type} (d : DFA X) [DecidableEq d.Q] (alphabet : List X)

def edges (qs : List d.Q) := qs.flatMap fun q => alphabet.map (d.step q)

def grow (qs : List d.Q) : Nat → List d.Q
  | 0 => qs
  | k+1 => match (d.edges alphabet qs).find? (fun q => decide (q ∉ qs)) with
    | none => qs
    | some q => grow (q::qs) k

def Closed (qs : List d.Q) := ∀ q ∈ qs, ∀ x ∈ alphabet, d.step q x ∈ qs

def Seen (q : d.Q) := ∃ xs, Over (fun x => x ∈ alphabet) xs ∧ d.read d.start xs = q

omit [DecidableEq d.Q] in
theorem seen_step (q : d.Q) (h : d.Seen alphabet q) (x : X) (hx : x ∈ alphabet) :
    d.Seen alphabet (d.step q x) := by
  obtain ⟨xs,hs,rfl⟩ := h
  exact ⟨xs ++ [x],by simp [hs,hx],by rw [read_append]; rfl⟩

private theorem card {Q : Type} [DecidableEq Q] {xs ys : List Q} (h : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have mem : x ∈ ys := sub (by simp)
    obtain ⟨ne,h⟩ := List.nodup_cons.mp h
    have e : xs ⊆ ys.erase x := by
      intro y hy
      have ny : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ny).mpr (sub (by simp [hy]))
    have le := ih h e
    rw [List.length_erase_of_mem mem] at le
    have := List.length_pos_of_mem mem
    simp; omega

theorem grow_ok (qs : List d.Q) (k : Nat) (nd : qs.Nodup)
    (seen : ∀ q ∈ qs, d.Seen alphabet q) (enough : d.size < qs.length + k) :
    let out := d.grow alphabet qs k
    d.Closed alphabet out ∧ (∀ q ∈ out, d.Seen alphabet q) ∧ qs ⊆ out := by
  induction k generalizing qs with
  | zero =>
    obtain ⟨all,le,full⟩ := d.cover
    have h := card nd (show qs ⊆ all from fun _ _ => full _)
    omega
  | succ k ih =>
    rw [grow]
    split
    next h =>
      refine ⟨?_,seen,fun _ h => h⟩
      intro q hq x hx
      have hit : d.step q x ∈ d.edges alphabet qs :=
        List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem hx⟩
      simpa using List.find?_eq_none.mp h _ hit
    next q h =>
      have result := List.find?_some h
      have fresh : q ∉ qs := of_decide_eq_true result
      have possible : d.Seen alphabet q := by
        obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
        exact d.seen_step alphabet r (seen r hr) x hx
      have hs : ∀ r ∈ q::qs, d.Seen alphabet r :=
        List.forall_mem_cons.mpr ⟨possible,seen⟩
      obtain ⟨closed,each,sub⟩ := ih (q::qs) (List.nodup_cons.mpr ⟨fresh,nd⟩)
        hs (by simp; omega)
      exact ⟨closed,each,fun _ mem => sub (List.mem_cons_of_mem _ mem)⟩

def reach := d.grow alphabet [d.start] d.size

theorem reach_ok : d.Closed alphabet (d.reach alphabet) ∧
    (∀ q ∈ d.reach alphabet, d.Seen alphabet q) ∧ d.start ∈ d.reach alphabet := by
  have h := d.grow_ok alphabet [d.start] d.size (by simp)
    (by simp; exact ⟨[],over_nil _,rfl⟩) (by simp)
  exact ⟨h.1,h.2.1,h.2.2 (by simp)⟩

theorem closed_read (q : d.Q) (xs : List X) (hq : q ∈ d.reach alphabet)
    (h : Over (fun x => x ∈ alphabet) xs) : d.read q xs ∈ d.reach alphabet := by
  induction xs generalizing q with
  | nil => exact hq
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := (over_cons _ _ _).mp h
    exact ih _ ((d.reach_ok alphabet).1 _ hq _ hx) hs

def allPositive := (d.reach alphabet).all fun q =>
  alphabet.all fun x => d.final (d.step q x)

theorem allPositive_iff (full : ∀ x, x ∈ alphabet) :
    d.allPositive alphabet = true ↔ ∀ xs : List X, 0 < xs.length → d.accepts xs = true := by
  simp only [allPositive,List.all_eq_true,full,true_implies]
  constructor
  · intro h xs len
    have dec : ∃ ys x, xs = ys ++ [x] := by
      cases e : xs.reverse with
      | nil => simp at e; simp [e] at len
      | cons x ys => exact ⟨ys.reverse,x,by simpa using congrArg List.reverse e⟩
    obtain ⟨ys,x,rfl⟩ := dec
    unfold accepts fromState
    rw [read_append]
    exact h _ (d.closed_read alphabet _ ys (d.reach_ok alphabet).2.2 (fun x _ => full x)) x
  · intro h q hq x
    obtain ⟨xs,_,rfl⟩ := (d.reach_ok alphabet).2.1 _ hq
    have e := h (xs ++ [x]) (by simp)
    unfold accepts fromState at e
    rw [read_append] at e
    exact e

end EH26.Sweep.DFA
