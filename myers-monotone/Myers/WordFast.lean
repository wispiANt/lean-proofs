module

public import Myers.WordBranches

@[expose] public section

/-! Cache predecessor counts, with the same semantics even on words
with repeated letters. -/
namespace Myers.Word
noncomputable section
abbrev Cells := List (ℕ × ℕ × ℕ)

def inc (x : ℕ) (y r : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  bif Nat.blt y.1 x then
    (Nat.succ r.1, r.2.1, Nat.add r.2.2 y.2.1)
  else
    (r.1, bif Nat.blt x y.1 then Nat.succ r.2.1 else r.2.1, Nat.add r.2.2 y.2.2)

/-- Lower neighbours, higher neighbours and monotone triples ending at x. -/
def scanCounts (x : ℕ) (l : Cells) : ℕ × ℕ × ℕ :=
  @List.rec _ (fun _ => ℕ × ℕ × ℕ) (0,0,0) (fun y _ r => inc x y r) l

def cells (l : List ℕ) : Cells :=
  @List.rec _ (fun _ => Cells) [] (fun x _ t =>
    let c := scanCounts x t
    (x,c.1,c.2.1)::t) l

private theorem blt (x y : ℕ) : Nat.blt x y = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem counts_correct (x : ℕ) (l : List ℕ) :
    scanCounts x (cells l) = (l.countP (· < x), l.countP (x < ·), triples x l) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    change inc x (y,(scanCounts y (cells l)).1,(scanCounts y (cells l)).2.1)
      (scanCounts x (cells l)) = _
    rw [ih y, ih x, triples]
    rcases lt_trichotomy y x with h|h|h
    · simp [inc, blt, h, h.not_gt, contribution]
    · subst y
      simp [inc, blt, contribution]
    · simp [inc, blt, h, h.not_gt, contribution]

def step (f : ℕ → ℕ) (r : ℕ × ℕ) (m : ℕ) :=
  (bif Nat.blt r.1 m then m else r.1, Nat.add r.2 (f m))

def fastStats (f : ℕ → ℕ) (l : List ℕ) : ℕ × ℕ :=
  @List.rec _ (fun _ => ℕ × ℕ) (0,0) (fun x t r => step f r (scanCounts x (cells t)).2.2) l

theorem stats_fast (f : ℕ → ℕ) (l : List ℕ) : stats f l = fastStats f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [stats, ih]
    change _ = step f (fastStats f l) (scanCounts x (cells l)).2.2
    rw [counts_correct]
    by_cases h : (fastStats f l).1 < triples x l
    · simp [step, blt, h, max_eq_right h.le]
    · simp [step, blt, h, max_eq_left (not_lt.mp h)]

end
end Myers.Word

namespace Myers.Word
noncomputable section
def quickLive (f : ℕ → ℕ) (hi target budget gain left : ℕ) (q : List ℕ) : Bool :=
  let s := fastStats f q.reverse
  Nat.ble s.1 hi && Nat.blt (Nat.sub target s.2) (Nat.add budget (Nat.mul left gain))

def quickFinish (f : ℕ → ℕ) (target budget : ℕ) (K : Check) (q : List ℕ) : Bool :=
  Nat.ble budget (Nat.sub target (fastStats f q.reverse).2) || K q

theorem live_eq (f : ℕ → ℕ) (hi target budget gain : ℕ) :
    live f hi target budget gain = quickLive f hi target budget gain := by
  funext left q
  apply Bool.eq_iff_iff.mpr
  simp [live, quickLive, stats_fast]

theorem finish_eq (f : ℕ → ℕ) (target budget : ℕ) (K : Check) :
    finish f target budget K = quickFinish f target budget K := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [finish, quickFinish, stats_fast]

end
end Myers.Word
namespace Myers.Word
noncomputable section

theorem first_eq (h B t : ℕ) (K : Check) (p : List ℕ) :
    firstInsertion h B t K p = fun s =>
      visit (quickLive (credit h (t+1)) ((t+1).choose 2) (target h (t+1)) B
          (weight h (t+1) * (t-1)))
        (quickFinish (credit h (t+1)) (target h (t+1)) B K)
        (positions t p) (maxSize h (t+1) - p.length - 1)
        ((p.map (raise s.2)).insertIdx s.1 s.2) s.1 [s.2] := by
  funext s
  rw [firstInsertion, endCheck, live_eq, finish_eq]

theorem level_eq (h t N B : ℕ) (K : Check) :
    level h t N B K = fun p =>
      visit (quickLive (credit h (t+1)) ((t+1).choose 2) (target h (t+1)) B
          (weight h (t+1) * (t-1)))
        (quickFinish (credit h (t+1)) (target h (t+1)) B K)
        (positions t p) (N - p.length) p 0 [] := by
  funext p
  rw [level, check, live_eq, finish_eq]; rfl

theorem listed_eq (ps : List (List ℕ)) : listed ps = fun p => ps.contains p := by
  funext p
  exact (List.contains_eq_mem p ps).symm

end
end Myers.Word
