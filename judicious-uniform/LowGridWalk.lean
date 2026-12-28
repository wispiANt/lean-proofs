module

public import LowGrid

@[expose] public section

namespace AllColours.Bounded.Grid
open Pack

variable (G : Grid)

def rewind (i : ℕ) (p : Totals) : Totals :=
  ⟨p.u-G.o i*G.hi i,p.x-G.x i*G.hi i,p.m-G.lo i⟩

def atCol (j : ℕ) (p : Totals) : Col :=
  let d := p.u+p.x*G.terminal j
  ⟨d,d+G.cost j j*G.hi j,p.m,p.m+G.hi j,G.terminal j,1⟩

def atRow (i : ℕ) (p q : Totals) (cols : Col) :=
  let a : Coeff := ⟨G.room i,q.u,q.x,G.room i*q.m⟩
  let b : Coeff := ⟨G.room i,p.u+G.room i*G.hi i,p.x,G.room i*q.m⟩
  decide (G.lo i ≤ G.hi i) && decide (G.late i ≤ G.suffix i) &&
  decide (i+1 < G.n → G.suffix (i+1) ≤ G.suffix i) &&
  decide (G.cost i i + G.suffix i ≤ G.cap) &&
  (G.atCol i p).small && a.small && b.small && a.check cols && b.check cols

def walk : ℕ → Totals → Col → Bool
  | 0,_,_ => true
  | i+1,q,s =>
    let p := G.rewind i q
    G.atRow i p q s && walk i p ((G.atCol i p).prepend s)

def sweep := G.walk G.n (G.before G.n) ⟨0,0,0,0,0,0⟩

lemma rewind_eq (i : ℕ) : G.rewind i (G.before (i+1)) = G.before i := by
  simp [rewind,before]

lemma walk_ok (i : ℕ) (hi : i ≤ G.n)
    (h : G.walk i (G.before i) (G.columns i (G.n-i))) : ∀ j < i, G.fastRow j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [walk,rewind_eq,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · exact h.1
    exact ih (by omega) (by
      rw [show G.n-i = G.n-(i+1)+1 by omega,columns]
      exact h.2) j hl

theorem sweep_ok (h : G.sweep) : G.check := by
  apply G.fast_ok
  simp only [fastCheck,List.all_eq_true,List.mem_range]
  exact G.walk_ok G.n le_rfl (by rw [Nat.sub_self]; exact h)

end AllColours.Bounded.Grid
