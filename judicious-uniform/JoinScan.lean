module

public import BoundedReduction

@[expose] public section

open Finset
namespace AllColours.Bounded

/-- Costs are in units of 1/q. Masses have an independent scale.
The price suffix is part of the input and checked locally. -/
structure Grid where
  n : ℕ
  q : ℕ
  mass : ℕ
  cap : ℕ
  o : ℕ → ℕ
  x : ℕ → ℕ
  terminal : ℕ → ℕ
  late : ℕ → ℕ
  suffix : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ

namespace Grid
variable (G : Grid)

def cost (i j : ℕ) := G.o i + G.x i * G.terminal j
def room (i : ℕ) := G.cap - G.suffix i
def endpoint (i j k : ℕ) := (G.cost k j - G.room i) * G.hi k

def scan (i j u x m : ℕ) : ℕ → Bool
  | 0 => true
  | l+1 =>
    decide (u + x*G.terminal j + G.endpoint i j i + G.endpoint i j j ≤ G.room i*m) &&
    scan i (j+1) (u+G.o j*G.hi j) (x+G.x j*G.hi j) (m+G.lo j) l

def row (i : ℕ) : Bool :=
  decide (G.lo i ≤ G.hi i) && decide (G.late i ≤ G.suffix i) &&
  decide (i+1 < G.n → G.suffix (i+1) ≤ G.suffix i) &&
  decide (G.cost i i + G.suffix i ≤ G.cap) &&
  G.scan i (i+1) 0 0 0 (G.n-(i+1))

def check : Bool := (List.range G.n).all G.row

variable {G} {i j t : ℕ}

lemma spec (ok : G.check) (hi : i < G.n) :
    G.lo i ≤ G.hi i ∧ G.late i ≤ G.suffix i ∧
    (i+1 < G.n → G.suffix (i+1) ≤ G.suffix i) ∧ G.cost i i + G.suffix i ≤ G.cap ∧
    G.scan i (i+1) 0 0 0 (G.n-(i+1)) := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simpa only [row,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

lemma suffix_le (ok : G.check) (ht : t < G.n) (hit : i ≤ t) : G.late t ≤ G.suffix i := by
  apply (spec ok ht).2.1.trans
  induction t,hit using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ((spec ok (by omega : t < G.n)).2.2.1 ht).trans (ih (by omega))

lemma scan_sound (G : Grid) (i l : ℕ) {s : ℕ} (hs : i+1 ≤ s)
    (ok : G.scan i s (∑ k ∈ Ico (i+1) s, G.o k*G.hi k)
      (∑ k ∈ Ico (i+1) s, G.x k*G.hi k) (∑ k ∈ Ico (i+1) s, G.lo k) l)
    (hj : s ≤ j) (hj' : j < s+l) :
    (∑ k ∈ Ico (i+1) j, G.cost k j*G.hi k) + G.endpoint i j i + G.endpoint i j j ≤
      G.room i * ∑ k ∈ Ico (i+1) j, G.lo k := by
  induction l generalizing s with
  | zero => omega
  | succ l ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases hj.eq_or_lt with e|e
    · subst s
      have h := ok.1
      rw [sum_mul,← sum_add_distrib] at h
      refine le_trans (le_of_eq ?_) h
      congr 2
      exact sum_congr rfl (fun k _ => by unfold cost; ring)
    apply ih (s := s+1) (by omega) _ e (by omega)
    simpa only [sum_Ico_succ_top hs] using ok.2

theorem interior (ok : G.check) (h : i < j) (hj : j < G.n) :
    (∑ k ∈ Ico (i+1) j, G.cost k j*G.hi k) + G.endpoint i j i + G.endpoint i j j ≤
      G.room i * ∑ k ∈ Ico (i+1) j, G.lo k := by
  apply G.scan_sound i (G.n-(i+1)) le_rfl _ h (by omega)
  simpa using (spec ok (h.trans hj)).2.2.2.2

end Grid
end AllColours.Bounded
