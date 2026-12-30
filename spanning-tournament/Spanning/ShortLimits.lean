module

public import Spanning.ShortLedger

@[expose] public section
namespace Spanning.Short

variable {d k r : Nat}

structure Limits (d k r : Nat) : Prop where
  small : conflictsMax d k r ≤ 4
  four : conflictsMax d k r = 4 → r = 0
  room : 2*(r-2)+conflictsMax d k r+5 ≤ d
  high : d+(r-2)+conflictsMax d k r+4 ≤ k
  ones : rest d k r 10 + 2 ≤ weak d (k-1)
  basic : ∀ l, rest d k r l + min l (conflictsMax d k r) ≤ cap d (k-1) l
  double : ∀ l, conflictsMax d k r = 4 → 2*min l (conflictsMax d k r) ≤ cap d (k-1) l
  spike : ∀ l j, 3 ≤ conflictsMax d k r → j ≤ 3 → j ≤ l → 1 ≤ j →
    rest d k r (l-j)+j+1 ≤ cap d (k-1) l

theorem limits (lo : 9 ≤ d) (hi : d ≤ 12) (a : 2*d < k) (b : k ≤ 25)
    (pr : r ≤ cap d k 1) : Limits d k r := by
  have test := checked lo hi a b
  simp only [Short.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at test
  have q := test.2 r (by omega)
  simp only [testR,pr,decide_true,(show (true == false) = false by decide),Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range] at q
  obtain ⟨⟨cm,cz,room,high,one⟩,table⟩ := q
  have total : cap d k 5 ≤ 8 := by
    have cases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      have cases : k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 := by omega
    all_goals rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | omega
  have trunc (l j : Nat) (hj : j ≤ 3) :
      rest d k r (l-j) = rest d k r (min l 10-j) := by
    by_cases h : l ≤ 10
    · rw [Nat.min_eq_left h]
    unfold rest
    have eq (x : Nat) (hx : 5 ≤ x) : cap d k x = cap d k 5 := by
      unfold cap
      rw [Nat.min_eq_right hx]
      rfl
    rw [eq (l-j+1) (by omega),eq (min l 10-j+1) (by omega)]
    have := Nat.mul_le_mul_left r (show 7 ≤ l-j by omega)
    have := Nat.mul_le_mul_left r (show 7 ≤ min l 10-j by omega)
    by_cases z : r = 0
    · simp [z]
    omega
  have t (l) := table (min l 10) (by omega)
  have e (l) : cap d (k-1) (min l 10) = cap d (k-1) l := by
    unfold cap
    rw [show min (min l 10) 5 = min l 5 by omega]
  have m (l) : min (min l 10) (conflictsMax d k r) = min l (conflictsMax d k r) := by omega
  refine ⟨cm,cz,room,high,one,?_,?_,?_⟩
  · intro l
    have p := (t l).1.1
    rw [e,m,← show rest d k r l = rest d k r (min l 10) from trunc l 0 (by decide)] at p
    exact p
  · intro l h
    have p := (t l).1.2 h
    rwa [e,m] at p
  intro l j hc hj jl pos
  have p := (t l).2 j (by omega) hc (by omega) pos
  rwa [e,← trunc l j hj] at p

end Spanning.Short
