module

public import Spanning.ShortLimits
public import Spanning.PairMorePartner

@[expose] public section
namespace Spanning.Short
open PairMore

structure Plan {n : Nat} (D : Digraph n) (d k : Nat) (M : Fin n → Nat) : Prop where
  budget : ∀ L : List (Fin n), L.Nodup → ∀ l, L.length ≤ l → (L.map M).sum ≤ cap d k l
  low : (∀ i, M i ≤ 1) → ∀ L : List (Fin n), L.Nodup → (L.map M).sum ≤ weak d k
  load : ∀ i, 0 < M i → loadAt D i + 2 ≤ 2*d

variable {n d k : Nat} {D : Digraph n} {M : Fin n → Nat} {x : Fin n}

theorem Plan.single (p : Plan D d k M) (i) : M i ≤ cap d k 1 := by
  simpa using p.budget [i] (by simp) 1 (by simp)

theorem Plan.remaining (p : Plan D d k M) (peak : ∀ i, M i ≤ M x)
    {L : List (Fin n)} (nd : L.Nodup) (fresh : x ∉ L) {l : Nat} (len : L.length ≤ l) :
    (L.map M).sum ≤ rest d k (M x) l := by
  have nl := List.nodup_cons.mpr ⟨fresh,nd⟩
  have lim := p.budget (x :: L) nl (l+1) (by simpa using len)
  rw [List.map_cons,List.sum_cons] at lim
  have sum (A : List (Fin n)) : (A.map M).sum ≤ M x * A.length := by
    induction A with
    | nil => simp
    | cons i A ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have := peak i
      omega
  have := Nat.le_trans (sum L) (Nat.mul_le_mul_left (M x) len)
  unfold rest
  split
  next one =>
    have w := p.low (fun i => Nat.le_trans (peak i) (Nat.le_of_eq one)) (x :: L) nl
    rw [List.map_cons,List.sum_cons] at w
    omega
  omega

theorem Plan.full (p : Plan D d k M) (peak : ∀ i, M i ≤ M x) (lim : Limits d k (M x))
    {L : List (Fin n)} (nd : L.Nodup) (fresh : x ∉ L) :
    (L.map M).sum + 2 ≤ weak d (k-1) := by
  have rem := p.remaining peak nd fresh (l := L.length+10) (by omega)
  have eq : cap d k (L.length+10+1) = cap d k 11 := by
    unfold cap
    rw [Nat.min_eq_right (show 5 ≤ L.length+10+1 by omega)]
    rfl
  have bound : cap d k 11 ≤ 10 := by
    unfold cap row
    split <;> decide
  apply Nat.le_trans _ lim.ones
  unfold rest at rem ⊢
  rw [eq] at rem
  rw [show 10+1 = 11 by rfl]
  by_cases zero : M x = 0
  · simp [zero] at rem ⊢
    exact rem
  omega

end Spanning.Short
