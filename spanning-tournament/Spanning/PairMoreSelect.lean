module

public import Spanning.PairMorePartner
public import Spanning.PairMoreBase

@[expose] public section
namespace Spanning.PairMore
open Classical
variable {n k : Nat} {D : Digraph n} {M : Fin n → Nat}

/-- At gap seven the last step may increase the total demand. At
gap eight there are five such steps, down from 21 to the base at 16. -/
def allowance (n k : Nat) := 2 + ((if n = 2*k+7 then 15 else 21)-k)

def maximum (n k : Nat) := if n = 40 ∧ k = 16 then 3 else 2

structure Plan (D : Digraph n) (k : Nat) (M : Fin n → Nat) : Prop where
  cap : ∀ i, M i ≤ maximum n k
  total : Limit M (allowance n k)
  load : ∀ i, 0 < M i → loadAt D i + 2 ≤ 2*(n-2*k)

private theorem peak (pos : 0 < n) (cap : ∀ i, M i ≤ 2) :
    ∃ x, ∀ i, M i ≤ M x := by
  by_cases two : ∃ i, M i = 2
  · obtain ⟨x,hx⟩ := two
    exact ⟨x,fun i => by rw [hx]; exact cap i⟩
  by_cases one : ∃ i, M i = 1
  · obtain ⟨x,hx⟩ := one
    exact ⟨x,fun i => by have := cap i; have : M i ≠ 2 := fun e => two ⟨i,e⟩; omega⟩
  refine ⟨⟨0,pos⟩,fun i => ?_⟩
  have := cap i
  have : M i ≠ 2 := fun e => two ⟨i,e⟩
  have : M i ≠ 1 := fun e => one ⟨i,e⟩
  omega

theorem select (range : (n = 2*k+7 ∧ 15 ≤ k) ∨ (n = 2*k+8 ∧ 17 ≤ k))
    (d : Semicomplete D) (h : Strong D (2*k-1)) (p : Plan D k M) :
    ∃ x y, x ≠ y ∧ (conflicts D x y).length ≤ 2 ∧
      (∀ i, i ≠ x → i ∈ conflicts D x y → M i + 1 ≤ maximum (n-2) (k-1)) ∧
      (∀ L : List (Fin n), L.Nodup → x ∉ L →
        (L.map M).sum + (conflicts D x y).length ≤ allowance (n-2) (k-1)) := by
  have cap (i) : M i ≤ 2 := by
    have := p.cap i
    unfold maximum at this
    split at this <;> omega
  obtain ⟨x,top⟩ := peak (by omega) cap
  have total (L : List (Fin n)) (nd : L.Nodup) (fresh : x ∉ L) :
      M x + (L.map M).sum ≤ allowance n k := p.total (x :: L) (List.nodup_cons.mpr ⟨fresh,nd⟩)
  by_cases zero : M x = 0
  · have bound := load_bound (k := k) (by omega) d h x
    obtain ⟨y,ne,lt⟩ := partner (k := k) (by omega) d h x 3 (by
      change (n-2*k-1)*loadAt D x < 3*(n-1)
      rcases range with a|a
      · rw [show n-2*k-1 = 6 by omega]; omega
      rw [show n-2*k-1 = 7 by omega]; omega)
    refine ⟨x,y,ne,by omega,fun i _ _ => ?_,fun L _ _ => ?_⟩
    · have := top i
      unfold maximum
      split <;> omega
    have empty (A : List (Fin n)) : (A.map M).sum = 0 := by
      induction A with
      | nil => rfl
      | cons i A ih =>
        have := top i
        simp [ih,show M i = 0 by omega]
    rw [empty]
    unfold allowance
    omega
  have load := p.load x (by omega)
  by_cases block : 18 ≤ k ∧ n = 2*k+8 ∧ ∃ z, z ≠ x ∧ M z = 2
  · obtain ⟨hk,hn,z,zx,mz⟩ := block
    have mx := top z
    have sz := total [z] (by simp) (by simp [Ne.symm zx])
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sz
    have budget : allowance n k ≤ 5 := by unfold allowance; split <;> omega
    obtain ⟨y,ne,le,no⟩ := avoid_double hk hn d h x z (by omega)
    refine ⟨x,y,ne,le,?_,?_⟩
    · intro i ix hit
      have iz : i ≠ z := fun e => no (e ▸ hit)
      have bound := total [z,i] (by simp [Ne.symm iz]) (by simp [Ne.symm zx,Ne.symm ix])
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
      unfold maximum
      split <;> omega
    intro L nd fresh
    have cost := total L nd fresh
    have a : n ≠ 2*k+7 := by omega
    have b : n-2 ≠ 2*(k-1)+7 := by omega
    simp only [allowance,a,b,ite_false] at cost ⊢
    omega
  obtain ⟨y,ne,le,one⟩ := choose range d h x (fun _ => load)
  refine ⟨x,y,ne,le,?_,?_⟩
  · intro i ix _
    have := cap i
    have hi := top i
    have sz := total [i] (by simp) (by simp [Ne.symm ix])
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sz
    have no : 18 ≤ k → n = 2*k+8 → M i ≠ 2 := fun a b e => block ⟨a,b,i,ix,e⟩
    rcases range with ⟨e,hk⟩|⟨e,hk⟩
    · simp only [allowance,e,ite_true] at sz
      have small : M i ≤ 1 := by omega
      unfold maximum
      split <;> omega
    by_cases more : 18 ≤ k
    · have := no more e
      unfold maximum
      split <;> omega
    rw [show n-2 = 40 by omega,show k-1 = 16 by omega]
    simp [maximum]
    omega
  intro L nd fresh
  have cost := total L nd fresh
  clear block load ne p total top cap d h
  rcases range with ⟨e,hk⟩|⟨e,hk⟩
  · rw [allowance,ite_eq_left e] at cost
    rw [allowance,ite_eq_left (show n-2 = 2*(k-1)+7 by omega)]
    by_cases large : 16 ≤ k
    · specialize one (.inl ⟨e,large⟩)
      omega
    omega
  rw [allowance,ite_eq_right (show n ≠ 2*k+7 by omega)] at cost
  rw [allowance,ite_eq_right (show n-2 ≠ 2*(k-1)+7 by omega)]
  by_cases large : 22 ≤ k
  · specialize one (.inr ⟨e,large⟩)
    omega
  omega

/-- The new prescription adds one at each conflict. Removing the two
endpoints drops the load there by at least two. -/
theorem transfer {m : Nat} {x y : Fin n} {E : Fin n → Prop}
    (d : Semicomplete D) (h : Strong D (2*k-1)) (hk : 1 ≤ k)
    (p : Plan D k M) (ne : x ≠ y) (mem : ∀ i, E i ↔ i ∈ conflicts D x y)
    (high : ∀ i, i ≠ x → i ∈ conflicts D x y → M i + 1 ≤ maximum (n-2) (k-1))
    (total : ∀ L : List (Fin n), L.Nodup → x ∉ L →
      (L.map M).sum + (conflicts D x y).length ≤ allowance (n-2) (k-1))
    (f : Fin m → Fin n) (size : m+2 = n)
    (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j)
    (cap : ∀ i, M i ≤ 2) :
    Plan (fun i j => D (f i) (f j)) (k-1) (fun i => M (f i) + if E (f i) then 1 else 0) := by
  have mn : n-2 = m := by omega
  rw [mn] at high total
  constructor
  · intro i
    split
    · rename_i hit
      exact high _ (avoid i).1 ((mem _).mp hit)
    have := cap (f i)
    unfold maximum
    split <;> omega
  · intro L nd
    let q (i : Fin n) := decide (E i)
    have sum (A : List (Fin m)) :
        (A.map (fun i => M (f i) + if E (f i) then 1 else 0)).sum =
          ((A.map f).map M).sum + ((A.map f).filter q).length := by
      induction A with
      | nil => simp
      | cons i A ih =>
        by_cases e : E (f i) <;> simp [q,e] at ih ⊢ <;> omega
    have nl : (L.map f).Nodup := nd.map f (fun i j ne e => ne (inj i j e))
    have fresh : x ∉ L.map f := by
      intro a
      obtain ⟨i,_,eq⟩ := List.mem_map.mp a
      exact (avoid i).1 eq
    have le := total _ nl fresh
    have count := List.Nodup.length_le_of_subset (nl.filter q) (l₂ := conflicts D x y)
      (fun i hi => (mem i).mp (of_decide_eq_true (List.mem_filter.mp hi).2))
    rw [sum]
    omega
  intro i pos
  by_cases hit : E (f i)
  · have a := load_bound hk d h (f i)
    have b := load_drop (D := D) f ne avoid inj i (conflict_mem.mp ((mem _).mp hit))
    omega
  simp only [hit,ite_false,Nat.add_zero] at pos
  have a := p.load (f i) pos
  have b := load_le D f inj i
  omega

end Spanning.PairMore
