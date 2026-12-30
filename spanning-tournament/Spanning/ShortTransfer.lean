module

public import Spanning.ShortPlan
public import Spanning.ShortBump

@[expose] public section
namespace Spanning.Short
open Classical PairMore
variable {n d k m : Nat} {D : Digraph n} {M N : Fin n → Nat} {x y : Fin n}

theorem choose_partner (hk : 1 ≤ k) (hn : n = 2*k+d) (sc : Semicomplete D)
    (h : Strong D (2*k-1)) (p : Plan D d k M) (x : Fin n) :
    ∃ y, x ≠ y ∧ (conflicts D x y).length ≤ conflictsMax d k (M x) := by
  have load : loadAt D x ≤ 2*d - (if M x = 0 then 0 else 2) := by
    split
    · have := load_bound hk sc h x
      omega
    have := p.load x (by omega)
    omega
  have lim : (n-2*k-1)*loadAt D x < (conflictsMax d k (M x)+1)*(n-1) := by
    rw [show n-2*k-1 = d-1 by omega,Nat.mul_comm (d-1)]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ load)
    unfold conflictsMax
    rw [hn,Nat.mul_comm _ (2*k+d-1)]
    exact Nat.lt_mul_div_succ (b := 2*k+d-1) _ (by omega)
  obtain ⟨y,ne,lt⟩ := partner hk sc h x _ lim
  exact ⟨y,ne,by omega⟩

theorem conflicts_nd (D : Digraph n) (x y) : (conflicts D x y).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange n).filter _,(List.nodup_finRange n).filter _,?_⟩
  intro i hi j hj eq
  subst j
  simp [Forced] at hi hj
  grind

def Update (M N : Fin n → Nat) (C : List (Fin n)) :=
  ∀ L : List (Fin n), L.Nodup →
    ((∀ i ∈ L, N i ≤ 1) → (L.map N).sum ≤ (L.map M).sum + 2) ∧
    ((L.map N).sum ≤ (L.map M).sum + min L.length C.length ∨
      (C.length = 4 ∧ (L.map N).sum ≤ 2 * min L.length C.length) ∨
      (C.length = 3 ∧ ∃ j : Nat, j ≤ 3 ∧ j ≤ L.length ∧ 1 ≤ j ∧
        ∃ A : List (Fin n), A ⊆ L ∧ A.Nodup ∧ A.length+j=L.length ∧ (L.map N).sum ≤ (A.map M).sum+j+1))

theorem transfer (hk : 1 ≤ k) (hn : n = 2*k+d) (sc : Semicomplete D)
    (h : Strong D (2*k-1)) (p : Plan D d k M) (peak : ∀ i, M i ≤ M x)
    (lim : Limits d k (M x)) (ne : x ≠ y)
    (len : (conflicts D x y).length ≤ conflictsMax d k (M x))
    (same : ∀ i, i ∉ conflicts D x y → N i = M i)
    (up : Update M N (conflicts D x y))
    (f : Fin m → Fin n) (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j) :
    Plan (fun i j => D (f i) (f j)) d (k-1) (fun i => N (f i)) := by
  have nd (L : List (Fin m)) (nl : L.Nodup) : (L.map f).Nodup :=
    nl.map f (fun i j ne e => ne (inj i j e))
  have fresh (L : List (Fin m)) : x ∉ L.map f := by
    intro a
    obtain ⟨i,_,eq⟩ := List.mem_map.mp a
    exact (avoid i).1 eq
  constructor
  · intro L nl l ll
    change (L.map (N ∘ f)).sum ≤ _
    rw [← List.map_map]
    have le : (L.map f).length ≤ l := by simpa
    have old := p.remaining peak (nd L nl) (fresh L) le
    rcases (up _ (nd L nl)).2 with basic|⟨four,cost⟩|⟨three,j,hj,jl,pos,A,sub,na,sz,cost⟩
    · have := lim.basic l
      omega
    · have := lim.small
      have := lim.double l (by omega)
      omega
    have rest := p.remaining peak na (fun e => fresh L (sub e)) (l := l-j) (by omega)
    have := lim.spike l j (by omega) hj (by omega) pos
    omega
  · intro low L nl
    change (L.map (N ∘ f)).sum ≤ _
    rw [← List.map_map]
    apply Nat.le_trans _ (p.full peak lim (nd L nl) (fresh L))
    apply (up _ (nd L nl)).1
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact low j
  intro i pos
  by_cases hit : f i ∈ conflicts D x y
  · have a := load_bound hk sc h (f i)
    have b := load_drop (D := D) f ne avoid inj i (conflict_mem.mp hit)
    omega
  rw [same _ hit] at pos
  have := p.load _ pos
  have := load_le D f inj i
  omega

end Spanning.Short
