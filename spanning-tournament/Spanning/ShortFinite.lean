module

public import Spanning.ShortStep
public import Spanning.ShortBase
public import Spanning.ShortTransfer

@[expose] public section
namespace Spanning
namespace Short
open Classical
variable {n k d : Nat} {D : Digraph n} {M : Fin n → Nat}

private theorem peak (pos : 0 < n) (M : Fin n → Nat) : ∃ x, ∀ i, M i ≤ M x := by
  have get (L : List (Fin n)) : ∃ x, ∀ i ∈ L, M i ≤ M x := by
    induction L with
    | nil => exact ⟨⟨0,pos⟩,by simp⟩
    | cons a L ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases le : M a ≤ M x
      · exact ⟨x,List.forall_mem_cons.mpr ⟨le,hx⟩⟩
      exact ⟨a,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun i hi => Nat.le_trans (hx i hi) (by omega)⟩⟩
  obtain ⟨x,hx⟩ := get (List.finRange n)
  exact ⟨x,fun i => hx i (List.mem_finRange _)⟩

theorem solve (hd : 9 ≤ d ∧ d ≤ 12) (hk : 2*d ≤ k) (hi : k ≤ 25) (hn : n = 2*k+d)
    (sc : Semicomplete D) (h : Strong D (2*k-1)) (p : Plan D d k M) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ ∀ i, Mark T (k+M i-1) i := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k rec =>
    by_cases eq : k = 2*d
    · apply base_marked hd eq (by omega) _ _ _ sc h
      · intro i
        apply Nat.le_trans (p.single i)
        subst k
        have cases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
        rcases cases with rfl|rfl|rfl|rfl <;> decide
      · intro L nd
        apply Nat.le_trans (p.budget L nd (L.length+5) (by omega))
        have e : cap d k (L.length+5) = cap d k 5 := by
          unfold cap
          rw [Nat.min_eq_right (by omega : 5 ≤ L.length+5)]
          rfl
        rw [e,eq]
        have cases : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
        rcases cases with rfl|rfl|rfl|rfl <;> decide
      rintro rfl L nd len
      apply Nat.le_trans (p.budget L nd 3 (by omega))
      rw [eq]
      decide
    obtain ⟨x,top⟩ := peak (by omega) M
    have lim := limits hd.1 hd.2 (by omega) hi (p.single x)
    obtain ⟨y,ne,len⟩ := choose_partner (by omega) hn sc h p x
    let C := conflicts D x y
    have small : C.length ≤ 4 := Nat.le_trans len lim.small
    obtain ⟨N,keep,inc,same,⟨W,nw,four,weak⟩,up⟩ :=
      bump M C (conflicts_nd D x y) small (by
        intro c4 i
        have := lim.small
        have := lim.four (by unfold C at c4; omega)
        have := top i
        omega)
    let E := fun z => z ∈ C
    have cover : ∃ L W : List (Fin n), L.length ≤ 4 ∧ W.length ≤ 2 ∧
        (L.length = 4 → W.length = 0) ∧ (∀ i, E i → i ∈ L) ∧ (∀ i, E i → N i < 2 → i ∈ W) :=
      ⟨C,W,small,nw,four,fun _ a => a,weak⟩
    have sizeE : ∃ L : List (Fin n), L.length ≤ conflictsMax d k (M x) ∧ ∀ i, E i → i ∈ L :=
      ⟨C,len,fun _ a => a⟩
    have off (z) (ez : E z) : z ≠ x ∧ z ≠ y := by
      have := conflict_mem.mp ez
      unfold Forced at this
      have := sc.1 z
      grind
    have ih {m : Nat} (f : Fin m → Fin n) (size : m+2 = n)
        (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j)
        (sd : Semicomplete (fun i j => D (f i) (f j)))
        (hs : Strong (fun i j => D (f i) (f j)) (2*(k-1)-1)) :
        ∃ T, Tournament T ∧ Subgraph T (fun i j => D (f i) (f j)) ∧ Strong T (k-1) ∧
          ∀ i, Mark T (k-1+N (f i)-1) i := by
      have plan := transfer (by omega) hn sc h p top lim ne len same up f avoid inj
      exact rec (k-1) (by omega) (by omega) (by omega) (by omega) sd hs plan
    have legal := conflict_legal sc x y
    have room := lim.room
    have high := lim.high
    have bound (i) : M i ≤ M x-2+2 := by have := top i; omega
    rcases sc.2 x y ne with xy|yx
    · exact short_step (E := E) (k := k) (e := M x-2) (by omega) (by omega) sc h ne cover
        sizeE (by omega) (by omega) inc keep off (fun f => ih f) bound xy legal
    exact short_step (E := E) (k := k) (e := M x-2) (by omega) (by omega) sc h ne.symm cover
      sizeE (by omega) (by omega) inc keep (fun z e => (off z e).symm)
      (fun f size avoid => ih f size (fun i => (avoid i).symm))
      bound yx (fun z zy zx e => (legal z zx zy e).symm)

end Short

theorem bangJensenJordan_short_finite {n k : Nat} {D : Digraph n}
    (hi : k ≤ 25) (lo : 2*k+9 ≤ n) (small : 2*n < 5*k)
    (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  have p : Short.Plan D (n-2*k) k (fun _ => 0) := by
    have zero (L : List (Fin n)) : (L.map fun _ => 0).sum = (0 : Nat) := by
      induction L with
      | nil => rfl
      | cons i L ih => simpa using ih
    exact ⟨fun L _ _ _ => by rw [zero]; omega,fun _ L _ => by rw [zero]; omega,by simp⟩
  obtain ⟨T,t,s,c,_⟩ := Short.solve (by omega) (by omega) hi (by omega) sc h p
  exact ⟨T,t,s,c⟩

end Spanning
