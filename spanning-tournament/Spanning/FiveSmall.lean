module

public import Spanning.PairCore
public import Spanning.PairExtension
public import Spanning.Parity
public import Spanning.PatternChoice

@[expose] public section
namespace Spanning
variable {n : Nat} {D : Digraph n}

/-- Remove a compatible pair, orient the core at the preceding threshold, then
attach the pair in opposite directions through every core vertex. -/
theorem pair_step {k : Nat} (hk : 4 ≤ k) (hn : 2*k+3 ≤ n) (hi : n ≤ 2*k+5)
    (ih : ∀ {m : Nat} {H : Digraph m}, m+2 = n → Semicomplete H → Strong H (2*k-1) →
      ∃ M, Tournament M ∧ Subgraph M H ∧ Strong M k)
    (d : Semicomplete D) (h : Strong D (2*k+1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T (k+1) := by
  obtain ⟨x,y,ne,xy,legal⟩ := legal_pair hk hn hi d h
  obtain ⟨P,ok,first,second⟩ := pattern_choice hk hn hi d h ne legal
  obtain ⟨U,sub,pairs,asym,core⟩ := pair_core hk hn ih d h ne
  let R := fun z => z ≠ x ∧ z ≠ y
  let T : Digraph n := fun a b =>
    (a = x ∧ b = y) ∨ (a = x ∧ R b ∧ P b) ∨ (a = y ∧ R b ∧ ¬ P b) ∨
    (R a ∧ P a ∧ b = y) ∨ (R a ∧ ¬ P a ∧ b = x) ∨ (R a ∧ R b ∧ U a b)
  have keep : Subgraph T D := by
    intro a b e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,r,p⟩|⟨rfl,r,p⟩|⟨r,p,rfl⟩|⟨r,p,rfl⟩|⟨_,_,u⟩
    · exact xy
    · exact ((ok _ r.1 r.2).1 p).1
    · exact ((ok _ r.1 r.2).2 p).1
    · exact ((ok _ r.1 r.2).1 p).2
    · exact ((ok _ r.1 r.2).2 p).2
    · exact sub _ _ u
  have t : Tournament T := by
    refine ⟨⟨fun a e => d.1 a (keep _ _ e),?_⟩,?_⟩
    · intro a b ab
      have p := pairs a b
      unfold T R
      grind
    · intro a b
      have p := asym a b
      unfold T R
      grind
  refine ⟨T,t,keep,pair_extension (by omega) (show T x y from .inl ⟨rfl,rfl⟩) ne ?_ ?_ ?_ ?_⟩
  · intro r nr sz A a b ha hb aa ab
    obtain ⟨i,j,hi,hj,ai,aj,e⟩ := core r nr sz A a b ha hb aa ab
    refine ⟨i,j,hi,hj,ai,aj,?_⟩
    simp only [List.mem_cons,not_or] at hi hj
    unfold T R
    grind
  · intro z zx zy
    unfold T R
    grind
  · intro r sz
    obtain ⟨z,zx,zy,out,p⟩ := first r sz
    refine ⟨z,zx,zy,out,?_⟩
    unfold T R
    grind
  · intro r sz
    obtain ⟨z,zx,zy,out,p⟩ := second r sz
    refine ⟨z,zx,zy,out,?_⟩
    unfold T R
    grind

/-- Pair insertion preserves the excess over the minimum order.
The base at four supplies all three initial orders. -/
theorem three_orders {k : Nat} (hk : 4 ≤ k) (hn : 2*k+1 ≤ n) (hi : n ≤ 2*k+3)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases base : k = 3
    · subst k
      exact bangJensenJordan_four hn d h
    rw [show 2*(k+1)-1 = 2*k+1 by omega] at h
    apply pair_step (k := k) (by omega) (by omega) (by omega) _ d h
    intro m H eq hd hs
    exact ih (by omega) (by omega) (by omega) hd hs

theorem five_small (hn : 11 ≤ n) (hi : n ≤ 13) (d : Semicomplete D) (h : Strong D 9) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 5 :=
  three_orders (by decide) hn hi d h

end Spanning
