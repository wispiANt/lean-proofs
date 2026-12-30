module

public import Spanning.ShortReverse
public import Spanning.ShortBudget
public import Spanning.ShortCorrection
public import Spanning.Priority

@[expose] public section
namespace Spanning
namespace Euler
open Classical
variable {n k : Nat} {D : Digraph n}

private theorem short_risk_bound {d : Nat} {cost : Nat → Nat}
    (sc : Semicomplete D) (degree : ∀ i, 2*k-2 ≤ indeg D i ∧ 2*k ≤ weight D i)
    (hi : 2*n < 5*k)
    (budget : ∀ a, 3 ≤ a → a ≤ (n-k+1)/2 →
        d * (binom n a * (2^loss k a * (4^((n+1)/2))^(a-1))) ≤
          cost a * (2^saving k a * central ((n+1)/2)^(a-1))) :
    ShortRisk D k ((n-k+1)/2) d cost := by
  intro X _ nx lo le small few
  let P := List.finRange n
  have np : P.Nodup := List.nodup_finRange n
  have inside (i j) (_ : D i j) (_ : D j i) : i ∈ P ∧ j ∈ P := by simp [P]
  have valid : (∀ i ∈ X, tokenHalf D P (some i) ≤ k + X.length - 1) ∧
      (locked D X).length ≤ k-1 := ⟨small,few⟩
  let W := (sites n).filter fun i => decide (i ∉ X.map some)
  have mw (i) : i ∈ W ↔ i ∉ X.map some := by simp [W,sites_all]
  obtain ⟨E,I,pm,si,_,ins,inc,ext⟩ := euler_partition sc np inside nx mw
  have eq : (fun s => if Risk D P k X s then base D P s else 0) =
      charge Prod.fst (tokenHalf D P) (sites n) (fun s => flag D X k (off Prod.fst W s)) := by
    funext s
    have iff' := fails_off (D := D) (k := k) (s := s) mw
    unfold Risk base charge flag
    split <;> split <;> (try split) <;> (try split) <;> grind
  rw [eq]
  have sf : Symmetric (flag D X k) := by
    intro s t p
    simp only [flag,fails_tokens_perm p]
  apply expose (a := 2^saving k X.length) (b := 2^loss k X.length) (M := (n+1)/2)
    sf pm (fun i => by rw [mw]; have := sites_all i; grind)
    (fun i hi out => (mw i).mp out hi) (fun x hx => (ins x hx).1)
    ((sites_nd n).filter _) (some_nodup nx) (even_tokens sc np inside)
    (fun _ _ => sites_all _) _ (Nat.pow_pos (by decide))
  · rw [List.length_map,Nat.mul_assoc d]
    exact budget _ lo le
  · intro R pr
    obtain ⟨ne,ex⟩ := ext R pr
    exact local_count sc nx (fun i _ => (degree i).1) lo (by omega) valid.2 si ins inc ne ex
  intro i hi
  unfold tokenHalf
  simpa [P] using tokens_bound sc np i

end Euler
open Euler

/-- On the short interval it suffices to exclude cuts whose smaller side
has at most half the number of vertices surviving k−1 deletions. -/
theorem bangJensenJordan_short_large {k n : Nat} {D : Digraph n}
    (hk : 26 ≤ k) (lo : 2*k+9 ≤ n) (hi : 2*n < 5*k)
    (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  obtain ⟨E,se,sub,deg,dual⟩ := short_correction (d := n-2*k) (by omega)
    (by omega) (by omega) (by omega) sc h
  obtain ⟨d,cost,pos,small,budget⟩ := short_budget hk lo hi
  obtain ⟨T,t,te,fw,bw⟩ := short_reverse se deg dual pos small
    (short_risk_bound se deg hi budget) (short_risk_bound (rev_sc se) dual hi budget)
  refine ⟨T,t,fun i j e => sub i j (te i j e),strong_of_floor t (by omega) ?_⟩
  intro X Y b
  let m := (n-k+1)/2
  by_cases yl : Y.length ≤ m
  · exact False.elim (bw Y X b.dual (fun i _ => List.mem_finRange i) yl)
  have sz := b.size
  have lx := b.lx
  have cut : Bad k T (X.take m) Y := by
    refine ⟨b.nx.take,b.ny,?_,b.ly,?_,fun i ix => b.cross i (List.mem_of_mem_take ix)⟩
    · rw [List.length_take]; unfold m; omega
    · rw [List.length_take]; unfold m at *; omega
  exact False.elim (fw _ _ cut (fun i _ => List.mem_finRange i) (by rw [List.length_take]; exact Nat.min_le_left _ _))

end Spanning
