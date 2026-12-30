module

public import Spanning.EulerRestore

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k K : Nat} {T D : Digraph n}

/-- A one-sided orientation problem on at most 3k vertices.
All exterior predecessors allowed by D are already present. -/
def OneSide (n k : Nat) : Prop :=
  ∀ {D T : Digraph n} {P : List (Fin n)}, Semicomplete D → Strong D (2*k-1) →
    Tournament T → Subgraph T D → P.Nodup → P.length ≤ 3*k →
    (∀ i j, i ∉ P → j ∈ P → D i j → T i j) →
    ∃ U, Tournament U ∧ Subgraph U D ∧ Local T U P ∧ Expands k ((k+1)/2) P U

theorem region (m : Minimum T D) (lim : 2*K+1 ≤ 3*k) :
    ∃ P : List (Fin n), P.Nodup ∧ P.length ≤ 3*k ∧
      (∀ i ∈ P, indeg T i ≤ K) ∧ (∀ i, i ∉ P → K ≤ indeg T i) ∧
      (∀ i j, i ∉ P → j ∈ P → D i j → T i j) := by
  let seen := fun i => ∃ x, indeg T x < K ∧ Reach (Flex T D) [] x i
  let P := (List.finRange n).filter fun i => decide (seen i)
  have mp (i) : i ∈ P ↔ seen i := by simp [P]
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have cap (i) (ip : i ∈ P) : indeg T i ≤ K := by
    obtain ⟨x,l,p⟩ := (mp i).mp ip
    have := reachable_bound m p
    omega
  have small := (score_limit (g := K) m.1 np (by
    intro i hi
    have le : entries T P i ≤ indeg T i := by
      rw [indeg_eq_filter]
      exact entries_le T np (fun j _ => List.mem_finRange j) i
    exact Nat.le_trans le (cap i hi))).1
  refine ⟨P,np,by omega,cap,fun i out => Nat.le_of_not_gt fun low =>
    out ((mp i).mpr ⟨i,low,.refl (by simp)⟩),?_⟩
  intro i j out jp ij
  obtain ⟨x,lo,p⟩ := (mp j).mp jp
  exact (m.1.1.2 i j (fun e => out (e.symm ▸ jp))).resolve_right
    (fun ji => out ((mp i).mpr ⟨x,lo,.step p ⟨ji,ij⟩ (by simp)⟩))

/-- The low-indegree and low-outdegree problems can be solved successively.
After the first repair, all arcs incident to the second region are unchanged. -/
theorem split_directions (hk : 18 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (solve : OneSide n k) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  let a := (k+1)/2
  let K := k+a-1
  have lim : 2*K+1 ≤ 3*k := by unfold K a; omega
  have bound : k+a ≤ K+1 := by unfold K; omega
  obtain ⟨T,m⟩ := exists_minimum d
  obtain ⟨P,np,sp,cp,op,ep⟩ := region m lim
  obtain ⟨Q,nq,sq,cq,oq,eq⟩ := region (rev_minimum m) lim
  have dis (i) (ip : i ∈ P) (iq : i ∈ Q) : False := by
    have := cp i ip
    have := cq i iq
    have := indeg_add_rev m.1 i
    omega
  obtain ⟨A,ta,sa,la,ga⟩ := solve d h m.1 m.2.1 np sp ep
  obtain ⟨U,u,su,lu,gu,cu⟩ := restore m.1 m.2.1 cp bound ta sa la ga
  have dr : Semicomplete (rev D) := ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
  have keep (i j) (out : i ∉ Q) (jq : j ∈ Q) (e : rev D i j) : rev U i j := by
    apply (u.1.2 j i (fun r => out (r ▸ jq))).resolve_right
    intro ij
    exact m.1.2 _ _ (eq i j out jq e) ((lu i j ij).resolve_right (fun p => dis j p.2 jq))
  have lr : Local (rev T) (rev U) P := fun i j e =>
    (lu j i e).imp_right And.symm
  have cap (i) (iq : i ∈ Q) : indeg (rev U) i ≤ K := by
    rw [lr.outside (rev_tournament m.1) (rev_tournament u) i (fun ip => dis i ip iq)]
    exact cq i iq
  obtain ⟨B,tb,sb,lb,gb⟩ := solve dr (rev_strong h) (rev_tournament u) (rev_subgraph su) nq sq keep
  obtain ⟨V,v,sv,lv,gv,cv⟩ := restore (rev_tournament u) (rev_subgraph su) cap bound tb sb lb gb
  have back : Local U (rev V) Q := fun i j e => (lv j i e).imp_right And.symm
  have large (i) (out : i ∉ P) : K ≤ indeg (rev V) i := by
    by_cases iq : i ∈ Q
    · have := cv i iq
      have := indeg_add_rev v i
      omega
    rw [back.outside u (rev_tournament v) i iq, lu.outside m.1 u i out]
    exact op i out
  have dual (i) (out : i ∉ Q) : K ≤ indeg V i := by
    rw [lv.outside (rev_tournament u) v i out]
    by_cases ip : i ∈ P
    · have := cu i ip
      have := indeg_add_rev u i
      omega
    rw [lr.outside (rev_tournament m.1) (rev_tournament u) i ip]
    exact oq i out
  apply finish_centre (by omega) hn h (rev_tournament v) (rev_subgraph sv)
  intro X Y bad
  constructor
  · apply Nat.le_of_not_gt
    intro short
    have xp : X ⊆ P := by
      intro i ix
      apply Classical.byContradiction
      intro out
      have := large i out
      have := cut_degree (rev_tournament v) bad i ix
      unfold a at bound
      omega
    apply gu X Y _ xp (by unfold a; omega)
    exact ⟨bad.nx,bad.ny,bad.lx,bad.ly,bad.size,fun i ix j jy =>
      (back i j (bad.cross i ix j jy)).resolve_right (fun q => dis i (xp ix) q.1)⟩
  apply Nat.le_of_not_gt
  intro short
  apply gv Y X bad.dual _ (by unfold a; omega)
  intro i iy
  apply Classical.byContradiction
  intro out
  have := dual i out
  have := cut_degree v bad.dual i iy
  unfold a at bound
  omega

end Spanning.Euler
