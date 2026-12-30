module

public import Spanning.EightSideHeads
public import Spanning.SevenHeadsCount

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n : Nat} {T D : Digraph n} {X Y P S : List (Fin n)}

/-- A full head wins into the entire separator. Among its flexible
wins into the separator there are at most five possible endpoints,
because P already supplies fifteen exterior predecessors. -/
private theorem sep_bound (t : Tournament T) (b : Bad 17 T X Y)
    (st : Stuck T D X Y) (np : P.Nodup) (lp : 15 ≤ P.length)
    (full : ∀ i ∈ P, i ∈ Y ∧ eligible T D X Y i ∧ entries T Y i = 9)
    (win : ∀ i ∈ P, ∀ s, s ∉ X → s ∉ Y → T i s)
    (y) (yp : y ∈ P) (ns : S.Nodup)
    (outside : ∀ s ∈ S, s ∉ X ∧ s ∉ Y ∧ D s y) : S.length ≤ 5 := by
  have py : P ⊆ Y := fun i ip => (full i ip).1
  have row (s) (ss : s ∈ S) : entries T S s ≤ 2 := by
    obtain ⟨sx,sy,arc⟩ := outside s ss
    have allP (i) (ip : i ∈ P) := win i ip s sx sy
    have many : P.length ≤ entries T Y s :=
      np.length_le_of_subset fun i ip => List.mem_filter.mpr ⟨py ip,decide_eq_true (allP i ip)⟩
    have small : indeg T s ≤ 17 + entries T X s := by
      apply Nat.le_of_not_gt
      intro ge
      obtain ⟨yy,⟨x,hx,good,edge⟩,q⟩ := full y yp
      exact st.sep x hx good y yy edge q s sx sy ge (by omega) ⟨allP y yp,arc⟩
    have nd : ((X ++ P) ++ S).Nodup := by
      have xp : (X ++ P).Nodup := List.nodup_append.mpr
        ⟨b.nx,np,fun i ix j jp e => b.disjoint t j (e ▸ ix) (py jp)⟩
      refine List.nodup_append.mpr ⟨xp,ns,?_⟩
      intro i hi j hj e
      subst j
      exact (List.mem_append.mp hi).elim (outside i hj).1 (fun ip => (outside i hj).2.1 (py ip))
    have cnt : entries T ((X ++ P) ++ S) s ≤ indeg T s := by
      rw [indeg_eq_filter]
      exact entries_le T nd (fun i _ => List.mem_finRange i) s
    unfold entries at cnt
    simp only [List.filter_append,List.length_append,
      List.filter_eq_self.mpr (fun i ip => decide_eq_true (allP i ip))] at cnt
    change entries T X s + P.length + entries T S s ≤ _ at cnt
    omega
  exact (score_limit t ns row).1

theorem eight_impossible (hn : 52 ≤ n) (d : Semicomplete D) (h : Strong D 33)
    (t : Tournament T) (b : Bad 17 T X Y) (eq : X.length = 8) (st : Stuck T D X Y) : False := by
  let S := (List.finRange n).filter fun i => decide (i ∉ X ∧ i ∉ Y)
  have ns : S.Nodup := (List.nodup_finRange n).filter _
  have ms (i) : i ∈ S ↔ i ∉ X ∧ i ∉ Y := by simp [S,List.mem_finRange]
  obtain ⟨F,Z,P,B,nf,lf,np,lp,lb,mz,mb,full,y,yp,loss⟩ := full_heads hn t h b eq st ns ms
  obtain ⟨yy,yf,ok,q⟩ := full y yp
  let W := S.filter fun i => decide (D i y)
  have nw : W.Nodup := ns.filter _
  have outside (i) (iw : i ∈ W) : i ∉ X ∧ i ∉ Y ∧ D i y := by
    simpa [W,ms,and_assoc] using iw
  have win (i) (ip : i ∈ P) (s) (sx : s ∉ X) (sy : s ∉ Y) : T i s := by
    obtain ⟨iy,_,⟨x,hx,good,edge⟩,q'⟩ := full i ip
    have deg := st.low x hx good i iy edge q'
    rw [SevenSide.head_degree t b ns ms i iy] at deg
    apply (t.1.2 i s (fun e => sy (e ▸ iy))).resolve_right
    intro miss
    have pos : 0 < entries T S i := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨(ms s).mpr ⟨sx,sy⟩,decide_eq_true miss⟩)
    omega
  have small := sep_bound t b st np lp
    (fun i ip => ⟨(full i ip).1,(full i ip).2.2⟩) win y yp nw outside
  let A := (List.finRange n).filter fun i => decide (D i y)
  let Q := Z.filter fun i => decide (T i y)
  have sub : A ⊆ (((X ++ F.erase y) ++ B) ++ Q) ++ W := by
    intro i ia
    have arc : D i y := of_decide_eq_true (List.mem_filter.mp ia).2
    have ne : i ≠ y := fun e => d.1 y (e ▸ arc)
    simp only [List.mem_append]
    by_cases ix : i ∈ X
    · exact .inl (.inl (.inl (.inl ix)))
    by_cases iy : i ∈ Y
    · by_cases fi : i ∈ F
      · exact .inl (.inl (.inl (.inr (nf.mem_erase_iff.mpr ⟨ne,fi⟩))))
      have iz := (mz i).mpr ⟨iy,fi⟩
      by_cases low : indeg T i < 25
      · exact .inl (.inl (.inr ((mb i).mpr ⟨iz,low⟩)))
      obtain ⟨x,hx,good,edge⟩ := ok
      have iy' := (t.1.2 i y ne).resolve_right
        (fun yi => st.high x hx good y yy edge (by omega) i iy (by omega) ⟨yi,arc⟩)
      exact .inl (.inr (List.mem_filter.mpr ⟨iz,decide_eq_true iy'⟩))
    exact .inr (List.mem_filter.mpr ⟨(ms i).mpr ⟨ix,iy⟩,decide_eq_true arc⟩)
  have na : A.Nodup := (List.nodup_finRange n).filter _
  have count := na.length_le_of_subset sub
  simp only [List.length_append,List.length_erase_of_mem yf] at count
  have ge : 33 ≤ A.length := by
    have := strong_indeg h d.1 y
    rwa [indeg_eq_filter] at this
  change Q.length ≤ 1 at loss
  omega

end Spanning.EightSide
