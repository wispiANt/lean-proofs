module

public import Spanning.SevenAudit
public import Spanning.SevenSideReduce
public import Spanning.SevenHeads
public import Spanning.SevenZ
public import Spanning.SevenUnsuitable
public import Spanning.SevenGood
public import Spanning.SeventeenFloor
public import Spanning.PairTwoRecursion

@[expose] public section
namespace Spanning
open Classical SevenSide
variable {n k : Nat} {D T : Digraph n} {X Y : List (Fin n)}

theorem seven_improve (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (sub : Subgraph T D) (f : Floor k 7 T) (b : Bad k T X Y) (eq : X.length = 7) :
    Improves k T D X Y := by
  apply Classical.byContradiction
  intro fail
  have st := SevenSide.reduce hk hn t sub f b eq fail
  let S := (List.finRange n).filter fun z => decide (z ∉ X ∧ z ∉ Y)
  have ns : S.Nodup := (List.nodup_finRange n).filter _
  have ms (z) : z ∈ S ↔ z ∉ X ∧ z ∉ Y := by simp [S]
  obtain ⟨F,Z,P,G,e,nf,nz,np,ng,mf,mz,mp,mg,ex,len,fk,hf,mass,cost⟩ :=
    seven_heads hk hi hn t h f b eq st ns ms
  obtain ⟨B,H,nb,nh,_,mb,mh,ext,high⟩ := z_counts t h b eq st ns ms nf nz mf mz fk
  have pf : P ⊆ F := fun i p => ((mp i).mp p).1
  have py : P ⊆ Y := fun i p => ((mf i).mp (pf p)).1
  have by' : B ⊆ Y := fun i ib => ((mz i).mp ((mb i).mp ib).1).1
  have dis (i) (ip : i ∈ P) (ib : i ∈ B) := ((mz i).mp ((mb i).mp ib).1).2 (pf ip)
  obtain ⟨I,ni,isub,cap,suit,first,second⟩ := unsuitable hk t b eq ns ms np py nb by' dis ex
  have jr : (P.map (entries T I)).sum ≤ (P.map (entries T S)).sum := by
    rw [entries_swap,entries_swap T P]
    exact submass (rev T) P ni isub
  apply seven_audit hk hi fk hf (np.length_le_of_subset pf) (by rcases ex with h|h <;> omega)
    mass cost ext _ cap jr first second
  · intro lt
    exact good_count d h t eq st ms ns nf np ng ni isub mf mz mp mg mb mh fk (suit lt)
  intro small
  have ysize := b.size
  have gain := high P np (fun i p => (mp i).mp p) (by omega)
  have := submass T H np pf
  omega

theorem eighth_floor (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Floor k 8 V := by
  obtain ⟨T,m,f⟩ := seven_to_seventeen hk hi hn d h
  apply raise_floor m.1 m.2.1 f
  intro U X Y t sub floor b eq
  by_cases left : X.length = 7
  · exact seven_improve hk hi hn d h t sub floor b left
  have dr : Semicomplete (rev D) := ⟨d.1,fun x y ne => (d.2 x y ne).symm⟩
  obtain ⟨V,tv,sv,gone,safe⟩ := seven_improve hk hi hn dr (rev_strong h) (rev_tournament t)
    (rev_subgraph sub) floor.dual b.dual (by omega)
  refine ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,?_⟩
  intro A B c bound
  exact (safe B A c.dual (by rwa [Nat.min_comm])).dual

theorem through_middle (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 2*k+1 ≤ n) (mid : n ≤ 3*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  by_cases short : n ≤ 2*k+6
  · exact six_orders (by omega) hn short d h
  by_cases seven : n = 2*k+7
  · exact bangJensenJordan_gap_seven hk hi seven d h
  by_cases gap : 2*n < 5*k
  · exact bangJensenJordan_gap_eight (by omega) (by omega) (by omega) d h
  exact bangJensenJordan_interval (by omega) (by omega) (by omega) d h

theorem fifteen_sixteen (hk : 15 ≤ k) (hi : k ≤ 16) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  by_cases mid : n ≤ 3*k
  · exact through_middle hk (by omega) hn mid d h
  obtain ⟨T,t,s,f⟩ := eighth_floor hk (by omega) (by omega) d h
  apply finish_centre (by omega) (by omega) h t s
  rwa [show (k+1)/2 = 8 by omega]

end Spanning
