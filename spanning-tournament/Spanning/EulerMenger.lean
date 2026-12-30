module

public import Spanning.Konig
public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {P B R L : List (Fin n)} {G : Digraph n}

/-- Match every vertex outside R to a distinct predecessor outside B.
Matching a vertex to itself records that it need not be used. A small
cover would leave a set H of unmatched left vertices. Adjoin the missing
terminals of B to H and delete them along with the exterior neighbors. -/
private theorem cover_matching (np : P.Nodup) (nb : B.Nodup)
    (bp : B ⊆ P) (br : ∀ i ∈ B, i ∉ R)
    (nl : L.Nodup) (ml : ∀ i, i ∈ L ↔ i ∈ P ∧ i ∉ R)
    (cut : ∀ W U : List (Fin n), W.Nodup → U.Nodup → W ⊆ P → U ⊆ P → B ⊆ U →
      (∀ i ∈ U, i ∉ R) → (∀ i ∈ U, i ∉ W → ∀ j ∈ P, G j i → j ∈ U ∨ j ∈ W) →
      B.length ≤ W.length) :
    ∃ M : List (Fin n × Fin n), M.length = L.length ∧
      (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
      ∀ e ∈ M, e.1 ∈ L ∧ e.2 ∈ P ∧ e.2 ∉ B ∧ (e.1 = e.2 ∨ G e.2 e.1) := by
  apply konig (E := fun i j => i ∈ L ∧ j ∈ P ∧ j ∉ B ∧ (i = j ∨ G j i))
  intro S T small
  apply Classical.byContradiction
  intro fail
  obtain ⟨D,H,nd,nh,len,md,mh⟩ := split_vertices L (· ∈ S) nl
  obtain ⟨J,K,nj,nk,part,mj,mk⟩ := split_vertices H (· ∈ B) nh
  let A := B.filter fun i => decide (i ∉ H)
  let N := P.filter fun i => decide (i ∈ T ∧ i ∉ H ∧ i ∉ B)
  have ma (i) : i ∈ A ↔ i ∈ B ∧ i ∉ H := by simp [A]
  have mn (i) : i ∈ N ↔ i ∈ P ∧ i ∈ T ∧ i ∉ H ∧ i ∉ B := by simp [N]
  have na : A.Nodup := nb.filter _
  have nn : N.Nodup := np.filter _
  have ds := nd.length_le_of_subset (l₂ := S) (fun i hi => ((md i).mp hi).2)
  have hp (i) (hi : i ∈ H) := (ml i).mp ((mh i).mp hi).1
  have force (i) (hi : i ∈ H) (j) (jp : j ∈ P) (jb : j ∉ B) (arc : i = j ∨ G j i) :
      j ∈ T := by
    obtain ⟨il,skipped⟩ := (mh i).mp hi
    exact Classical.byContradiction fun outside => fail ⟨i,j,skipped,outside,il,jp,jb,arc⟩
  have kn : (K ++ N).Nodup := by
    refine List.nodup_append.mpr ⟨nk,nn,?_⟩
    intro i ik j jn eq
    exact ((mn j).mp jn).2.2.1 (eq ▸ ((mk i).mp ik).1)
  have kt := kn.length_le_of_subset (l₂ := T) (by
    intro i hi
    rcases List.mem_append.mp hi with ik|ine
    · obtain ⟨ih,ib⟩ := (mk i).mp ik
      exact force i ih i (hp i ih).1 ib (.inl rfl)
    exact ((mn i).mp ine).2.1)
  have ja : (J ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨nj,na,?_⟩
    intro i ij j ja eq
    exact ((ma j).mp ja).2 (eq ▸ ((mj i).mp ij).1)
  have jb := ja.length_le_of_subset (l₂ := B) (fun i hi =>
    (List.mem_append.mp hi).elim (fun e => ((mj i).mp e).2) (fun e => ((ma i).mp e).1))
  have nw : (A ++ N).Nodup := by
    refine List.nodup_append.mpr ⟨na,nn,?_⟩
    intro i ia j jn eq
    exact ((mn j).mp jn).2.2.2 (eq ▸ ((ma i).mp ia).1)
  have nu : (H ++ A).Nodup := List.nodup_append.mpr
    ⟨nh,na,fun i ih j ja eq => ((ma j).mp ja).2 (eq ▸ ih)⟩
  have wp : A ++ N ⊆ P := fun i hi => (List.mem_append.mp hi).elim
    (fun e => bp ((ma i).mp e).1) (fun e => ((mn i).mp e).1)
  have up : H ++ A ⊆ P := fun i hi => (List.mem_append.mp hi).elim
    (fun e => (hp i e).1) (fun e => bp ((ma i).mp e).1)
  have bu : B ⊆ H ++ A := fun i ib => List.mem_append.mpr
    (or_iff_not_imp_left.mpr fun ih => (ma i).mpr ⟨ib,ih⟩)
  have dis (i) (hi : i ∈ H ++ A) : i ∉ R := (List.mem_append.mp hi).elim
    (fun e => (hp i e).2) (fun e => br i ((ma i).mp e).1)
  have bound := cut _ _ nw nu wp up bu dis (by
    intro i iu iw j jp arc
    have ih := (List.mem_append.mp iu).resolve_right (fun ia => iw (List.mem_append.mpr (.inl ia)))
    apply or_iff_not_imp_left.mpr
    intro ju
    have jb : j ∉ B := fun e => ju (bu e)
    have jh : j ∉ H := fun e => ju (List.mem_append.mpr (.inl e))
    exact List.mem_append.mpr (.inr ((mn j).mpr ⟨jp,force i ih j jp jb (.inr arc),jh,jb⟩)))
  rw [List.length_append] at bound kt jb
  omega

private theorem distinct_on {α β : Type} {f : α → β} {M : List α} (nd : (M.map f).Nodup)
    {a b : α} (ha : a ∈ M) (hb : b ∈ M) (eq : f a = f b) : a = b := by
  induction M with
  | nil => simp at ha
  | cons i l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl|rest <;> rcases List.mem_cons.mp hb with e|hb
    · exact e.symm
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩))
    · subst i
      exact False.elim (nd.1 (List.mem_map.mpr ⟨a,rest,eq⟩))
    exact ih nd.2 rest hb

private theorem incoming_one (G : Digraph n) (i)
    (unique : ∀ a b, G a i → G b i → a = b) : indeg G i ≤ 1 := by
  rw [indeg_eq_filter]
  let Q := (List.finRange n).filter fun j => decide (G j i)
  have nd : Q.Nodup := (List.nodup_finRange n).filter _
  have hit (j) (hj : j ∈ Q) : G j i := of_decide_eq_true (List.mem_filter.mp hj).2
  by_cases pos : 0 < Q.length
  · obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos pos
    exact nd.length_le_of_subset (l₂ := [a])
      (fun j hj => List.mem_singleton.mpr (unique j a (hit j hj) (hit a ha)))
  change Q.length ≤ 1
  omega

private theorem incoming_pos {G : Digraph n} {a i} (e : G a i) : 0 < indeg G i := by
  rw [indeg_eq_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true e⟩)

/-- Vertex-capacitated Menger in the form needed for the Euler correction.
The matching edges point from the right shore to the left. Discard loops
and opposite pairs together, preserving all net degrees. The remaining
arcs consist of vertex-disjoint paths and possibly disjoint cycles. -/
theorem euler_menger (np : P.Nodup) (nb : B.Nodup) (bp : B ⊆ P) (_rp : R ⊆ P)
    (br : ∀ i ∈ B, i ∉ R)
    (cut : ∀ W U : List (Fin n), W.Nodup → U.Nodup → W ⊆ P → U ⊆ P → B ⊆ U →
      (∀ i ∈ U, i ∉ R) → (∀ i ∈ U, i ∉ W → ∀ j ∈ P, G j i → j ∈ U ∨ j ∈ W) →
      B.length ≤ W.length) :
    ∃ A : Digraph n, (∀ i j, A i j → i ∈ P ∧ j ∈ P ∧ G i j ∧ ¬ A j i) ∧
      (∀ i, indeg A i ≤ 1 ∧ indeg (rev A) i ≤ 1) ∧
      (∀ i ∈ B, indeg A i = 1 ∧ indeg (rev A) i = 0) ∧
      (∀ i ∈ P, i ∉ R → indeg (rev A) i ≤ indeg A i) := by
  let L := P.filter fun i => decide (i ∉ R)
  have nl : L.Nodup := np.filter _
  have ml (i) : i ∈ L ↔ i ∈ P ∧ i ∉ R := by simp [L]
  obtain ⟨M,len,left,right,edge⟩ := cover_matching np nb bp br nl ml cut
  have full (i) (il : i ∈ L) : ∃ j, (i,j) ∈ M := by
    have mem : i ∈ M.map Prod.fst := by
      apply Classical.byContradiction
      intro miss
      have incl : i :: M.map Prod.fst ⊆ L := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|j'
        · exact il
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp j'
        exact (edge e he).1
      have le := (List.nodup_cons.mpr ⟨miss,left⟩).length_le_of_subset incl
      rw [List.length_cons,List.length_map,len] at le
      omega
    obtain ⟨⟨j,a⟩,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨a,h⟩
  let A : Digraph n := fun i j => (j,i) ∈ M ∧ (i,j) ∉ M
  have cap (i) : indeg A i ≤ 1 ∧ indeg (rev A) i ≤ 1 := by
    constructor
    · apply incoming_one
      intro a b ha hb
      exact congrArg Prod.snd (distinct_on left ha.1 hb.1 rfl)
    apply incoming_one
    intro a b ha hb
    exact congrArg Prod.fst (distinct_on right ha.1 hb.1 rfl)
  refine ⟨A,?_,cap,?_,?_⟩
  · intro i j arc
    obtain ⟨jl,ip,_,legal⟩ := edge _ arc.1
    have ne : j ≠ i := by
      intro eq
      subst j
      exact arc.2 arc.1
    exact ⟨ip,((ml j).mp jl).1,legal.resolve_left ne,fun back => arc.2 back.1⟩
  · intro i ib
    obtain ⟨j,ij⟩ := full i ((ml i).mpr ⟨bp ib,br i ib⟩)
    have none (a) (ai : (a,i) ∈ M) : False := (edge _ ai).2.2.1 ib
    have pos := incoming_pos (G := A) (i := i) (a := j) ⟨ij,none j⟩
    have := (cap i).1
    refine ⟨by omega,?_⟩
    rw [indeg_eq_filter]
    have empty : ((List.finRange n).filter fun a => decide (rev A a i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _ h
      have arc := of_decide_eq_true h
      exact none a arc.1
    rw [empty,List.length_nil]
  intro i ip ir
  obtain ⟨j,ij⟩ := full i ((ml i).mpr ⟨ip,ir⟩)
  have := (cap i).2
  by_cases ji : (j,i) ∈ M
  · rw [indeg_eq_filter]
    have empty : ((List.finRange n).filter fun a => decide (rev A a i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _ h
      have arc := of_decide_eq_true h
      have eq : a = j := congrArg Prod.fst (distinct_on right arc.1 ji rfl)
      exact arc.2 (eq.symm ▸ ij)
    rw [empty,List.length_nil]
    exact Nat.zero_le _
  have pos := incoming_pos (G := A) (i := i) (a := j) ⟨ij,ji⟩
  omega

end Spanning
