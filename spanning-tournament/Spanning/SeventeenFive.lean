module

public import Spanning.SeventeenRows

@[expose] public section
namespace Spanning
open Classical Seventeen
variable {n : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

private theorem clean_five (m : Minimum T D) (b : Bad 17 T X Y) (eq : X.length = 5)
    (deg : ∀ i, 17 ≤ indeg T i) (_nl : L.Nodup) (ll : L.length = 1)
    (ml : ∀ i, i ∈ L ↔ i ∈ X ∧ indeg T i = 17) :
    ∃ x ∈ X, ∀ z, z ∉ X → z ∉ Y → T z x := by
  apply Classical.byContradiction
  intro no
  let p := fun i => decide (i ∈ L)
  have row (i) (ix : i ∈ X) :
      entries (rev T) X i ≤ 2 ∧ (i ∉ L → entries (rev T) X i ≤ 1) := by
    obtain ⟨z,zx,zy,iz⟩ : ∃ z, z ∉ X ∧ z ∉ Y ∧ T i z := by
      apply Classical.byContradiction
      intro miss
      exact no ⟨i,ix,fun z zx zy =>
        (m.1.1.2 z i (fun e => zx (e.symm ▸ ix))).resolve_right fun iz => miss ⟨z,zx,zy,iz⟩⟩
    have := five_wins_bound m.1 b.nx (List.nodup_cons.mpr ⟨zy,b.ny⟩)
      (fun j hj => by simp [b.disjoint m.1 j hj, show j ≠ z from fun e => zx (e ▸ hj)]) i
      (fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ iz) (b.cross i ix j))
    rw [List.length_cons] at this
    have := deg i
    have := b.size
    refine ⟨by omega,fun il => ?_⟩
    have ne : indeg T i ≠ 17 := fun e => il ((ml i).mpr ⟨ix,e⟩)
    omega
  have sum (S : List (Fin n)) (sub : S ⊆ X) :
      (S.map (entries (rev T) X)).sum ≤ S.length + (S.filter p).length := by
    induction S with
    | nil => simp
    | cons i S ih =>
      have bound := row i (sub (List.mem_cons_self ..))
      have recs := ih (fun j h => sub (List.mem_cons_of_mem _ h))
      by_cases il : i ∈ L <;> simp [p,il] at recs bound ⊢ <;> omega
  have le : (X.filter p).length ≤ L.length :=
    List.Nodup.length_le_of_subset (b.nx.filter p) fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have := sum X (fun _ h => h)
  have cnt := internal_count (rev_tournament m.1) b.nx
  rw [eq] at cnt
  omega

/-- The only equality case at seventeen forces a flexible triangle.
Its separator vertex receives no wins from X, and the chosen head in Y
has at least six internal predecessors. -/
theorem seventeen_five_move (hn : 54 ≤ n) (d : Semicomplete D) (h : Strong D 33)
    (m : Minimum T D) (b : Bad 17 T X Y) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = 17) :
    (∃ x ∈ X, indeg T x = 17 ∧ ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 18) ∨
    ((∀ i ∈ X, indeg T i ≤ 18) ∧
      (∀ i ∈ X, ∀ j ∈ X, indeg T i = 17 → indeg T j = 17 → i = j) ∧
      ∃ x ∈ X, (∀ z, z ∉ X → z ∉ Y → T z x) ∧
      ∃ y ∈ Y, D y x ∧ 6 ≤ entries T Y y ∧ indeg T y ≤ 18 ∧
      ∃ z, z ∉ X ∧ z ∉ Y ∧ (∀ i ∈ X, T z i) ∧ Flex T D y z ∧ D x z ∧ indeg T z = 18) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  let L := X.filter fun i => decide (indeg T i = 17)
  have ml (i) : i ∈ L ↔ i ∈ X ∧ indeg T i = 17 := by simp [L]
  have nl : L.Nodup := b.nx.filter _
  have sub : L ⊆ X := fun i il => ((ml i).mp il).1
  obtain ⟨a,ax,da⟩ := low
  have al := (ml a).mpr ⟨ax,da⟩
  have ll : 1 ≤ L.length := List.length_pos_of_mem al
  have big : 33 ≤ Y.length := by have := b.size; omega
  obtain ⟨R,A,B,C,F,H,e,counts,nr,na,nb,nc,nf,nh,fb,hb,ma,mb,mc,closed,cap,strict,hit,total⟩ :=
    block_witness_at (k := 17) (w := 1) (by decide) (by omega) d h m b
      (by omega) (by omega) big nl sub ll (fun i il => ((ml i).mp il).2) (by
        rintro ⟨i,il,y,yy,arc,q,dy⟩
        exact no ⟨i,sub il,((ml i).mp il).2,y,yy,arc,q,dy⟩)
  rw [eq] at counts
  obtain ⟨one,la,lb,lf,lh,cases⟩ := forced_sizes ll counts
  obtain ⟨lc,xr,allC,back⟩ := equality_rows d h m b eq nr na nb nc nf nh fb hb ma mb mc
    closed cap strict hit total la lb lf lh cases
  refine ⟨fun i ix => cap i (xr ix),?_,?_⟩
  · intro i ix j jx di dj
    have many : L ⊆ [a] := all_mem (by simp) nl (by simpa) (by simp [one])
    exact (List.mem_singleton.mp (many ((ml i).mpr ⟨ix,di⟩))).trans
      (List.mem_singleton.mp (many ((ml j).mpr ⟨jx,dj⟩))).symm
  obtain ⟨x,hx,clean⟩ := clean_five m b eq (minimum_indeg (k := 17) (by decide) (by omega) d h m)
    nl one ml
  have sx : [x] ⊆ X := by simpa
  obtain ⟨Q,nq,bound,heads⟩ := available (k := 17) m.1 h b (by simp) sx (by simp)
  simp only [List.length_singleton] at bound
  have qy : Q ⊆ Y := fun i iq => (heads i iq).1
  obtain ⟨y,yq,many⟩ : ∃ y ∈ Q, 6 ≤ entries T Y y := by
    apply Classical.byContradiction
    intro fail
    have := (score_limit (g := 5) m.1 nq (by
      intro i iq
      have := entries_le T nq qy i
      have ne : ¬ 6 ≤ entries T Y i := fun e => fail ⟨i,iq,e⟩
      omega)).1
    omega
  obtain ⟨yy,x',hx',yx⟩ := heads y yq
  obtain rfl := List.mem_singleton.mp hx'
  have yr := closed _ (xr hx) y ⟨b.cross _ hx y yy,yx⟩
  have dy := cap y yr
  have yb := (mb y).mpr ⟨yr,yy⟩
  obtain ⟨z,zc,yz⟩ : ∃ z ∈ C, T y z := by
    apply Classical.byContradiction
    intro fail
    have nd : (X ++ C).Nodup := List.nodup_append.mpr
      ⟨b.nx,nc,fun i ix j jc e => ((mc j).mp jc).2.1 (e ▸ ix)⟩
    let P := Y.filter fun i => decide (T i y)
    have nd' : ((X ++ C) ++ P).Nodup := by
      refine List.nodup_append.mpr ⟨nd,b.ny.filter _,?_⟩
      intro i hi j hj e
      subst j
      have iy := (List.mem_filter.mp hj).1
      exact (List.mem_append.mp hi).elim (fun ix => b.disjoint m.1 i ix iy)
        (fun ic => ((mc i).mp ic).2.2 iy)
    have cnt : ((X ++ C) ++ P).length ≤ indeg T y := by
      rw [indeg_eq_filter]
      apply nd'.length_le_of_subset
      intro i hi
      refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
      rcases List.mem_append.mp hi with p|q
      · apply decide_eq_true
        rcases List.mem_append.mp p with ix|ic
        · exact b.cross i ix y yy
        exact (m.1.1.2 i y (fun e => ((mc i).mp ic).2.2 (e.symm ▸ yy))).resolve_right
          fun yi => fail ⟨i,ic,yi⟩
      exact (List.mem_filter.mp q).2
    rw [List.length_append,List.length_append] at cnt
    change 6 ≤ P.length at many
    omega
  obtain ⟨zr,zx,zy⟩ := (mc z).mp zc
  obtain ⟨dz,beats⟩ := allC z zc
  exact ⟨_,hx,clean,y,yy,yx,many,dy,z,zx,zy,beats,
    ⟨yz,back y yr (.inr ⟨yb,by omega⟩) z zr yz⟩,
    back z zr (.inl zc) _ (xr hx) (beats _ hx),dz⟩

end Spanning
