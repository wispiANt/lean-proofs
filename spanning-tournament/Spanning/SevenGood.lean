module

public import Spanning.SevenSide
public import Spanning.UniformRows

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y S F Z P G B H I : List (Fin n)}

theorem submass (T : Digraph n) (H : List (Fin n)) (np : P.Nodup) (pf : P ⊆ F) :
    (P.map (entries T H)).sum ≤ (F.map (entries T H)).sum := by
  rw [entries_swap T P H,entries_swap T F H]
  induction H with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (entries_le (rev T) np pf i) ih

/-- A host predecessor of a good head must either consume one of the
excluded places or give a retained tournament arc. The two retained
groups are disjoint from the previously charged unsuitable vertices. -/
theorem good_count (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (eq : X.length = 7) (st : Stuck k T D X Y)
    (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y) (ns : S.Nodup)
    (nf : F.Nodup) (np : P.Nodup) (ng : G.Nodup) (ni : I.Nodup) (isub : I ⊆ S)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x)
    (mz : ∀ y, y ∈ Z ↔ y ∈ Y ∧ y ∉ F)
    (mp : ∀ y, y ∈ P ↔ y ∈ F ∧ 4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x)
    (mg : ∀ y, y ∈ G ↔ y ∈ P ∧ k-8 ≤ entries T Y y)
    (mb : ∀ z, z ∈ B ↔ z ∈ Z ∧ indeg T z < k+7)
    (mh : ∀ z, z ∈ H ↔ z ∈ Z ∧ k+7 ≤ indeg T z)
    (fk : k ≤ F.length)
    (suit : ∀ s ∈ S, s ∉ I → k + entries T X s < indeg T s ∧ 7 ≤ entries T Y s) :
    G.length*(k-7-(F.length-k)-B.length-I.length) + (P.map (entries T I)).sum ≤
      (F.map (entries T H)).sum + (P.map (entries T S)).sum := by
  let L := S.filter fun s => decide (s ∉ I)
  have ml (s) : s ∈ L ↔ s ∈ S ∧ s ∉ I := by simp [L]
  have gp : G ⊆ P := fun y yg => ((mg y).mp yg).1
  have pf : P ⊆ F := fun y yp => ((mp y).mp yp).1
  have row (y) (yg : y ∈ G) :
      k-7-(F.length-k)-B.length-I.length ≤ entries T H y + entries T L y := by
    obtain ⟨yp,loss⟩ := (mg y).mp yg
    obtain ⟨yf,q,x,hx,ok,yx⟩ := (mp y).mp yp
    have yy := ((mf y).mp yf).1
    let A := (List.finRange n).filter fun i => decide (D i y)
    let C := H.filter fun i => decide (T i y)
    let J := L.filter fun i => decide (T i y)
    have nd : A.Nodup := (List.nodup_finRange _).filter _
    have deg : 2*k-1 ≤ A.length := by
      have := strong_indeg h d.1 y
      rw [indeg_eq_filter] at this
      exact this
    have sub : A ⊆ X ++ (F.erase y ++ (B ++ (I ++ (C ++ J)))) := by
      intro z hz
      have zy : D z y := of_decide_eq_true (List.mem_filter.mp hz).2
      have ne : z ≠ y := fun e => d.1 y (e ▸ zy)
      simp only [List.mem_append,nf.mem_erase_iff]
      by_cases zx : z ∈ X
      · exact .inl zx
      right
      by_cases zf : z ∈ F
      · exact .inl ⟨ne,zf⟩
      right
      by_cases zi : z ∈ I
      · exact .inr (.inl zi)
      by_cases inY : z ∈ Y
      · have zz := (mz z).mpr ⟨inY,zf⟩
        by_cases low : indeg T z < k+7
        · exact .inl ((mb z).mpr ⟨zz,low⟩)
        have high := Nat.le_of_not_gt low
        have arc := (t.1.2 z y ne).resolve_right fun e =>
          st.high x hx ok y yy yx q z inY high ⟨e,zy⟩
        exact .inr (.inr (.inl (List.mem_filter.mpr
          ⟨(mh z).mpr ⟨zz,high⟩,decide_eq_true arc⟩)))
      have zs := (ms z).mpr ⟨zx,inY⟩
      obtain ⟨a,b⟩ := suit z zs zi
      have arc := (t.1.2 z y ne).resolve_right fun e =>
        st.sep x hx ok y yy yx q loss z zx inY a b ⟨e,zy⟩
      exact .inr (.inr (.inr (List.mem_filter.mpr
        ⟨(ml z).mpr ⟨zs,zi⟩,decide_eq_true arc⟩)))
    have count := nd.length_le_of_subset sub
    simp only [List.length_append,List.length_erase_of_mem yf] at count
    change k-7-(F.length-k)-B.length-I.length ≤ C.length + J.length
    omega
  have lower (A : List (Fin n)) (sub : A ⊆ G) :
      A.length*(k-7-(F.length-k)-B.length-I.length) ≤
        (A.map (entries T H)).sum + (A.map (entries T L)).sum := by
    induction A with
    | nil => simp
    | cons y A ih =>
      have := row y (sub (by simp))
      have := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      omega
  have nd : (I ++ L).Nodup := List.nodup_append.mpr
    ⟨ni,ns.filter _,fun i hi j hj e => ((ml j).mp hj).2 (e ▸ hi)⟩
  have sub : I ++ L ⊆ S := fun s hs =>
    (List.mem_append.mp hs).elim (fun e => isub e) (fun e => ((ml s).mp e).1)
  have separator (A : List (Fin n)) :
      (A.map (entries T I)).sum + (A.map (entries T L)).sum ≤ (A.map (entries T S)).sum := by
    induction A with
    | nil => simp
    | cons y A ih =>
      have le : entries T I y + entries T L y ≤ entries T S y := by
        have := entries_le T nd sub y
        rwa [entries,List.filter_append,List.length_append] at this
      simp only [List.map_cons,List.sum_cons]
      omega
  have := lower G (fun _ e => e)
  have := separator P
  have := submass T H ng gp
  have := submass T H np pf
  have := submass T L ng gp
  omega

end Spanning.SevenSide
