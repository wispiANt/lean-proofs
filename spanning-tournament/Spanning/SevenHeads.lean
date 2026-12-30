module

public import Spanning.SevenHeadsCount
public import Spanning.SevenSideExcluded

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y S : List (Fin n)}

/-- Keep every head reached by a nonexcluded tail with at least four
internal losses. The deficit from k after removing the excluded tail
can only be filled by short heads, each saving at least k−10. -/
theorem seven_heads (hk : 15 ≤ k) (_hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (t : Tournament T) (h : Strong D (2*k-1)) (f : Floor k 7 T)
    (b : Bad k T X Y) (eq : X.length = 7) (st : Stuck k T D X Y)
    (ns : S.Nodup) (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y) :
    ∃ (F Z P G : List (Fin n)) (e : Nat),
      F.Nodup ∧ Z.Nodup ∧ P.Nodup ∧ G.Nodup ∧
      (∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x) ∧
      (∀ y, y ∈ Z ↔ y ∈ Y ∧ y ∉ F) ∧
      (∀ y, y ∈ P ↔ y ∈ F ∧ 4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x) ∧
      (∀ y, y ∈ G ↔ y ∈ P ∧ k-8 ≤ entries T Y y) ∧
      (e = 0 ∨ (e = 1 ∧ ∃ x ∈ X, Excluded k T X Y x)) ∧
      F.length + Z.length = Y.length ∧ k ≤ F.length ∧ F.length ≤ 2*k-13 ∧
      2*((F.map (entries T Z)).sum + (P.map (entries T S)).sum +
        (k-10)*(k-e-P.length)) + F.length*F.length ≤ (2*(k-7)+1)*F.length ∧
      2*(P.length-G.length) ≤ (P.map (entries T S)).sum := by
  obtain ⟨F,Z,nf,nz,part,mf,mz'⟩ := split_vertices Y (fun y => ∃ x ∈ X, D y x) b.ny
  have mz (y) : y ∈ Z ↔ y ∈ Y ∧ y ∉ F := by
    rw [mz',mf]
    exact ⟨fun p => ⟨p.1,fun m => p.2 m.2⟩,fun p => ⟨p.1,fun e => p.2 ⟨p.1,e⟩⟩⟩
  obtain ⟨E,A,ne,na,ea,me,ma⟩ := split_vertices X (Excluded k T X Y) b.nx
  have ex : E.length = 0 ∨ E.length = 1 ∧ ∃ x ∈ X, Excluded k T X Y x := by
    by_cases pos : 0 < E.length
    · obtain ⟨x,xe⟩ := List.exists_mem_of_length_pos pos
      obtain ⟨xx,excluded⟩ := (me x).mp xe
      have only : E ⊆ [x] := fun y ye => List.mem_singleton.mpr
        (unique_excluded t (by omega) f b eq y ((me y).mp ye).1 ((me y).mp ye).2 x xx excluded)
      have := ne.length_le_of_subset only
      simp only [List.length_singleton] at this
      exact .inr ⟨by omega,x,xx,excluded⟩
    exact .inl (by omega)
  have big : k ≤ Y.length := by have := b.size; omega
  have lower : k ≤ F.length := by
    obtain ⟨L,nl,bound,heads⟩ := available t h b b.nx (fun _ e => e) b.lx
    have := nl.length_le_of_subset (l₂ := F) fun y ly => (mf y).mpr (heads y ly)
    omega
  have upper : F.length ≤ 2*k-13 := by
    have fy : F ⊆ Y := fun y fy => ((mf y).mp fy).1
    have cap (y) (fy' : y ∈ F) : entries T F y ≤ k-7 := by
      obtain ⟨yy,x,xx,yx⟩ := (mf y).mp fy'
      exact Nat.le_trans (entries_le T nf fy y) (st.cap x xx y yy yx).2
    have := (score_limit t nf cap).1
    omega
  let p := fun y => decide (4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x)
  let q := fun y => decide (entries T Y y ≤ 3)
  let g := fun y => decide (k-8 ≤ entries T Y y)
  let P := F.filter p
  let G := P.filter g
  have np : P.Nodup := nf.filter _
  have mp (y) : y ∈ P ↔ y ∈ F ∧ 4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x :=
    by simp [P,p]
  have mg (y) : y ∈ G ↔ y ∈ P ∧ k-8 ≤ entries T Y y := by simp [G,g]
  obtain ⟨H,nh,bound,heads⟩ := available t h b na (fun x ax => ((ma x).mp ax).1) (by omega)
  have sub : H ⊆ P ++ F.filter q := by
    intro y yh
    obtain ⟨yy,x,xa,yx⟩ := heads y yh
    obtain ⟨xx,ok⟩ := (ma x).mp xa
    have yf := (mf y).mpr ⟨yy,x,xx,yx⟩
    apply List.mem_append.mpr
    by_cases many : 4 ≤ entries T Y y
    · exact .inl ((mp y).mpr ⟨yf,many,x,xx,ok,yx⟩)
    exact .inr (List.mem_filter.mpr ⟨yf,decide_eq_true (by omega : entries T Y y ≤ 3)⟩)
  have count := nh.length_le_of_subset sub
  rw [List.length_append] at count
  have deficit := Nat.mul_le_mul_left (k-10) (show k-E.length-P.length ≤ (F.filter q).length by omega)
  obtain ⟨budget,small⟩ := heads_budget hk t b eq st ns ms nf nz mf mz
  refine ⟨F,Z,P,G,E.length,nf,nz,np,np.filter _,mf,mz,mp,mg,ex,part,lower,upper,?_,small⟩
  change (F.map (entries T F)).sum + (F.map (entries T Z)).sum +
    (P.map (entries T S)).sum + (k-10)*(F.filter q).length ≤ (k-7)*F.length at budget
  have total := internal_count t nf
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

end Spanning.SevenSide
