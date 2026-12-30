module

public import Spanning.EightSide
public import Spanning.SevenZ

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n : Nat} {T D : Digraph n} {X Y S F Z P : List (Fin n)}

def eligible (T D : Digraph n) (X Y : List (Fin n)) (y : Fin n) : Prop :=
  ∃ x ∈ X, ¬ Exceptional T X Y x ∧ D y x

private theorem arithmetic {f p g z t L M : Nat}
    (low : 17 ≤ f) (high : f ≤ 19) (size : 28 ≤ f+z) (pg : p ≤ g) (gf : g ≤ f)
    (budget : f*f + 2*(L+32) ≤ 19*f + 2*(g+p))
    (loss : t*(f-17+1) + t*(t-1)/2 + M ≤ L)
    (retained : t < z → g ≤ f-17+t+M) :
    f = 17 ∧ 15 ≤ p ∧ t ≤ 2 ∧ L ≤ 19 := by
  have square : f*f ≥ 34*f-289 := by
    rcases (show f = 17 ∨ f = 18 ∨ f = 19 by omega) with rfl|rfl|rfl <;> decide
  have tall : t*(t-1) + t = t*t := by
    rw [Nat.mul_sub,Nat.mul_one]
    have : t ≤ t*t := by
      by_cases pos : 1 ≤ t
      · simpa using Nat.mul_le_mul_left t pos
      have : t = 0 := by omega
      omega
    omega
  have small : t < z := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_right t (show 9 ≤ t by omega)
    omega
  have ge := Nat.mul_le_mul_left t (show 1 ≤ f-17+1 by omega)
  rw [Nat.mul_one] at ge
  have := retained small
  have full : f = 17 := by omega
  by_cases three : 3 ≤ t
  · have := Nat.mul_le_mul_right t three
    omega
  omega

private theorem candidates (t : Tournament T) (h : Strong D 33) (b : Bad 17 T X Y)
    (eq : X.length = 8) (big : 28 ≤ Y.length) (_nf : F.Nodup)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x) :
    16 ≤ (F.filter fun y => decide (eligible T D X Y y)).length := by
  obtain ⟨E,A,ne,na,ea,me,ma⟩ := split_vertices X (Exceptional T X Y) b.nx
  have small : E.length ≤ 1 := by
    by_cases pos : 0 < E.length
    · obtain ⟨x,xe⟩ := List.exists_mem_of_length_pos pos
      obtain ⟨xx,ex⟩ := (me x).mp xe
      have only : E ⊆ [x] := fun y ye => List.mem_singleton.mpr
        (unique_exception t y ((me y).mp ye).1 ((me y).mp ye).2 x xx ex)
      exact ne.length_le_of_subset only
    omega
  obtain ⟨H,nh,bound,heads⟩ := available t h b na (fun x ax => ((ma x).mp ax).1) (by omega)
  have sub : H ⊆ F.filter fun y => decide (eligible T D X Y y) := by
    intro y yh
    obtain ⟨yy,x,xa,yx⟩ := heads y yh
    obtain ⟨xx,ok⟩ := (ma x).mp xa
    exact List.mem_filter.mpr ⟨(mf y).mpr ⟨yy,x,xx,yx⟩,decide_eq_true ⟨x,xx,ok,yx⟩⟩
  have := nh.length_le_of_subset sub
  omega

/-- For each eligible head count one unit if its score is at least eight
and one more at score nine. Both missing units are paid from its shortfall. -/
theorem full_heads (hn : 52 ≤ n) (t : Tournament T) (h : Strong D 33) (b : Bad 17 T X Y)
    (eq : X.length = 8) (st : Stuck T D X Y) (ns : S.Nodup)
    (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y) :
    ∃ F Z P B : List (Fin n), F.Nodup ∧ F.length = 17 ∧ P.Nodup ∧ 15 ≤ P.length ∧
      B.length ≤ 2 ∧ (∀ i, i ∈ Z ↔ i ∈ Y ∧ i ∉ F) ∧
      (∀ i, i ∈ B ↔ i ∈ Z ∧ indeg T i < 25) ∧
      (∀ y ∈ P, y ∈ Y ∧ y ∈ F ∧ eligible T D X Y y ∧ entries T Y y = 9) ∧
      ∃ y ∈ P, entries T Z y ≤ 1 := by
  have big : 28 ≤ Y.length := by have := b.size; omega
  obtain ⟨F,Z,nf,nz,part,mf,mz'⟩ := split_vertices Y (fun y => ∃ x ∈ X, D y x) b.ny
  have mz (y) : y ∈ Z ↔ y ∈ Y ∧ y ∉ F := by
    rw [mz',mf]
    exact ⟨fun p => ⟨p.1,fun m => p.2 m.2⟩,fun p => ⟨p.1,fun e => p.2 ⟨p.1,e⟩⟩⟩
  have lower : 17 ≤ F.length := by
    obtain ⟨L,nl,bound,heads⟩ := available t h b b.nx (fun _ e => e) b.lx
    have := nl.length_le_of_subset (l₂ := F) fun y ly => (mf y).mpr (heads y ly)
    omega
  have fy : F ⊆ Y := fun y fy => ((mf y).mp fy).1
  have cap (y) (fy' : y ∈ F) : entries T Y y ≤ 9 := by
    obtain ⟨yy,x,xx,yx⟩ := (mf y).mp fy'
    exact st.cap x xx y yy yx
  have upper := (score_limit t nf (g := 9)
    (fun i fi => Nat.le_trans (entries_le T nf fy i) (cap i fi))).1
  let ok (i) := eligible T D X Y i ∧ 8 ≤ entries T Y i
  let g (i) := decide (ok i)
  let p (i) := decide (eligible T D X Y i ∧ entries T Y i = 9)
  let a (i) := decide (eligible T D X Y i)
  let G := F.filter g
  let P := F.filter p
  have ng : G.Nodup := nf.filter _
  have np : P.Nodup := nf.filter _
  have mp (y) (yp : y ∈ P) : y ∈ Y ∧ y ∈ F ∧ eligible T D X Y y ∧ entries T Y y = 9 := by
    obtain ⟨yf,e⟩ := List.mem_filter.mp yp
    exact ⟨fy yf,yf,of_decide_eq_true e⟩
  have pg : P ⊆ G := fun i ip => List.mem_filter.mpr
    ⟨(mp i ip).2.1,decide_eq_true ⟨(mp i ip).2.2.1,by have := (mp i ip).2.2.2; omega⟩⟩
  have gf : G ⊆ F := fun _ ig => (List.mem_filter.mp ig).1
  have nd : (F ++ Z).Nodup := List.nodup_append.mpr
    ⟨nf,nz,fun i fi j zj e => ((mz j).mp zj).2 (e ▸ fi)⟩
  have sub : F ++ Z ⊆ Y := fun i hi =>
    (List.mem_append.mp hi).elim (fun fi => fy fi) (fun zi => ((mz i).mp zi).1)
  have budget (R : List (Fin n)) (rf : R ⊆ F) :
      (R.map (entries T F)).sum + (R.map (entries T Z)).sum + 2*(R.filter a).length ≤
        9*R.length + (R.filter g).length + (R.filter p).length := by
    induction R with
    | nil => simp
    | cons i R ih =>
      have fi := rf (List.mem_cons_self ..)
      have recs := ih (fun _ e => rf (List.mem_cons_of_mem _ e))
      have le := entries_le T nd sub i
      have bound := cap i fi
      have le' : entries T F i + entries T Z i ≤ entries T Y i := by
        rwa [entries,List.filter_append,List.length_append] at le
      by_cases good : eligible T D X Y i
      · rcases (show entries T Y i = 9 ∨ entries T Y i = 8 ∨ entries T Y i < 8 by omega) with e|e|e
        · simp [a,p,g,ok,good,e] at recs ⊢
          omega
        · simp [a,p,g,ok,good,e] at recs ⊢
          omega
        simp [a,p,g,ok,good,show entries T Y i ≠ 9 by omega,show ¬ 8 ≤ entries T Y i by omega] at recs ⊢
        omega
      simp [a,p,g,ok,good] at recs ⊢
      omega
  have many : 16 ≤ (F.filter a).length := candidates t h b eq big nf mf
  have budget' : F.length*F.length + 2*((F.map (entries T Z)).sum + 32) ≤
      19*F.length + 2*(G.length + P.length) := by
    have := budget F (fun _ e => e)
    have := internal_count t nf
    unfold G P
    omega
  obtain ⟨B,H,_nb,_nh,partZ,mb,_mh,cost,ret⟩ := SevenSide.z_counts_at t h b ok (by
    rintro i fi ⟨⟨x,hx,good,edge⟩,q⟩ z zy high
    rw [eq] at high
    exact st.high x hx good i (fy fi) edge q z zy high) ns ms nf nz mf mz lower
  rw [eq] at mb
  have recov := ret G ng (fun y yg => ⟨gf yg,of_decide_eq_true (List.mem_filter.mp yg).2⟩)
  have inc (R : List (Fin n)) :
      ((R.filter g).map (entries T H)).sum ≤ (R.map (entries T H)).sum := by
    induction R with
    | nil => simp
    | cons i R ih =>
      by_cases gi : g i = true <;> simp [gi] <;> omega
  have enough : (G.map (entries T H)).sum ≤ (F.map (entries T H)).sum := inc F
  obtain ⟨lf,lp,lb,total⟩ := arithmetic (z := Z.length) (t := B.length)
    (M := (F.map (entries T H)).sum) lower upper (by omega)
    (np.length_le_of_subset pg) (ng.length_le_of_subset gf) budget' (by omega)
    (fun lt => Nat.le_trans (recov lt) (Nat.add_le_add_left enough _))
  refine ⟨F,Z,P,B,nf,lf,np,lp,lb,mz,mb,mp,?_⟩
  apply Classical.byContradiction
  intro no
  have loss (R : List (Fin n)) (rf : R ⊆ F) :
      2*(R.filter p).length ≤ (R.map (entries T Z)).sum := by
    induction R with
    | nil => simp
    | cons i R ih =>
      have := ih (fun _ e => rf (List.mem_cons_of_mem _ e))
      by_cases pi : p i = true
      · have ip : i ∈ P := List.mem_filter.mpr ⟨rf (List.mem_cons_self ..),pi⟩
        have many : ¬ entries T Z i ≤ 1 := fun e => no ⟨i,ip,e⟩
        simp [pi]
        omega
      simp [pi]
      omega
  have le : 2*P.length ≤ (F.map (entries T Z)).sum := loss F (fun _ h => h)
  omega

end Spanning.EightSide
