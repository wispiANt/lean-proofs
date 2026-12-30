module

public import Spanning.SevenSide

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y S F Z P : List (Fin n)}

theorem head_retained (t : Tournament T) (st : Stuck k T D X Y)
    (mp : ∀ y, y ∈ P ↔ y ∈ F ∧ 4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x)
    (fy : F ⊆ Y) (z) (zy : z ∈ Y) (high : k+7 ≤ indeg T z) (p) (hp : p ∈ P)
    (ne : z ≠ p) (dp : D z p) : T z p := by
  obtain ⟨pf,q,x,hx,ok,px⟩ := (mp p).mp hp
  exact (t.1.2 z p ne).resolve_right fun pz =>
    st.high x hx ok p (fy pf) px q z zy high ⟨pz,dp⟩

theorem head_degree (t : Tournament T) (b : Bad k T X Y) (ns : S.Nodup)
    (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y) (y) (hy : y ∈ Y) :
    indeg T y = X.length + entries T Y y + entries T S y := by
  have nd : ((X ++ Y) ++ S).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,ns,?_⟩
    intro i hi j hj e
    subst j
    exact (List.mem_append.mp hi).elim ((ms i).mp hj).1 ((ms i).mp hj).2
  have sub : List.finRange n ⊆ (X ++ Y) ++ S := by
    intro i _
    apply List.mem_append.mpr
    exact or_iff_not_imp_left.mpr fun h => (ms i).mpr
      ⟨fun ix => h (List.mem_append.mpr (.inl ix)),fun iy => h (List.mem_append.mpr (.inr iy))⟩
  have same : indeg T y = entries T ((X ++ Y) ++ S) y := by
    rw [indeg_eq_filter]
    exact Nat.le_antisymm (entries_le T (List.nodup_finRange n) sub y)
      (entries_le T nd (fun i _ => List.mem_finRange i) y)
  rw [same]
  unfold entries
  rw [List.filter_append,List.filter_append,List.length_append,List.length_append]
  rw [List.filter_eq_self.mpr (fun i ix => decide_eq_true (b.cross i ix y hy))]

/-- Short heads save at least k−10 losses. Selected heads charge their
exact separator losses, of which there are at least two off G. -/
theorem heads_budget (hk : 15 ≤ k) (t : Tournament T) (b : Bad k T X Y)
    (eq : X.length = 7) (st : Stuck k T D X Y)
    (ns : S.Nodup) (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y)
    (nf : F.Nodup) (nz : Z.Nodup)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x)
    (mz : ∀ y, y ∈ Z ↔ y ∈ Y ∧ y ∉ F) :
    let p := fun y => decide (4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x)
    let q := fun y => decide (entries T Y y ≤ 3)
    let g := fun y => decide (k-8 ≤ entries T Y y)
    (F.map (entries T F)).sum + (F.map (entries T Z)).sum +
      ((F.filter p).map (entries T S)).sum + (k-10)*(F.filter q).length ≤ (k-7)*F.length ∧
    2*((F.filter p).length-((F.filter p).filter g).length) ≤
      ((F.filter p).map (entries T S)).sum := by
  intro p q g
  have nd : (F ++ Z).Nodup := List.nodup_append.mpr
    ⟨nf,nz,fun i fi j zj e => ((mz j).mp zj).2 (e ▸ fi)⟩
  have sub : F ++ Z ⊆ Y := fun i hi =>
    (List.mem_append.mp hi).elim (fun fi => ((mf i).mp fi).1) (fun zi => ((mz i).mp zi).1)
  have sum (L : List (Fin n)) (lf : L ⊆ F) :
      (L.map (entries T F)).sum + (L.map (entries T Z)).sum +
        ((L.filter p).map (entries T S)).sum + (k-10)*(L.filter q).length ≤ (k-7)*L.length ∧
      2*((L.filter p).length-((L.filter p).filter g).length) ≤
        ((L.filter p).map (entries T S)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨iy,x,hx,ix⟩ := (mf i).mp (lf (List.mem_cons_self ..))
      have cap := (st.cap x hx i iy ix).2
      have le : entries T F i + entries T Z i ≤ entries T Y i := by
        have := entries_le T nd sub i
        rwa [entries,List.filter_append,List.length_append] at this
      have recs := ih (fun _ e => lf (List.mem_cons_of_mem _ e))
      by_cases pi : p i = true
      · obtain ⟨many,j,jx,ok,ij⟩ : 4 ≤ entries T Y i ∧ ∃ j ∈ X, ¬ Excluded k T X Y j ∧ D i j :=
          of_decide_eq_true pi
        have deg := st.low j jx ok i iy ij many
        rw [head_degree t b ns ms i iy,eq] at deg
        have qi : q i = false := decide_eq_false (by omega : ¬ entries T Y i ≤ 3)
        by_cases gi : g i = true
        · simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
            pi,qi,gi,ite_true,Bool.false_eq_true,ite_false,Nat.mul_succ]
          omega
        have less : ¬ k-8 ≤ entries T Y i := fun ge => gi (decide_eq_true ge)
        simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
          pi,qi,gi,ite_true,Bool.false_eq_true,ite_false,Nat.mul_succ]
        omega
      by_cases qi : q i = true
      · have short : entries T Y i ≤ 3 := of_decide_eq_true qi
        simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
          pi,qi,ite_true,Bool.false_eq_true,ite_false,Nat.mul_succ]
        omega
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
        pi,qi,Bool.false_eq_true,ite_false,Nat.mul_succ]
      omega
  exact sum F (fun _ h => h)

end Spanning.SevenSide
