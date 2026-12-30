module

public import Spanning.SevenSide
public import Spanning.UniformRows

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y S F Z B H : List (Fin n)}

private theorem add_entries (T : Digraph n) (A B : List (Fin n)) (z : Fin n) :
    entries T (A ++ B) z = entries T A z + entries T B z := by
  simp [entries,List.filter_append]

/-- Each loss to B or S forces a compensating win into F. -/
private theorem low_rows (t : Tournament T) (b : Bad k T X Y)
    (ns : S.Nodup) (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y)
    (nf : F.Nodup) (fy : F ⊆ Y) (nb : B.Nodup)
    (mb : ∀ z ∈ B, z ∈ Y ∧ z ∉ F ∧ indeg T z < k+X.length) (fk : k ≤ F.length) :
    B.length*(F.length-k+1) + B.length*(B.length-1)/2 + (B.map (entries T S)).sum ≤
      (F.map (entries T B)).sum := by
  have nd : (((X ++ F) ++ B) ++ S).Nodup := by
    have xf : (X ++ F).Nodup := List.nodup_append.mpr
      ⟨b.nx,nf,fun i hi j hj e => b.disjoint t i hi (e.symm ▸ fy hj)⟩
    have xfb : ((X ++ F) ++ B).Nodup := by
      refine List.nodup_append.mpr ⟨xf,nb,?_⟩
      intro i hi j hj e
      subst j
      exact (List.mem_append.mp hi).elim
        (fun ix => b.disjoint t i ix (mb i hj).1) (mb i hj).2.1
    refine List.nodup_append.mpr ⟨xfb,ns,?_⟩
    intro i hi j hj e
    subst j
    obtain ⟨ix,iy⟩ := (ms i).mp hj
    rcases List.mem_append.mp hi with x|e
    · exact (List.mem_append.mp x).elim ix (fun h => iy (fy h))
    exact iy (mb i e).1
  have row (z) (hz : z ∈ B) :
      F.length-k+1 + entries T B z + entries T S z ≤ entries (rev T) F z := by
    obtain ⟨zy,zf,low⟩ := mb z hz
    have cap : entries T (((X ++ F) ++ B) ++ S) z ≤ indeg T z := by
      rw [indeg_eq_filter]
      exact entries_le T nd (fun i _ => List.mem_finRange i) z
    have full : X.length ≤ entries T X z := by
      apply b.nx.length_le_of_subset
      exact fun i hi => List.mem_filter.mpr ⟨hi,decide_eq_true (b.cross i hi z zy)⟩
    have pair : F.length ≤ entries T F z + entries (rev T) F z := by
      unfold entries
      rw [← List.length_append]
      apply nf.length_le_of_subset
      intro i hi
      rcases t.1.2 i z (fun e => zf (e ▸ hi)) with arc|arc
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi,decide_eq_true arc⟩))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hi,decide_eq_true arc⟩))
    simp only [add_entries] at cap
    omega
  have sum (A : List (Fin n)) (sub : A ⊆ B) :
      A.length*(F.length-k+1) + (A.map (entries T B)).sum + (A.map (entries T S)).sum ≤
        (A.map (entries (rev T) F)).sum := by
    induction A with
    | nil => simp
    | cons z A ih =>
      have := row z (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  rw [entries_swap T F B]
  have := sum B (fun _ h => h)
  have := internal_count t nb
  rw [Nat.mul_sub,Nat.mul_one]
  omega

/-- Count recipients instead of senders. Removing from P all vertices
hit by H leaves a set that, together with X, has no entry from H. -/
private theorem high_rows {P : List (Fin n)} (t : Tournament T) (h : Strong D (2*k-1))
    (b : Bad k T X Y) (ok : Fin n → Prop)
    (retain : ∀ i ∈ F, ok i → ∀ z ∈ Y, k+X.length ≤ indeg T z → ¬ Flex T D i z)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x)
    (nh : H.Nodup) (mh : ∀ z ∈ H, z ∈ Y ∧ z ∉ F ∧ k+X.length ≤ indeg T z)
    (np : P.Nodup)
    (mp : ∀ y ∈ P, y ∈ F ∧ ok y)
    (pos : 0 < H.length) :
    k + P.length + H.length ≤ Y.length + (P.map (entries T H)).sum := by
  let p (i) := decide (entries T H i = 0)
  let A := P.filter p
  have ma (i) : i ∈ A ↔ i ∈ P ∧ entries T H i = 0 := by simp [A,p]
  have af (i) (ia : i ∈ A) : i ∈ F := (mp i ((ma i).mp ia).1).1
  have na : (X ++ A).Nodup := List.nodup_append.mpr
    ⟨b.nx,np.filter _,fun i hi j hj e => b.disjoint t i hi (e.symm ▸ ((mf j).mp (af j hj)).1)⟩
  have dis (i) (hi : i ∈ X ++ A) (ih : i ∈ H) : False := by
    obtain ⟨iy,if',_⟩ := mh i ih
    exact (List.mem_append.mp hi).elim (fun ix => b.disjoint t i ix iy) (fun ia => if' (af i ia))
  have nd : ((X ++ A) ++ H).Nodup := List.nodup_append.mpr
    ⟨na,nh,fun i hi j hj e => dis i hi (e.symm ▸ hj)⟩
  have none (z) (zh : z ∈ H) (i) (hi : i ∈ X ++ A) (e : D z i) : False := by
    obtain ⟨zy,zf,high⟩ := mh z zh
    rcases List.mem_append.mp hi with ix|ia
    · exact zf ((mf z).mpr ⟨zy,i,ix,e⟩)
    obtain ⟨ip,zero⟩ := (ma i).mp ia
    obtain ⟨if',q⟩ := mp i ip
    have zi := (t.1.2 z i (fun r => zf (r.symm ▸ if'))).resolve_right
      (fun iz => retain i if' q z zy high ⟨iz,e⟩)
    have some : 0 < entries T H i :=
      List.length_pos_of_mem (a := z) (List.mem_filter.mpr ⟨zh,decide_eq_true zi⟩)
    omega
  have bound := separated h nd (by rw [List.length_append]; have := b.lx; omega) pos dis none
  rw [List.length_append] at bound
  have cost (L : List (Fin n)) : L.length ≤ (L.filter p).length + (L.map (entries T H)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.length_cons,List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rw [List.length_cons]; omega
      rename_i fail
      simp [p] at fail
      omega
  have le : P.length ≤ A.length + (P.map (entries T H)).sum := cost P
  have := b.size
  omega

theorem z_counts_at (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (ok : Fin n → Prop)
    (retain : ∀ i ∈ F, ok i → ∀ z ∈ Y, k+X.length ≤ indeg T z → ¬ Flex T D i z)
    (ns : S.Nodup) (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y)
    (nf : F.Nodup) (nz : Z.Nodup)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x)
    (mz : ∀ y, y ∈ Z ↔ y ∈ Y ∧ y ∉ F) (fk : k ≤ F.length) :
    ∃ B H : List (Fin n), B.Nodup ∧ H.Nodup ∧ B.length + H.length = Z.length ∧
      (∀ z, z ∈ B ↔ z ∈ Z ∧ indeg T z < k+X.length) ∧
      (∀ z, z ∈ H ↔ z ∈ Z ∧ k+X.length ≤ indeg T z) ∧
      B.length*(F.length-k+1) + B.length*(B.length-1)/2 + (B.map (entries T S)).sum +
        (F.map (entries T H)).sum ≤ (F.map (entries T Z)).sum ∧
      (∀ P : List (Fin n), P.Nodup →
        (∀ y ∈ P, y ∈ F ∧ ok y) →
        B.length < Z.length → P.length ≤ (F.length-k) + B.length + (P.map (entries T H)).sum) := by
  obtain ⟨B,H,nb,nh,len,mb,mh'⟩ := split_vertices Z (fun z => indeg T z < k+X.length) nz
  have mh (z) : z ∈ H ↔ z ∈ Z ∧ k+X.length ≤ indeg T z := by rw [mh',Nat.not_lt]
  refine ⟨B,H,nb,nh,len,mb,mh,?_,?_⟩
  · have nd : (B ++ H).Nodup := by
      refine List.nodup_append.mpr ⟨nb,nh,?_⟩
      intro i hi j hj e
      exact ((mh' i).mp (e.symm ▸ hj)).2 ((mb i).mp hi).2
    have sub : B ++ H ⊆ Z := fun i hi => (List.mem_append.mp hi).elim
      (fun ib => ((mb i).mp ib).1) (fun ih => ((mh i).mp ih).1)
    have budget (A : List (Fin n)) :
        (A.map (entries T B)).sum + (A.map (entries T H)).sum ≤ (A.map (entries T Z)).sum := by
      induction A with
      | nil => simp
      | cons i A ih =>
        have row := entries_le T nd sub i
        rw [add_entries] at row
        simp only [List.map_cons,List.sum_cons]
        omega
    have l := low_rows t b ns ms nf (fun i hi => ((mf i).mp hi).1) nb (by
      intro i hi
      rwa [← and_assoc,← mz,← mb]) fk
    have := budget F
    omega
  intro P np mp lt
  have cover : Y ⊆ F ++ Z := by
    intro i hi
    by_cases e : i ∈ F
    · exact List.mem_append.mpr (.inl e)
    exact List.mem_append.mpr (.inr ((mz i).mpr ⟨hi,e⟩))
  have ly := b.ny.length_le_of_subset cover
  rw [List.length_append] at ly
  have ge := high_rows t h b ok retain mf nh (by
    intro i hi
    rwa [← and_assoc,← mz,← mh]) np mp (by omega)
  omega

theorem z_counts (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (eq : X.length = 7) (st : Stuck k T D X Y)
    (ns : S.Nodup) (ms : ∀ z, z ∈ S ↔ z ∉ X ∧ z ∉ Y)
    (nf : F.Nodup) (nz : Z.Nodup)
    (mf : ∀ y, y ∈ F ↔ y ∈ Y ∧ ∃ x ∈ X, D y x)
    (mz : ∀ y, y ∈ Z ↔ y ∈ Y ∧ y ∉ F) (fk : k ≤ F.length) :
    ∃ B H : List (Fin n), B.Nodup ∧ H.Nodup ∧ B.length + H.length = Z.length ∧
      (∀ z, z ∈ B ↔ z ∈ Z ∧ indeg T z < k+7) ∧
      (∀ z, z ∈ H ↔ z ∈ Z ∧ k+7 ≤ indeg T z) ∧
      B.length*(F.length-k+1) + B.length*(B.length-1)/2 + (B.map (entries T S)).sum +
        (F.map (entries T H)).sum ≤ (F.map (entries T Z)).sum ∧
      (∀ P : List (Fin n), P.Nodup →
        (∀ y ∈ P, y ∈ F ∧ 4 ≤ entries T Y y ∧ ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x) →
        B.length < Z.length → P.length ≤ (F.length-k) + B.length + (P.map (entries T H)).sum) := by
  have counts := z_counts_at t h b (fun y => 4 ≤ entries T Y y ∧
    ∃ x ∈ X, ¬ Excluded k T X Y x ∧ D y x) (by
      rintro i fi ⟨q,x,hx,good,edge⟩ z zy high
      rw [eq] at high
      exact st.high x hx good i ((mf i).mp fi).1 edge q z zy high)
    ns ms nf nz mf mz fk
  rw [eq] at counts
  exact counts

end Spanning.SevenSide
