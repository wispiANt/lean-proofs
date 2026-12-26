module
public import PSwitchInverse
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
open scoped Classical
variable {n : ℕ} {s t : Board n} {i j k x y z : Fin n}

theorem new_row (ne : i ≠ x) (ny : i ≠ y) (nz : i ≠ z) (j : Fin n) :
    U.net (add s x y z) i j ↔ U.net s i j := by
  refine ⟨fun e => ?_,add_sub⟩
  rcases add_cases e with a | a | a
  · exact a
  · exact (ne a.1).elim
  exact (a.2.elim ny nz).elim

/-- Only the two endpoints can lose their status as reverse marks. -/
theorem old_mark (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (ny : i ≠ y) (nz : i ≠ z) (m : i ∈ revV s) : i ∈ revV (add s x y z) := by
  obtain ⟨u,v,a,b,c,lt,row,ru,rv⟩ := rev_iff.mp m
  have ne : i ≠ x := fun e => iso_out h (e ▸ a)
  have keep (j : Fin n) (p : Two (U.net s) ((W s).erase i) j) :
      Two (U.net (add s x y z)) ((insert x (W s)).erase i) j := by
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := p
    have sub := erase_subset_erase i (subset_insert x (W s))
    exact ⟨a,sub ha,b,sub hb,ne,add_sub ea,add_sub eb⟩
  apply rev_iff.mpr
  refine ⟨u,v,?_⟩
  unfold Tag
  rw [add_W h hy hz d]
  exact ⟨mem_insert_of_mem a,mem_insert_of_mem b,mem_insert_of_mem c,lt,
    fun j => (new_row ne ny nz j).trans (row j),keep _ ru,keep _ rv⟩

/-- The endpoints cannot become reverse marks because the new centre is
left with one neighbour if either endpoint is erased. -/
theorem endpoint_not_mark (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s)
    (m : i ∈ revV (add s x y z)) : i ≠ y ∧ i ≠ z := by
  obtain ⟨u,v,_,_,_,_,row,ru,rv⟩ := rev_iff.mp m
  have no : ¬ U.net (add s x y z) x i := by
    intro e
    have p : Two (U.net (add s x y z)) ((W (add s x y z)).erase i) x := by
      rcases (row x).mp (U.sym _ _ _ e) with a|a
      · exact a.symm ▸ ru
      exact a.symm ▸ rv
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := p
    have ai := (mem_erase.mp ha).1
    have bi := (mem_erase.mp hb).1
    have d := (add_row h hy hz i).mp e
    have a' := (add_row h hy hz a).mp ea
    have b' := (add_row h hy hz b).mp eb
    grind
  exact not_or.mp (mt (add_row h hy hz i).mpr no)

/-- Fix two old neighbours for each endpoint. Every new reverse mark
other than the centre must be one of these four chosen vertices. -/
private theorem lost_two (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (a b u v : Fin n) (ha : a ∈ W s) (hb : b ∈ W s) (ab : a ≠ b)
    (ea : U.net s y a) (eb : U.net s y b) (hu : u ∈ W s) (hv : v ∈ W s) (uv : u ≠ v)
    (eu : U.net s z u) (ev : U.net s z v)
    (ia : i ≠ a) (ib : i ≠ b) (iu : i ≠ u) (iv : i ≠ v)
    (jx : j ≠ x) (p : Two (U.net (add s x y z)) ((W (add s x y z)).erase i) j) :
    Two (U.net s) ((W s).erase i) j := by
  by_cases jy : j = y
  · subst j
    exact ⟨a,mem_erase.mpr ⟨ia.symm,ha⟩,b,mem_erase.mpr ⟨ib.symm,hb⟩,ab,ea,eb⟩
  by_cases jz : j = z
  · subst j
    exact ⟨u,mem_erase.mpr ⟨iu.symm,hu⟩,v,mem_erase.mpr ⟨iv.symm,hv⟩,uv,eu,ev⟩
  rw [add_W h hy hz d] at p
  have keep (k : Fin n) (hk : k ∈ (insert x (W s)).erase i) (e : U.net (add s x y z) j k) :
      k ∈ (W s).erase i ∧ U.net s j k := by
    have kx : k ≠ x := by
      rintro rfl
      exact ((add_row h hy hz j).mp (U.sym _ _ _ e)).elim jy jz
    obtain ⟨ki,hk⟩ := mem_erase.mp hk
    refine ⟨mem_erase.mpr ⟨ki,(mem_insert.mp hk).resolve_left kx⟩,?_⟩
    rcases add_cases e with a|a|a
    · exact a
    · exact (jx a.1).elim
    exact (kx a.1).elim
  obtain ⟨r,hr,t,ht,ne,er,et⟩ := p
  exact ⟨r,(keep _ hr er).1,t,(keep _ ht et).1,ne,(keep _ hr er).2,(keep _ ht et).2⟩

theorem add_R (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z) :
    (revV s).card ≤ (revV (add s x y z)).card + 2 ∧
    (revV (add s x y z)).card ≤ (revV s).card + 5 := by
  constructor
  · have sub : revV s ⊆ insert y (insert z (revV (add s x y z))) := by
      intro i hi
      simp only [mem_insert]
      exact or_iff_not_imp_left.mpr fun ny => or_iff_not_imp_left.mpr fun nz => old_mark h hy hz d ny nz hi
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) 1))
  obtain ⟨a,ha,b,hb,ab,ea,eb⟩ := core_min (U.sym s) rfl _ hy
  obtain ⟨u,hu,v,hv,uv,eu,ev⟩ := core_min (U.sym s) rfl _ hz
  have sub : revV (add s x y z) ⊆ insert x (insert a (insert b (insert u (insert v (revV s))))) := by
    intro i hi
    simp only [mem_insert]
    refine or_iff_not_imp_left.mpr fun ix => or_iff_not_imp_left.mpr fun ia =>
      or_iff_not_imp_left.mpr fun ib => or_iff_not_imp_left.mpr fun iu =>
      or_iff_not_imp_left.mpr fun iv => ?_
    obtain ⟨ny,nz⟩ := endpoint_not_mark h hy hz hi
    obtain ⟨j,k,hi,hj,hk,lt,row,rj,rk⟩ := rev_iff.mp hi
    have old (l : Fin n) : U.net s i l ↔ l = j ∨ l = k :=
      (new_row ix ny nz l).symm.trans (row l)
    have jx : j ≠ x := by rintro rfl; exact iso_iff.mp h _ (U.sym _ _ _ ((old _).mpr (.inl rfl)))
    have kx : k ≠ x := by rintro rfl; exact iso_iff.mp h _ (U.sym _ _ _ ((old _).mpr (.inr rfl)))
    rw [add_W h hy hz d] at hi hj hk
    apply rev_iff.mpr
    exact ⟨j,k,(mem_insert.mp hi).resolve_left ix,(mem_insert.mp hj).resolve_left jx,
      (mem_insert.mp hk).resolve_left kx,lt,old,
      lost_two h hy hz d a b u v ha hb ab ea eb hu hv uv eu ev ia ib iu iv jx rj,
      lost_two h hy hz d a b u v ha hb ab ea eb hu hv uv eu ev ia ib iu iv kx rk⟩
  apply (card_le_card sub).trans
  iterate 4
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact card_insert_le _ _
end
end Par
