module
public import JReverseLocal
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s t : Board n} {i j x y z w : Fin n}

theorem triple_R (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    (rev3 (triple s x y z w)).card ≤ (rev3 s).card + 10 := by
  let t := triple s x y z w
  have ext := triple_ext h a b c d e
  have new := original_ext h a b c d e
  have row := triple_row h a.1 b.1 d c.1
  have live := triple_W h a.1 b.1 d c.1
  have eq : links3 t x = {y,z,w} := by
    ext j
    simp [links3,t,row]
  obtain ⟨A,ay,ca⟩ := exists_subset_card_eq a.2
  obtain ⟨B,bz,cb⟩ := exists_subset_card_eq b.2
  obtain ⟨C,cw,cc⟩ := exists_subset_card_eq c.2
  suffices rev3 t ⊆ insert x (A ∪ B ∪ C ∪ rev3 s) by
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) C
    have h₃ := card_union_le (A ∪ B ∪ C) (rev3 s)
    apply (card_le_card this).trans
    apply (card_insert_le _ _).trans
    omega
  intro i hi
  by_cases ix : i = x
  · exact mem_insert.mpr (.inl ix)
  apply mem_insert_of_mem
  apply mem_union.mpr
  by_cases inside : i ∈ A ∪ B ∪ C
  · exact .inl inside
  obtain ⟨li,safe,u,v,r,du,dv,ru⟩ := local3_of_rev hi
  have no : ¬ U.net t i x := by
    intro ed
    have deg := (safe x ed).2
    have mem : i ∈ links3 t x := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold H
      rw [core_inside (U.sym t) (L:=W t) rfl]
      exact ⟨U.sym _ _ _ ed,by rw [show W t = _ from live]; simp,li⟩
    rw [card_erase_of_mem mem,eq] at deg
    simp [d.ne,e.ne,(d.trans e).ne] at deg
  have agree (j) : U.net s i j ↔ U.net t i j := by
    refine ⟨new.old i j, fun ed => ?_⟩
    exact (triple_old ix (show j ≠ x by rintro rfl; exact no ed)).mp ed
  have old (j : Fin n) (ne : j ≠ x) (m : j ∈ W t) : j ∈ W s := by
    rw [show W t = _ from live] at m
    exact (mem_insert.mp m).resolve_left ne
  refine .inr (rev_of_local3 ⟨old _ ix li,?_,u,v,r,du,dv,fun j => (agree j).trans (ru j)⟩)
  intro j ed
  have jx : j ≠ x := by rintro rfl; exact no ((agree _).mp ed)
  have hj := safe j ((agree j).mp ed)
  refine ⟨old _ jx hj.1,?_⟩
  have avoid {D : Finset (Fin n)} (ss : D ⊆ links3 s j) (size : D.card = 3)
      (sub : D ⊆ A ∪ B ∪ C) : 3 ≤ ((links3 s j).erase i).card := by
    apply size.ge.trans (card_le_card ?_)
    intro k m
    exact mem_erase.mpr ⟨fun q => inside (q ▸ sub m),ss m⟩
  by_cases k : H t x j
  · rcases (row j).mp k with rfl|rfl|rfl
    · exact avoid ay ca (fun _ m => mem_union_left _ (mem_union_left _ m))
    · exact avoid bz cb (fun _ m => mem_union_left _ (mem_union_right _ m))
    exact avoid cw cc (fun _ m => mem_union_right _ m)
  apply hj.2.trans (card_le_card ?_)
  intro l m
  obtain ⟨ne,mm⟩ := mem_erase.mp m
  refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  by_contra bad
  have ed' := (mem_filter.mp mm).2
  have lx := (ext.new j l ed' bad).resolve_left jx
  subst l
  exact k (core_sym (U.sym t) _ _ ed')
end
end Joint
