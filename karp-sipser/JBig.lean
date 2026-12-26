module
public import JDefs
@[expose] public section
namespace Joint
open Finset KS KSRandom KSDouble Pin Par
noncomputable section
variable {n : ℕ} {s : Board n} {i x y z w : Fin n}

/-- A star whose leaves are in one largest component adds exactly one
vertex to its order, even if there was a tie. -/
theorem triple_big (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z) (c : Hi s w)
    (d : y < z) (e : z < w) (ay : y ∈ part (U.net s) i) (az : z ∈ part (U.net s) i)
    (aw : w ∈ part (U.net s) i) (bi : (part (U.net s) i).card = big (U.net s)) :
    big (U.net (triple s x y z w)) = big (U.net s) + 1 := by
  let t := triple s x y z w
  let S := part (U.net s) i
  have extn := triple_ext h a b c d e
  have ww : W t = insert x (W s) := triple_W h a.1 b.1 d c.1
  have out : x ∉ S := fun m => iso_out h (part_iff.mp m).1
  have sz : (insert x S).card = big (U.net s) + 1 := by rw [card_insert_of_notMem out,← bi]
  have row (v) (r : H t x v) : v ∈ S := by
    rcases (triple_row h a.1 b.1 d c.1 v).mp r with rfl|rfl|rfl
    · exact ay
    · exact az
    · exact aw
  have closed (u v) (ed : H t u v) (m : u ∈ insert x S) : v ∈ insert x S := by
    by_cases old : H s u v
    · have uS := (mem_insert.mp m).resolve_left (show u ≠ x by
        rintro rfl; exact extn.iso _ old)
      exact mem_insert_of_mem (part_reach.mpr ⟨mem_live.mpr ⟨u,core_sym (U.sym s) _ _ old⟩,
        (part_reach.mp uS).2.tail old⟩)
    rcases extn.new u v ed old with rfl|rfl
    · exact mem_insert_of_mem (row v ed)
    · exact mem_insert_self _ _
  have keep : insert x S ⊆ part (U.net t) i := by
    intro k hk
    refine part_iff.mpr ⟨?_,?_⟩
    · change k ∈ W t
      rw [ww]
      exact mem_insert.mpr ((mem_insert.mp hk).imp_right (fun l => (part_iff.mp l).1))
    intro T m cl
    have cl' := fun u v r => cl u v (extn.old u v r)
    rcases mem_insert.mp hk with rfl|l
    · have link := (triple_row h a.1 b.1 d c.1 y).mpr (.inl rfl)
      exact cl y _ (core_sym (U.sym t) _ _ link) ((part_iff.mp ay).2 T m cl')
    exact (part_iff.mp l).2 T m cl'
  rw [← sz]
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases m : j ∈ insert x S
    · exact card_le_card (fun k l => (part_iff.mp l).2 _ m closed)
    have sub : part (U.net t) j ⊆ part (U.net s) j := by
      intro k l
      have km : k ∉ insert x S := mem_compl.mp ((part_iff.mp l).2 _ (mem_compl.mpr m)
        (fun u v r g => mem_compl.mpr fun f => mem_compl.mp g
          (closed v u (core_sym (U.sym t) _ _ r) f)))
      have livek : k ∈ W t := (part_iff.mp l).1
      rw [ww] at livek
      refine part_iff.mpr ⟨(mem_insert.mp livek).resolve_left (fun h => km (mem_insert.mpr (.inl h))),?_⟩
      intro T jt cl
      have kT := (part_iff.mp l).2 (T \ insert x S) (mem_sdiff.mpr ⟨jt,m⟩) (by
        intro u v r g
        obtain ⟨uT,un⟩ := mem_sdiff.mp g
        have vn := fun f => un (closed v u (core_sym (U.sym t) _ _ r) f)
        have old : H s u v := by
          by_contra no
          rcases extn.new _ _ r no with rfl|rfl
          · exact un (mem_insert_self _ _)
          · exact vn (mem_insert_self _ _)
        exact mem_sdiff.mpr ⟨cl u v old uT,vn⟩)
      exact (mem_sdiff.mp kT).1
    rw [sz]
    exact (card_le_card sub).trans ((part_le_big _ _).trans (Nat.le_succ _))
  exact (card_le_card keep).trans (part_le_big _ _)
