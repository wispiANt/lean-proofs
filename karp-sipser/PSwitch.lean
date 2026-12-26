module
public import PSwitchCount
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
open scoped Classical
theorem part_iff {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop} {i j : V} :
    j ∈ part E i ↔ j ∈ live (core E) ∧ ∀ S : Finset V, i ∈ S →
      (∀ u v, core E u v → u ∈ S → v ∈ S) → j ∈ S := by simp only [part,mem_filter]
variable {n : ℕ} {s : Board n} {i j x y z : Fin n}

private theorem add_core_old (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (a : i ≠ x) (b : j ≠ x) :
    core (U.net (add s x y z)) i j ↔ core (U.net s) i j := by
  rw [core_inside (U.sym _) (add_W h hy hz d),core_inside (U.sym s) (L:=W s) rfl]
  simp only [Inside,mem_insert,a,b,false_or,add_old a b]

private theorem add_core_sub (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (e : core (U.net s) i j) : core (U.net (add s x y z)) i j := by
  have old := terminal_sub (run _).1 _ _ e
  have ix : i ≠ x := by rintro rfl; exact iso_iff.mp h _ old
  have jx : j ≠ x := by rintro rfl; exact iso_iff.mp h _ (U.sym _ _ _ old)
  exact (add_core_old h hy hz d ix jx).mpr e

private theorem link (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z) :
    core (U.net (add s x y z)) y x := by
  rw [core_inside (U.sym _) (add_W h hy hz d)]
  exact ⟨U.sym _ _ _ ((add_row h hy hz y).mpr (.inl rfl)),mem_insert_of_mem hy,mem_insert_self _ _⟩

private theorem add_part_sub (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (ay : y ∈ part (U.net s) i) (az : z ∈ part (U.net s) i) (jx : j ≠ x) :
    part (U.net (add s x y z)) j ⊆ insert x (part (U.net s) j) := by
  intro k hk
  obtain ⟨mem,r⟩ := part_iff.mp hk
  apply mem_insert.mpr
  refine or_iff_not_imp_left.mpr fun kx => part_iff.mpr ⟨?_,?_⟩
  · change k ∈ W (add s x y z) at mem
    rw [add_W h hy hz d] at mem
    exact (mem_insert.mp mem).resolve_left kx
  intro S js cl
  have same (u : Fin n) (hu : u ∈ part (U.net s) i) : u ∈ S ↔ i ∈ S := by
    refine ⟨fun m => ?_,fun b => (part_iff.mp hu).2 S b cl⟩
    by_contra no
    have q := (part_iff.mp hu).2 Sᶜ (mem_compl.mpr no) (fun a b e ha =>
      mem_compl.mpr fun hb => mem_compl.mp ha (cl b a (core_sym (U.sym _) a b e) hb))
    exact mem_compl.mp q m
  by_cases hi : i ∈ S
  · have cls : ∀ u v, core (U.net (add s x y z)) u v → u ∈ insert x S → v ∈ insert x S := by
      intro u v e a
      by_cases vx : v = x
      · exact mem_insert.mpr (.inl vx)
      apply mem_insert_of_mem
      by_cases ux : u = x
      · subst u
        rcases (add_row h hy hz v).mp (terminal_sub (run _).1 _ _ e) with rfl | rfl
        · exact (same _ ay).mpr hi
        exact (same _ az).mpr hi
      exact cl u v ((add_core_old h hy hz d ux vx).mp e) ((mem_insert.mp a).resolve_left ux)
    exact (mem_insert.mp (r _ (mem_insert_of_mem js) cls)).resolve_left kx
  have cls : ∀ u v, core (U.net (add s x y z)) u v → u ∈ S.erase x → v ∈ S.erase x := by
    intro u v e a
    obtain ⟨ux,m⟩ := mem_erase.mp a
    have vx : v ≠ x := by
      rintro rfl
      rcases (add_row h hy hz u).mp (U.sym _ _ _ (terminal_sub (run _).1 _ _ e)) with rfl | rfl
      · exact hi ((same _ ay).mp m)
      exact hi ((same _ az).mp m)
    exact mem_erase.mpr ⟨vx,cl u v ((add_core_old h hy hz d ux vx).mp e) m⟩
  exact mem_of_mem_erase (r _ (mem_erase.mpr ⟨jx,js⟩) cls)

theorem add_big (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (ay : y ∈ part (U.net s) i) (az : z ∈ part (U.net s) i)
    (bi : (part (U.net s) i).card = big (U.net s)) :
    big (U.net (add s x y z)) = big (U.net s) + 1 := by
  have keep : insert x (part (U.net s) i) ⊆ part (U.net (add s x y z)) i := by
    intro k hk
    apply part_iff.mpr
    constructor
    · change k ∈ W (add s x y z)
      rw [add_W h hy hz d]
      exact mem_insert.mpr ((mem_insert.mp hk).imp_right fun a => (part_iff.mp a).1)
    intro S hi cl
    have cl' := fun a b e => cl a b (add_core_sub h hy hz d e)
    rcases mem_insert.mp hk with rfl | m
    · exact cl _ _ (link h hy hz d) ((part_iff.mp ay).2 S hi cl')
    exact (part_iff.mp m).2 S hi cl'
  have bound (j : Fin n) (jx : j ≠ x) :
      (part (U.net (add s x y z)) j).card ≤ big (U.net s) + 1 :=
    (card_le_card (add_part_sub h hy hz d ay az jx)).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (le_sup (f:=fun i => (part (U.net s) i).card) (mem_univ j)) 1))
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases jx : j = x
    · subst j
      have sub : part (U.net (add s x y z)) x ⊆ part (U.net (add s x y z)) y := by
        intro k hk
        obtain ⟨a,b⟩ := part_iff.mp hk
        exact part_iff.mpr ⟨a,fun S m cl => b S (cl _ _ (link h hy hz d) m) cl⟩
      exact (card_le_card sub).trans (bound y (fun e => iso_out h (e ▸ hy)))
    exact bound j jx
  have out : x ∉ part (U.net s) i := fun m => iso_out h (part_iff.mp m).1
  rw [← bi,← card_insert_of_notMem out]
  exact (card_le_card keep).trans (le_sup (f:=fun i => (part (U.net (add s x y z)) i).card) (mem_univ i))

end
end Par
