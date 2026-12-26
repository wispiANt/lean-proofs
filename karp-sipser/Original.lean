module
public import Triple
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {i j x y z w : Fin n}

theorem original_ext (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    Extension (U.net s) (U.net (triple s x y z w)) x := by
  have star := triple_ext h a b c d e
  have sub (t : Board n) (i : Fin n) : (univ.filter (H t i)).card ≤
      (univ.filter (U.net t i)).card := by
    apply card_le_card
    exact fun _ r => mem_filter.mpr ⟨mem_univ _,terminal_sub (run _).1 _ _ (mem_filter.mp r).2⟩
  constructor
  · intro i j ed
    have u := add_sub (x:=x) (y:=y) (z:=z) ed
    exact ⟨u.1,mem_insert_of_mem u.2⟩
  · rintro i j ⟨ne,mm⟩ no
    rcases mem_insert.mp mm with a'|a'
    · rcases (URect.key_eq _ _ _ _).mp a' with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp
    exact or_iff_not_imp_left.mpr fun f => by_contra fun g =>
      no ((add_old f g).mp ⟨ne,a'⟩)
  · exact iso_iff.mp h
  · exact star.high.trans (sub _ _)
  · intro i u
    apply le_trans _ (sub s i)
    apply star.ends
    rw [triple_row h a.1 b.1 d c.1]
    rcases mem_insert.mp u.2 with k|k
    · rcases (URect.key_eq _ _ _ _).mp k with ⟨_,rfl⟩|⟨_,k⟩
      · simp
      exact (u.1 k.symm).elim
    rcases (add_row h a.1 b.1 i).mp ⟨u.1,k⟩ with rfl|rfl <;> simp
theorem original_preserves (h : x ∈ isoV (U.net s)) (a : Hi s y) (b : Hi s z)
    (c : Hi s w) (d : y < z) (e : z < w) :
    records (U.net (triple s x y z w)) = records (U.net s) :=
  records_eq (original_ext h a b c d e) (U.sym _)
#print axioms original_preserves
end
end Joint
