module
public import JReverse
@[expose] public section
namespace Joint
open KS KSRandom Finset KSDouble Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s t : Board n} {i j x y z w : Fin n}

def links3 (s : Board n) (i : Fin n) := univ.filter (H s i)

def Safe3 (t : Board n) (x : Fin n) :=
  ∀ i, U.net t x i → i ∈ W t ∧ 3 ≤ ((links3 t i).erase x).card

def Local3 (t : Board n) (x : Fin n) :=
  x ∈ W t ∧ Safe3 t x ∧ ∃ y z w, y < z ∧ z < w ∧
    ∀ i, U.net t x i ↔ i = y ∨ i = z ∨ i = w

theorem local3_of_rev (m : x ∈ rev3 t) : Local3 t x := by
  obtain ⟨s,y,z,w,h,a,b,c,d,e,rfl⟩ := triple_exists m
  have row := triple_net_row h a b c d e
  have live := triple_W h a.1 b.1 d c.1
  refine ⟨by rw [live]; simp,?_,y,z,w,d,e,row⟩
  intro i ed
  have hi : Hi s i := by
    rcases (row i).mp ed with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  refine ⟨by rw [live]; exact mem_insert_of_mem hi.1,hi.2.trans (card_le_card ?_)⟩
  intro j hj
  have old := (mem_filter.mp hj).2
  have ne : j ≠ x := by
    rintro rfl
    exact iso_out h (mem_live.mpr ⟨i,core_sym (U.sym _) _ _ old⟩)
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,(triple_ext h a b c d e).old i j old⟩⟩

theorem undo3 (h : x ∈ isoV (U.net s)) (eq : triple s x y z w = t)
    (hx : x ∈ W t) (hy : y ∈ W t) (hz : z ∈ W t) (hw : w ∈ W t)
    (safe : Safe3 t x) : W s = (W t).erase x := by
  let L := W t
  have old {i j : Fin n} (a : i ≠ x) (b : j ≠ x) : U.net t i j ↔ U.net s i j := by
    rw [← eq,triple_old a b]
  have min : MinTwo (U.net s) (L.erase x) := by
    intro i hi
    obtain ⟨ix,il⟩ := mem_erase.mp hi
    have tmp : Two (U.net t) (L.erase x) i := by
      by_cases a : U.net t x i
      · have big : 1 < ((links3 t i).erase x).card := lt_of_lt_of_le (by decide) (safe i a).2
        obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp big
        have rest (j) (m : j ∈ (links3 t i).erase x) : j ∈ L.erase x ∧ U.net t i j := by
          have ed := (mem_filter.mp (mem_erase.mp m).2).2
          change core (U.net t) i j at ed
          rw [core_inside (U.sym t) (L:=W t) rfl] at ed
          exact ⟨mem_erase.mpr ⟨(mem_erase.mp m).1,ed.2.2⟩,ed.1⟩
        exact ⟨u,(rest _ hu).1,v,(rest _ hv).1,ne,(rest _ hu).2,(rest _ hv).2⟩
      have clear (j : Fin n) (e : U.net t i j) : j ≠ x := by
        rintro rfl
        exact a (U.sym _ _ _ e)
      obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := core_min (U.sym t) rfl _ il
      exact ⟨u,mem_erase.mpr ⟨clear _ eu,hu⟩,v,mem_erase.mpr ⟨clear _ ev,hv⟩,ne,eu,ev⟩
    obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := tmp
    exact ⟨u,hu,v,hv,ne,(old ix (mem_erase.mp hu).1).mp eu,(old ix (mem_erase.mp hv).1).mp ev⟩
  have same : Inside (U.net s) L = Inside (U.net s) (L.erase x) := by
    funext i j
    apply propext
    constructor
    · rintro ⟨e,a,b⟩
      have ix : i ≠ x := by rintro rfl; exact iso_iff.mp h _ e
      have jx : j ≠ x := by rintro rfl; exact iso_iff.mp h _ (U.sym _ _ _ e)
      exact ⟨e,mem_erase.mpr ⟨ix,a⟩,mem_erase.mpr ⟨jx,b⟩⟩
    exact fun ⟨e,a,b⟩ => ⟨e,mem_of_mem_erase a,mem_of_mem_erase b⟩
  have term : KS.Terminal (Inside (U.net s) L) := same.symm ▸ inside_terminal (U.sym s) min
  have away := triple_away (s:=s) hx hy hz hw
  rw [eq] at away
  have same' := replay_core (U.sym t) (L:=L) (by exact fun _ a => a)
    (fun _ a _ _ => a) (fun i j no => (away i j no).symm) term
  exact (congrArg live (same'.trans same)).trans (live_inside min)

theorem rev_of_local3 (m : Local3 t x) : x ∈ rev3 t := by
  obtain ⟨hx,safe,y,z,w,d,e,row⟩ := m
  have ey := (row y).mpr (.inl rfl)
  have ez := (row z).mpr (.inr (.inl rfl))
  have ew := (row w).mpr (.inr (.inr rfl))
  let s := ((t.erase (U.key x w)).erase (U.key x y)).erase (U.key x z)
  have free : x ∈ isoV (U.net s) := by
    apply iso_iff.mpr
    intro i ed
    obtain ⟨b,m⟩ := mem_erase.mp ed.2
    obtain ⟨a,m⟩ := mem_erase.mp m
    obtain ⟨c,m⟩ := mem_erase.mp m
    rcases (row i).mp ⟨ed.1,m⟩ with rfl|rfl|rfl
    · exact a rfl
    · exact b rfl
    exact c rfl
  have eq : triple s x y z w = t := by
    have my := mem_erase.mpr ⟨add_diff (x:=x) (d.trans e),ey.2⟩
    have mz := mem_erase.mpr ⟨(add_diff (x:=x) d).symm,mem_erase.mpr ⟨add_diff (x:=x) e,ez.2⟩⟩
    dsimp only [s,triple,add]
    rw [insert_erase mz,insert_erase my,insert_erase ew.2]
  have back := undo3 free eq hx (safe _ ey).1 (safe _ ez).1 (safe _ ew).1 safe
  have hi (i : Fin n) (edge : U.net t x i) : Hi s i := by
    have li : i ∈ W s := back.symm ▸ mem_erase.mpr ⟨edge.1.symm,(safe i edge).1⟩
    refine ⟨li,(safe i edge).2.trans (card_le_card ?_)⟩
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have ed := (mem_filter.mp m).2
    change core (U.net t) i j at ed
    rw [core_inside (U.sym t) (L:=W t) rfl] at ed
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold H
    rw [core_inside (U.sym s) (L:=W s) rfl]
    refine ⟨?_,li,back.symm ▸ mem_erase.mpr ⟨ne,ed.2.2⟩⟩
    apply (triple_old (y:=y) (z:=z) (w:=w) edge.1.symm ne).mp
    rw [eq]
    exact ed.1
  rw [← eq]
  exact triple_rev free (hi _ ey) (hi _ ez) (hi _ ew) d e
end
end Joint
