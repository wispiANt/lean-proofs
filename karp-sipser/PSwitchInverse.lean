module
public import PSwitchCore
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
open scoped Classical
variable {n : ℕ} {s t s' : Board n} {i j x y z y' z' : Fin n}

/-- Recover the smaller surviving set after removing a reverse mark.
The neighbours retain two distinct edges even without the centre. -/
theorem undo_W (h : x ∈ isoV (U.net s)) (r : Tag (add s x y z) x y z) :
    W s = (W (add s x y z)).erase x := by
  let t := add s x y z
  let L := W t
  obtain ⟨hx,hy,hz,_,row,ry,rz⟩ := r
  have min : MinTwo (U.net s) (L.erase x) := by
    intro i hi
    obtain ⟨ix,il⟩ := mem_erase.mp hi
    have tmp : Two (U.net t) (L.erase x) i := by
      by_cases a : i = y
      · exact a.symm ▸ ry
      by_cases b : i = z
      · exact b.symm ▸ rz
      have clear (j : Fin n) (e : U.net t i j) : j ≠ x := by
        rintro rfl
        exact ((row _).mp (U.sym _ _ _ e)).elim a b
      obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := core_min (U.sym t) rfl _ il
      exact ⟨u,mem_erase.mpr ⟨clear _ eu,hu⟩,v,mem_erase.mpr ⟨clear _ ev,hv⟩,ne,eu,ev⟩
    obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := tmp
    exact ⟨u,hu,v,hv,ne,(add_old ix (mem_erase.mp hu).1).mp eu,(add_old ix (mem_erase.mp hv).1).mp ev⟩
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
  have eq := replay_core (U.sym t) (L:=L) (by exact fun _ a => a)
    (fun _ a _ _ => a) (fun i j no => (add_away hx hy hz i j no).symm) term
  exact (congrArg live (eq.trans same)).trans (live_inside min)

theorem add_exists (h : x ∈ revV t) :
    ∃ s y z, x ∈ isoV (U.net s) ∧ y ∈ W s ∧ z ∈ W s ∧ y < z ∧ add s x y z = t := by
  obtain ⟨y,z,r⟩ := rev_iff.mp h
  have ⟨_,hy,hz,d,row,_,_⟩ := r
  have ey := (row y).mpr (.inl rfl)
  have ez := (row z).mpr (.inr rfl)
  let s := (t.erase (U.key x y)).erase (U.key x z)
  have free : x ∈ isoV (U.net s) := by
    apply iso_iff.mpr
    intro i e
    obtain ⟨b,m⟩ := mem_erase.mp e.2
    obtain ⟨a,m⟩ := mem_erase.mp m
    rcases (row i).mp ⟨e.1,m⟩ with rfl | rfl
    · exact a rfl
    exact b rfl
  have eq : add s x y z = t := by
    have m := mem_erase.mpr ⟨(add_diff (x:=x) d).symm,ez.2⟩
    dsimp only [s,add]
    rw [insert_erase m,insert_erase ey.2]
  have back := undo_W free (y:=y) (z:=z) (eq.symm ▸ r)
  rw [eq] at back
  exact ⟨s,y,z,free,back.symm ▸ mem_erase.mpr ⟨ey.1.symm,hy⟩,
    back.symm ▸ mem_erase.mpr ⟨ez.1.symm,hz⟩,d,eq⟩

theorem add_inj (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z)
    (h' : x ∈ isoV (U.net s')) (hy' : y' ∈ W s') (hz' : z' ∈ W s') (d' : y' < z')
    (eq : add s x y z = add s' x y' z') : s = s' ∧ y = y' ∧ z = z' := by
  have iff (i : Fin n) : (i = y ∨ i = z) ↔ (i = y' ∨ i = z') := by
    rw [← add_row h hy hz,← add_row h' hy' hz',eq]
  have a := (iff y).mp (.inl rfl)
  have b := (iff z).mp (.inr rfl)
  have ey : y = y' := by rcases a with a | a; exact a; rcases b with b | b <;> omega
  have ez : z = z' := by rcases b with b | b; omega; exact b
  subst y' z'
  have inv {S : Board n} (f : x ∈ isoV (U.net S)) (u : y ∈ W S) (v : z ∈ W S) :
      ((add S x y z).erase (U.key x y)).erase (U.key x z) = S := by
    have none : U.key x y ∉ insert (U.key x z) S :=
      fun e => (mem_insert.mp e).elim (add_diff d) (add_free f u)
    rw [add,erase_insert none,erase_insert (add_free f v)]
  refine ⟨?_,rfl,rfl⟩
  exact (inv h hy hz).symm.trans ((congrArg (fun B => (B.erase (U.key x y)).erase (U.key x z)) eq).trans
    (inv h' hy' hz'))

end
end Par
