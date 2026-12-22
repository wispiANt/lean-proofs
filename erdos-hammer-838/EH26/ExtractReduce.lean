module

public import EH26.ExtractLoss
public import EH26.ExtractPack

/-! Instead of Carathéodory on unknown real laws, reduce one sufficiently
fine rational evaluation. The tariff T is fixed before this reduction. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def bill (u : Family) (p : Point) :=
  weighted u.menu.d.entries p.w (fun i => (u.entry i).chains.cost (price u.k))

theorem compress {k m : Nat} {u : Family} (hu : u ∈ Family.all k) (hk : 8 ≤ k)
    (hm : 0 < m) (xs : List Row) (valid : ∀ r ∈ xs, r.Valid k)
    (inside : ∀ r ∈ xs, r.code ∈ u.types) (w : Rat) (pw : 0 ≤ w)
    (small : (xs.length:Rat)*w ≤ 1) :
    ∃ p, u.menu.Domain p ∧
      (∀ j < k, u.menu.d.charge (atom m) p j = w * total xs (stat k m j)) ∧
      bill u p ≤ w * total xs (tariff k) := by
  obtain ⟨rfl,_,_⟩ := (Family.all_iff _ _).mp hu
  let is := List.range xs.length
  let R := fun i => xs.getD i (Row.mk ⟨0,fun _ => 0,fun _ _ _ => false⟩ (fun _ => 0))
  have eq : is.map R = xs := by
    apply List.ext_getElem (by simp [is])
    intro i h h'
    rw [List.getElem_map,List.getElem_range]
    simp [R,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h']
  have rmem (i) (hi : i ∈ is) : R i ∈ xs :=
    eq ▸ (List.mem_map_of_mem (f := R) hi)
  have rows (f : Row → Rat) :
      weighted is (fun _ => w) (f ∘ R) = w * total xs f := by
    unfold weighted
    rw [total_mul,← total_map,← List.map_map,eq,total_map]
  let A : Nat → Nat → Rat := fun j =>
    if j = 0 then fun _ => 1 else stat u.k m j ∘ R
  obtain ⟨js,s,len,v,hv,preserve,cost⟩ := Compress.reduce (is:=is) u.k A
    (tariff u.k ∘ R) (fun _ => w) (by omega) (by simp [A]) List.nodup_range (fun _ _ => pw)
  have mass := preserve 0 (by omega)
  simp only [A,if_pos rfl,Compress.constant_row,total_const,is,List.length_range] at mass
  obtain ⟨p,hp,t⟩ := pack hu R v js len (fun j hj => valid _ (rmem _ (s.subset hj)))
    (fun j hj => inside _ (rmem _ (s.subset hj))) hv (by rw [mass]; exact small)
  rw [rows] at cost
  refine ⟨p,hp,?_,?_⟩
  · intro j hj
    let l := if j = 0 then u.k-1 else j
    have hl : 0 < l ∧ l < u.k := by unfold l; split <;> omega
    have e := preserve l hl.2
    rw [show A l = stat u.k m l ∘ R from if_neg (by omega), rows] at e
    have f (i) (hi : i ∈ is) : stat u.k m l (R i) = stat u.k m j (R i) := by
      unfold l; split
      · subst j; exact top (valid _ (rmem i hi)) hm
      · rfl
    change weighted u.menu.d.entries p.w (stat u.k m j ∘ readRow u.entry p) = _
    rw [t,← rows]
    rw [← rows] at e
    exact (Compress.total_eq (fun i hi => congrArg (v i * ·) (f i (s.subset hi)).symm)).trans
      (e.trans (Compress.total_eq (fun i hi => congrArg (w * ·) (f i hi))))
  · change weighted u.menu.d.entries p.w (tariff u.k ∘ readRow u.entry p) ≤ _
    rw [t]
    exact cost

end EH26.Extract
