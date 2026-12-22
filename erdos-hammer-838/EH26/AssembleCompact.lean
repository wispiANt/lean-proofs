module

public import EH26.AssembleSparse

/-! The checker may work on the actual alphabet, using at most k
slots even when each of the k different codes has k slots available.
The decoder is still asked about the very same family. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Compress

theorem transfer_price {M L : Menu} {B D : Rat} (r : M.Regular B) (t : L.Regular D)
    {p : Point} (d : M.Domain p) (e : L.Domain p) {z s : Rat}
    (same : ∀ i, 0 < i → M.d.sample (atom i) p = L.d.sample (atom i) p)
    (l : (M.exactS p).Lower s) (h : (M.exactN p).Upper (z*s^2)) : Pays L z s := by
  obtain ⟨left,right⟩ := Menu.exact_match r d
  obtain ⟨a,b⟩ := Menu.exact_match t e
  obtain ⟨u,p1,n,lo⟩ := (left.lower_iff _).mp l
  obtain ⟨v,p2,m,hi⟩ := (right.upper_iff _).mp h
  refine ⟨p,e,(a.lower_iff _).mpr ⟨u,p1,n+1,?_⟩,(b.upper_iff _).mpr ⟨v,p2,m+1,?_⟩⟩
  · intro i k
    rw [← same i (by omega)]
    exact lo i (by omega)
  · intro i k
    rw [← same i (by omega)]
    exact hi i (by omega)

theorem restore {k : Nat} {b : Pack} (ok : b.Valid k)
    {s z : Rat} (pay : Pays (Speed.compact b) z s) : Price b.family z s := by
  obtain ⟨p,d,l,h⟩ := pay
  obtain ⟨e,q⟩ := expand ok ((Speed.domain ok p).mp d)
  exact transfer_price (Speed.reg ok) (b.family.regular ok.1) d e
    (fun i hi => (Speed.sample_eq ok p d i hi).trans (q _)) l h

theorem compact_price {k : Nat} (hk : 8 ≤ k) {a : Family}
    (m : a ∈ Family.all k) (count : a.types.length ≤ k)
    {z s : Rat} (w : Price a z s) :
    ∃ js ∈ short k (List.range a.slots.length), Pays (Speed.compact ⟨a,js⟩) z s := by
  let M := fun js => (Pack.mk a js).menu
  let P := fun js => (Pack.mk a js).Valid k
  suffices ∃ js, P js ∧ Pays (M js) z s by
    obtain ⟨js,ok,q,dom,l,h⟩ := this
    have small := (Speed.domain ok q).mpr dom
    exact ⟨js,short_iff.mpr ok.2.2,transfer_price (Pack.regular ok) (Speed.reg ok) dom small
      (fun i hi => (Speed.sample_eq ok q small i hi).symm) l h⟩
  apply w.replace m M P
  intro p d n pn _
  have hv := anchors n pn 0 0 (by simp)
  obtain ⟨js,sub,len,q,dom,_,_,eq,en⟩ := sparse_menu m (by omega) d hv.zero hv.one
  let b := Pack.mk a js
  have ok : b.Valid k := ⟨m,count,sub,len⟩
  exact ⟨js,ok,Pack.regular ok,q,dom,congrFun eq 0,en⟩

end EH26.Cofinal
