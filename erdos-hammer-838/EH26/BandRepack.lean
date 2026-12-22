module

public import EH26.BandTransport

/-! Transport within a fixed (track, displacement exponent) class.
Repeated labels remain repeated. Keep multiplicity bounds in both
projections as sublist witnesses up to permutation. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core

def Fits {α : Type} (xs ys : List α) := ∃ zs : List α, xs.Sublist zs ∧ zs.Perm ys

variable {α β : Type} {a b c d' : List α}

theorem Fits.append (h : Fits a b) (g : Fits c d') : Fits (a++c) (b++d') := by
  obtain ⟨r,l,p⟩ := h
  obtain ⟨s,m,q⟩ := g
  exact ⟨r++s,l.append m,p.append q⟩

theorem Fits.perm (h : Fits a b) (g : b.Perm c) : Fits a c := by
  obtain ⟨r,l,p⟩ := h
  exact ⟨r,l,p.trans g⟩

theorem Fits.map (h : Fits a b) (f : α → β) : Fits (a.map f) (b.map f) := by
  obtain ⟨r,l,p⟩ := h
  exact ⟨_,l.map f,p.map f⟩

theorem Fits.total_le (h : Fits a b) (f : α → Rat) (p : ∀ x ∈ b, 0 ≤ f x) :
    total a f ≤ total b f := by
  obtain ⟨r,l,e⟩ := h
  rw [← Compress.total_perm f e]
  exact sub_total l (fun _ m => p _ (e.subset m))

abbrev Entry := Point × Nat
abbrev Transfer := Entry × Point

namespace Posterior
variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {ys : List Point} {i t T R j U : Nat} {es : List Entry}

theorem sorted (ys : List Point) (i : Nat) : ∃ zs, List.Perm zs ys ∧ P.Sorted zs i := by
  let le := fun x y => decide (P.rank i x ≤ P.rank i y)
  have tr : ∀ x y z, le x y → le y z → le x z := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Rat.le_trans
  have tot : ∀ x y, le x y || le y x := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Rat.le_total
  exact ⟨_,List.mergeSort_perm ys le,(List.pairwise_mergeSort tr tot ys).imp
    (fun h => of_decide_eq_true h)⟩

noncomputable def tag (i : Nat) (x : Entry) := (P.track i x.1,x.2)

def Accepted (t T i R : Nat) (z : Transfer) :=
  ∀ r ∈ [i,i+1], P.Moved t T r R z.1.2 z.1.1 z.2

theorem repack (sub : es.map Prod.fst ⊆ P.xs)
    (dom : P.Dominated (es.map Prod.fst) (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1) (pu : 0 < U)
    (pt : 0 < t) (pr : 0 < R) (room : R*(R^j)*t ≤ T)
    {b : Nat} (fixed : ∀ z ∈ es, P.tag i z = (b,j)) :
    ∃ zs : List Transfer, Fits (zs.map Prod.fst) es ∧ Fits (zs.map Prod.snd) (es.map Prod.fst) ∧
      (∀ z ∈ zs, P.Accepted t T i R z) ∧
      (R:Rat)*((es.length:Rat) - zs.length) ≤ 11*((T*U:Nat):Rat) := by
  obtain ⟨vs,v,o⟩ := P.sorted (es.map Prod.fst) i
  have s : vs ⊆ P.xs := fun _ h => sub (v.subset h)
  have d' : P.Dominated vs (T*U) := by
    intro f p
    rw [Compress.total_perm f v]
    exact dom f p
  have a (x) (hx : x ∈ vs) : P.track i x = b := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (v.subset hx)
    exact (Prod.mk.inj (fixed z hz)).1
  obtain ⟨ps,l,r,m,loss⟩ := P.transport s o
    (fun x hx y hy => (a _ hx).trans (a _ hy).symm) d' light pu pt pr room
  let re := fun x : Point => (x,j)
  let put := fun z : Point × Point => (re z.1,z.2)
  have restore : (es.map Prod.fst).map re = es := by
    rw [List.map_map]
    exact List.map_congr_left (fun z hz => by
      change (z.1,j) = id z
      rw [← (Prod.mk.inj (fixed z hz)).2]
      rfl) |>.trans (List.map_id _)
  refine ⟨ps.map put,?_,?_,?_,?_⟩
  · have fit : Fits (ps.map Prod.fst) (es.map Prod.fst) := ⟨vs,l,v⟩
    have u := fit.map re
    rw [restore,List.map_map] at u
    rw [List.map_map]
    exact u
  · rw [List.map_map]
    exact ⟨vs,r,v⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact m p hp
  · rw [List.length_map]
    rwa [v.length_eq,List.length_map] at loss

end Posterior
end EH26.Band
