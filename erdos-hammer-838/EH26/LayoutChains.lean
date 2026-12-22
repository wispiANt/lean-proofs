module

public import EH26.LayoutOptimum

/-! Enumerate all chains in either label order. Includes the empty chain, which tightness will force to have zero mass. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {xs ys : List Point} {r : Point → Point → Prop}

structure ChainOrder (xs : List Point) (r : Point → Point → Prop) : Prop where
  order : Geo.Ordered xs
  left : ∀ x ∈ xs, ∀ y ∈ xs, r x y → x.x < y.x
  trans : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, r x y → r y z → r x z

namespace ChainOrder
variable (o : ChainOrder xs r)

include o in
theorem sublist (s : ys ⊆ xs) (h : ys.Pairwise r) : ys.Sublist xs :=
  Geo.ordered_sublist o.order
    (h.imp_of_mem fun {_ _} a b e => o.left _ (s a) _ (s b) e) s

def all (xs : List Point) (r : Point → Point → Prop) :=
  (Geo.subsets xs).filter fun zs => decide (zs.Pairwise r)

theorem listed : ys ∈ all xs r ↔ ys.Sublist xs ∧ ys.Pairwise r := by
  simp only [all,List.mem_filter,Geo.mem_subsets,decide_eq_true_eq]

def nth (xs : List Point) (r : Point → Point → Prop) (j : Nat) :=
  if h : j < (all xs r).length then (all xs r)[j] else []

theorem lookup {j} (h : j ∈ List.range (all xs r).length) :
    nth xs r j ∈ all xs r := by
  rw [nth,dif_pos (List.mem_range.mp h)]
  exact List.getElem_mem _

theorem index (h : ys ∈ all xs r) :
    ∃ j ∈ List.range (all xs r).length, nth xs r j = ys := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨j,List.mem_range.mpr hj,by rw [nth,dif_pos hj,e]⟩

def cover (o : ChainOrder xs r) : Cover xs where
  ids := List.range (all xs r).length
  nd := List.nodup_range
  ne := by
    obtain ⟨_,m,_⟩ := index (xs:=xs) (r:=r) (ys:=[])
      (listed.mpr ⟨List.nil_sublist _,by simp⟩)
    exact List.ne_nil_of_mem m
  path := nth xs r
  contains := by
    intro x hx
    obtain ⟨j,hj,p⟩ := index (xs:=xs) (r:=r) (ys:=[x])
      (listed.mpr ⟨o.sublist (by simp [hx]) (by simp),by simp⟩)
    exact ⟨j,hj,by rw [p]; simp⟩

theorem paths {j} (hj : j ∈ o.cover.ids) :
    (o.cover.path j).Sublist xs ∧ (o.cover.path j).Pairwise r :=
  listed.mp (lookup hj)

theorem simple (j) (hj : j ∈ o.cover.ids) : (o.cover.path j).Nodup :=
  o.order.nd.sublist (o.paths hj).1

theorem sub (j) (hj : j ∈ o.cover.ids) : o.cover.path j ⊆ xs := (o.paths hj).1.subset

theorem bound {p : Point → Rat} (s : o.cover.Optimum p) (zs : List Point)
    (a : zs ⊆ xs) (b : zs.Pairwise r) : sumR zs s.w ≤ 1 := by
  obtain ⟨j,hj,e⟩ := index (listed.mpr ⟨o.sublist a b,b⟩)
  rw [← e]
  exact s.feasible _ hj

end ChainOrder

end EH26.Slack.Construction
