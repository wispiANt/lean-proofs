module

public import EH26.Eligible
public import EH26.ExtractCounts

/-! The finite output for the order construction of Part I.
Band numbers are zero-based in increasing time (decreasing slope). -/

@[expose] public section
namespace EH26.Band
open EH25.Opt (mBase)
open Erdos838.Geometry Erdos838.Core EH25.Geo.Cutting EH26.Geo EH26.Geo.Words

def sumGap (g : Point → Point → Nat) : List Point → Nat
  | a::b::l => g a b + sumGap g (b::l)
  | _ => 0

def InBand (edge : Point → Point → Nat) (i : Nat) (xs : List Point) :=
  ∀ u ∈ xs, ∀ v ∈ xs, u.x < v.x → edge u v = i

open Classical in
noncomputable def earlier (pts : List Point) (gap : Point → Point → Nat)
    (v : Point) (h : Nat) :=
  pts.filter fun u => decide (u.x < v.x ∧ gap u v < h)

structure Frame (k d : Nat) where
  pts : List Point
  valid : Valid pts
  size : pts.length.log2 ≤ d
  large : d * mBase k ≤ pts.length.log2 * mBase k + 2*d
  q : Nat
  many : 0 < q
  small : q * mBase k * mBase k ≤ 2*d
  edge : Point → Point → Nat
  symm : ∀ u v, edge u v = edge v u
  inside : ∀ u ∈ pts, ∀ v ∈ pts, u.x < v.x → edge u v < q
  slopes : ∀ u ∈ pts, ∀ v ∈ pts, ∀ z ∈ pts, u.x ≠ v.x → u.x ≠ z.x →
    edge u v < edge u z → slope u z < slope u v
  gap : Point → Point → Nat
  sparse : ∀ v ∈ pts, ∀ h, (earlier pts gap v h).length ≤ 2^h
  width : Nat
  wide : 0 < width
  apart : ∀ u ∈ pts, ∀ v ∈ pts, u.x < v.x → width ≤ gap u v
  charge : Nat → Bool → Nat
  localBound : ∀ i < q, charge i true + charge i false ≤ (2*(mBase k)^3+2)*width
  runs : ∀ i < q, ∀ s, ∀ xs, xs ⊆ pts → Ordered xs → InBand edge i xs →
    Homogeneous xs (dir s) → sumGap gap xs ≤ charge i s
  summed : total (List.range q) (fun i => ((charge i true + charge i false : Nat):Rat)) ≤
    ((g (2^d)).log2:Rat) + 1 + (q:Rat)*((d:Rat)/mBase k+4)

namespace Frame
variable {k d : Nat} (F : Frame k d)

noncomputable def bad (v : Point) (h : Nat) := earlier F.pts F.gap v h

theorem bad_mem (u v : Point) (h : Nat) :
    u ∈ F.bad v h ↔ u ∈ F.pts ∧ u.x < v.x ∧ F.gap u v < h := by
  classical
  simp [bad,earlier]

theorem bad_length (v : Point) (hv : v ∈ F.pts) (h : Nat) :
    (F.bad v h).length ≤ 2^h := F.sparse v hv h

end Frame
end EH26.Band
