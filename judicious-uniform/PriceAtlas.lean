module

public import PriceOrigin
public import PositiveGrid
public import Compact
public import BlockCertificate

@[expose] public section

/-! A list of shared interpolation bands for one mesh. The two subdivision
trees of a band are checked once, independently of how many cells use it. -/
open Set
namespace TwoColours.Cells
open Reduced

structure PriceTree where
  slack : Fr
  ceiling : Fr
  d : Fr
  z : Fr
  code : ℕ

namespace PriceTree
variable (p : PriceTree) (m : ℕ) (l r : Fr)

def check :=
  let tree := Fr.unpack l p.code
  if p.slack.le (Fr.nat 0) then
    Fr.originTest m l r p.ceiling p.d p.z &&
    tree.check m l r p.ceiling p.d (Fr.root l)
  else
    (p.d.pow 2).le p.slack &&
    tree.positive m l r p.slack p.ceiling p.d (Fr.root l)

variable {p m l r}

theorem sound (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
    (ok : p.check m l r = true) :
    ∀ ρ ∈ Icc l.val r.val, FreeBound m ρ p.slack.val p.ceiling.val := by
  simp only [check,Fr.vle,Fr.vnat,Nat.cast_zero] at ok
  split at ok
  next h =>
    rw [le_antisymm h p.slack.nn]
    rw [Bool.and_eq_true] at ok
    exact Fr.complete hm hl hr (Fr.origin_ok hm hl hr ok.1) ok.2
  next h =>
    rw [Bool.and_eq_true] at ok
    exact Fr.positive_bound hm hl hr (not_le.mp h)
      (by simpa using ok.1) ok.2

end PriceTree

structure PriceStrip where
  lower : Fr
  upper : Fr
  first : PriceTree
  last : PriceTree

namespace PriceStrip
variable (b : PriceStrip) (m : ℕ) (x y : Fr)

def check :=
  !(b.lower.le (Fr.nat 0)) && !(b.upper.le (Fr.nat 0)) &&
  b.first.check m b.lower b.upper && b.last.check m b.lower b.upper

def covers := b.lower.le (Quote.odds x) && (Quote.odds y).le b.upper
def quote : Quote := .band b.first.slack b.last.slack b.first.ceiling b.last.ceiling

variable {b m x y}

private lemma pos {x : Fr} (h : (!x.le (Fr.nat 0)) = true) : 0 < x.val := by
  by_contra! h'
  have h0 : x.le (Fr.nat 0) = true := by simpa using h'
  simp [h0] at h

theorem sound (hm : 0 < m) (ok : b.check m = true) (cover : b.covers x y = true) :
    b.quote.Evidence m x y := by
  simp only [check,Bool.and_eq_true] at ok
  simp only [covers,Bool.and_eq_true,Fr.vle] at cover
  obtain ⟨⟨⟨hl,hr⟩,ha⟩,hb⟩ := ok
  intro ρ hρ
  have hx : ρ ∈ Icc b.lower.val b.upper.val :=
    ⟨cover.1.trans hρ.1,hρ.2.trans cover.2⟩
  exact ⟨PriceTree.sound hm (pos hl) (pos hr) ha ρ hx, PriceTree.sound hm (pos hl) (pos hr) hb ρ hx⟩

end PriceStrip

inductive PriceChoice (n : ℕ)
  | entropy (N L : Fr)
  | strip (i : Fin n)

structure PriceAtlas (n : ℕ) where
  book : Fin n → PriceStrip
  cell : ℕ → PriceChoice n

namespace PriceAtlas
variable {n : ℕ} (p : PriceAtlas n) (t : Mesh)

def quote (i : ℕ) : Quote :=
  match p.cell i with
  | .entropy N L => .entropy N L
  | .strip j => (p.book j).quote

def covers (i : ℕ) :=
  match p.cell i with
  | .entropy _ _ => true
  | .strip j => (p.book j).covers (t.x i) (t.x (i+1))

def check :=
  decide (0 < t.H-1) &&
  (List.finRange n).all (fun j => (p.book j).check (t.H-1)) &&
  (List.range t.count).all (p.covers t)

variable {p t}
theorem evidence (ok : p.check t = true) : t.evidence p.quote := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,List.mem_range] at ok
  intro i hi
  have cover := ok.2 i hi
  unfold covers at cover
  unfold quote
  cases e : p.cell i with
  | entropy N L => exact True.intro
  | strip j =>
    rw [e] at cover
    exact PriceStrip.sound ok.1.1 (ok.1.2 j) cover

end PriceAtlas
end TwoColours.Cells
