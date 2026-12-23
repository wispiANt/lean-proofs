module
public import FourHoles.Sharp.Reduction
import Mathlib.Tactic.Tauto
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {H L : Finset Point} {a b c d : Point}

theorem repeatedSide (m : Misses H L) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ L)
    (hd : d ∈ L) (ab : a 0 < b 0) :
    (Turn a b c ↔ Turn a b d) ∧ (Turn a b c ↔ ¬Turn b a d) := by
  have ne : a ≠ b := fun e => ab.ne (congrFun e 0)
  have nz := m a ha b hb ne d (subset_convexHull ℝ (L : Set Point) hd)
  have t := sideIff m ha hb ne hc hd
  refine ⟨t,t.trans ?_⟩
  unfold Turn
  rw [reverseArea a b d,neg_pos]
  exact ⟨fun p => not_lt_of_ge p.le,fun h => lt_of_le_of_ne (le_of_not_gt h) nz.symm⟩

theorem fromLeft (s : Siblings H L) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ L)
    (hd : d ∈ L) (ac : a 0 < c 0) (cb : c 0 < b 0) (cd : c 0 < d 0) (diff : d 0 ≠ b 0) :
    Turn c d a ↔ ¬Turn a b c := by
  have t := repeatedSide s.ab ha hb hc hd (ac.trans cb)
  have u := repeatedSide s.ba hc hd ha hb cd
  have rot : ∀ p q r, Turn q r p ↔ Turn p q r :=
    fun p q r => by unfold Turn; rw [rotate]
  rcases lt_trichotomy (d 0) (b 0) with db|db|bd
  · have f := packet a c d b ac cd db
    unfold BetweenSigns at f
    have w : Turn a c d ↔ Turn d b c := (rot a c d).symm.trans (u.1.trans (rot c d b).symm)
    have k := repeatedSide s.ab ha hb hc hc (ac.trans cb)
    have r := rot b a c
    have j := rot a c d
    grind only
  · exact False.elim (diff db)
  · have f := packet a c b d ac cb bd
    unfold BetweenSigns at f
    have x := rot b a c
    have k := repeatedSide s.ab ha hb hc hc (ac.trans cb)
    have y := (rot a c d).symm.trans u.2
    have z := rot d c b
    have j := rot a c d
    grind only

def SeparateX (H L : Finset Point) := ∀ a ∈ H, ∀ b ∈ L, a 0 ≠ b 0

theorem crossing (s : Siblings H L) (diff : SeparateX H L) (ha : a ∈ H) (hb : b ∈ H)
    (hc : c ∈ L) (hd : d ∈ L) (ab : a 0 < b 0) (cd : c 0 < d 0)
    (ad : a 0 < d 0) (cb : c 0 < b 0) : Turn c d a ↔ ¬Turn a b c := by
  rcases lt_or_gt_of_ne (diff _ ha _ hc) with ac|ca
  · exact fromLeft s ha hb hc hd ac cb cd (diff _ hb _ hd).symm
  have h := fromLeft s.symm hc hd ha hb ca ad ab (diff _ hb _ hd)
  exact ⟨fun u v => h.mp v u,fun u => Classical.byContradiction fun q => u (h.mpr q)⟩

structure Span (H : Finset Point) where
  lo : Point
  hi : Point
  left : lo ∈ H
  right : hi ∈ H
  width : lo 0 < hi 0
  bounds : ∀ a ∈ H, lo 0 ≤ a 0 ∧ a 0 ≤ hi 0

def Higher (x : Span H) (y : Span L) :=
  (∀ a ∈ H, ∀ b ∈ H, a 0 < b 0 → a 0 < y.hi 0 → y.lo 0 < b 0 →
    ∀ c ∈ L, ¬Turn a b c) ∧
  (∀ a ∈ L, ∀ b ∈ L, a 0 < b 0 → a 0 < x.hi 0 → x.lo 0 < b 0 →
    ∀ c ∈ H, Turn a b c)

theorem higherOfTurn (s : Siblings H L) (diff : SeparateX H L) (x : Span H) (y : Span L)
    (ad : x.lo 0 < y.hi 0) (cb : y.lo 0 < x.hi 0) (p : Turn y.lo y.hi x.lo) : Higher x y := by
  have u := (crossing s diff x.left x.right y.left y.right x.width y.width ad cb).mp p
  constructor
  · intro a ha b hb ab ax yb c hc
    have t := (sideIff s.ba y.left y.right (fun e => y.width.ne (congrFun e 0)) x.left ha).mp p
    have n := (crossing s diff ha hb y.left y.right ab y.width ax yb).mp t
    exact mt (sideIff s.ab ha hb (fun e => ab.ne (congrFun e 0)) hc y.left).mp n
  · intro a ha b hb ab ax yb c hc
    have t := mt (sideIff s.ab x.left x.right (fun e => x.width.ne (congrFun e 0)) ha y.left).mp u
    have n := (crossing s diff x.left x.right ha hb x.width ab yb ax).mpr t
    exact (sideIff s.ba ha hb (fun e => ab.ne (congrFun e 0)) x.left hc).mp n

theorem overlap (s : Siblings H L) (diff : SeparateX H L) (x : Span H) (y : Span L)
    (ad : x.lo 0 < y.hi 0) (cb : y.lo 0 < x.hi 0) : Higher x y ∨ Higher y x := by
  by_cases t : Turn y.lo y.hi x.lo
  · exact .inl (higherOfTurn s diff x y ad cb t)
  have h := crossing s diff x.left x.right y.left y.right x.width y.width ad cb
  exact .inr (higherOfTurn s.symm (fun a ha b hb => (diff b hb a ha).symm) y x cb ad
    (not_not.mp (mt h.mpr t)))
end FourHoles.CornerGeometry
