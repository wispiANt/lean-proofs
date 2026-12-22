module

public import EH26.GeoCap
public import EH26.GeoConvex
public import EH26.GeoES
public import EH26.GeoThin

/-! Positive lower bound for both planar counting problems. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

/-- A large transversal always contains a long convex chain. The
selection lemma turns its length into a lower bound on the ambient count. -/
theorem incidence {xs : List Point} (v : Valid xs) (B r : Nat) (b : 0 < B)
    (room : (2^(r+r)+1)*B ≤ xs.length) : B^(r+1) ≤ convexCount xs := by
  obtain ⟨ys,s,e,all⟩ := Thin.sparse v.order.nd _ _ b room (convex xs)
  apply Classical.byContradiction
  intro no
  have bound (d : Dir) : Budget ys d r := by
    intro zs t h
    by_cases ne : zs = []
    · simp [ne]
    have sub := t.trans s
    have ext := chain_extreme (v.sub sub).order h
    have pow := all zs (mem_convex.mpr ⟨sub,ne,ext⟩) t
    exact Nat.le_of_not_gt (fun gt => no (Nat.le_trans (Nat.pow_le_pow_right b gt) pow))
  have := cup_cap (v.sub s) (bound .cup) (bound .cap)
  omega

theorem many_convex (k : Nat) : 2^(2*k*k) ≤ f (2^(4*k)) := by
  obtain ⟨xs,v,e,c⟩ := (f_spec (2^(4*k))).1
  rw [← c, Nat.pow_mul]
  cases k with
  | zero =>
    have u := Nat.le_trans (count_lower v.order .cup) (count_convex v.order _)
    simp only [e] at u
    exact u
  | succ k =>
    apply incidence v _ k (Nat.pow_pos (by decide))
    rw [e,show 4*(k+1) = 2*(k+1)+2*(k+1) by omega,Nat.pow_add 2 (2*(k+1))]
    apply Nat.mul_le_mul_right
    have pos : 0 < 2^(k+k) := Nat.pow_pos (by decide)
    rw [show 2*(k+1) = (k+k)+2 by omega,Nat.pow_add 2 (k+k)]
    omega

/-- A version with explicit end effects, valid for every N ≥ 1. -/
theorem f_log_lower {n : Nat} (pos : 0 < n) :
    n.log2^2 ≤ 8*(f n).log2 + 6*n.log2 := by
  let d := n.log2
  let k := d/4
  have lo : 4*k ≤ d := by unfold k; omega
  have hi : d ≤ 4*k+3 := by unfold k; omega
  have le := Nat.le_trans (Nat.pow_le_pow_right (n:=2) (by decide) lo)
    (Nat.log2_self_le (Nat.ne_of_gt pos))
  have a := log_mono (Nat.le_trans (many_convex k) (f_mono le))
  rw [Nat.log2_two_pow] at a
  have p := Nat.mul_le_mul_right d hi
  have q := Nat.mul_le_mul_left (4*k) hi
  rw [Nat.add_mul] at p
  rw [Nat.mul_add] at q
  have eq : 4*k*(4*k) = 8*(2*k*k) := by grind
  rw [eq] at q
  change d^2 ≤ 8*(f n).log2 + 6*d
  rw [Nat.pow_two]
  omega

noncomputable def convexScale (n : Nat) : Rat := ((f n).log2 : Rat) / (n.log2 : Rat)^2

theorem convex_scale_le {n : Nat} (hn : 2 ≤ n) : convexScale n ≤ scale n := by
  have p := Rat.pow_pos (n:=2) (log_pos hn)
  apply div_upper p
  unfold scale
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  exact Rat.natCast_le_natCast.mpr (log_mono (f_le_g n))

theorem positive_tail {e : Rat} (he : 0 < e) : ∃ N : Nat, 2 ≤ N ∧
    ∀ n ≥ N, 1/8 - e ≤ convexScale n ∧ convexScale n ≤ scale n := by
  obtain ⟨N,hN,h⟩ := slack (C:=6) (Rat.mul_pos (show (0:Rat) < 8 by decide) he)
  refine ⟨N,hN,?_⟩
  intro n hn
  have big := Nat.le_trans hN hn
  refine ⟨?_,convex_scale_le big⟩
  have l := Rat.natCast_le_natCast.mpr (f_log_lower (n:=n) (by omega))
  simp only [Rat.natCast_pow,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at l
  specialize h n hn
  have p := Rat.pow_pos (n:=2) (log_pos big)
  have eq := Rat.div_mul_cancel (a:=(1:Rat)) (show (8:Rat) ≠ 0 by decide)
  apply Rat.le_of_mul_le_mul_right _ p
  unfold convexScale
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have t := congrArg (fun x : Rat => x * (n.log2:Rat)^2) eq
  grind

theorem eighth (z : Rat) (hz : tests.aboveInf z) : 1/8 ≤ z := by
  obtain ⟨w,lt,cof⟩ := hz
  obtain ⟨N,_,h⟩ := positive_tail (e:=z-w) (by grind)
  obtain ⟨n,hn,upper⟩ := cof N
  have a := Rat.le_trans (h n hn).1 (h n hn).2
  grind

end EH26.Geo
