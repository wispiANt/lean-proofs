module

public import EH26.Rooted

/-! Convert a two-sided bridge estimate for individual pairs of roots
into the one-set bound used by the iteration. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry

theorem log_product (u v : Nat) :
    (u*v).log2 ≤ u.log2+v.log2+2 := by
  have w := log_mono (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n:=u)))
    (Nat.le_of_lt (Nat.lt_log2_self (n:=v))))
  rw [← Nat.pow_add,Nat.log2_two_pow] at w
  omega

theorem bin_bound {xs : List Point} (o : Ordered xs) (p : 0 < xs.length)
    {d : Nat} (hd : 1 ≤ d) (h : (cost xs).log2 ≤ 5*d^2) :
    ((count xs .cup).log2+1).log2 ≤ 2*d.log2+7 := by
  have v := count_lower o .cap
  have u : count xs .cup ≤ cost xs := by
    have := Nat.mul_le_mul_left (count xs .cup) (show 1 ≤ count xs .cap by omega)
    rwa [Nat.mul_one] at this
  have b := Nat.le_trans (log_mono u) h
  have t : 1 ≤ d^2 := Nat.pow_pos hd
  have w := log_mono (show (count xs .cup).log2+1 ≤ 6*d^2 by omega)
  have l := log_product 6 (d^2)
  have := square_bits d
  rw [show Nat.log2 6 = 2 by decide] at l
  omega

def Side (xs : List Point) (k d : Nat) (ys : List Point) :=
  ys.Sublist xs ∧ 0 < ys.length ∧
    xs.length.log2 ≤ ys.length.log2 + 2000*k*(d.log2+1)

def Split (k d : Nat) (xs : List Point) : Prop :=
  ∃ ls rs r t, Side xs k d ls ∧ Side xs k d rs ∧ EndRule r ∧ EndRule t ∧
    ∀ p ∈ ls, ∀ q ∈ rs, bill ls r p + bill rs t q ≤
      (convexCount xs).log2 + (cost xs).log2 + d^2/(2*k)

theorem good_side {xs : List Point} {k d : Nat} (s : Split k d xs) :
    ∃ ys r, Side xs k d ys ∧ EndRule r ∧
    ∀ p ∈ ys, bill ys r p ≤ ((convexCount xs).log2 + (cost xs).log2 + d^2/(2*k))/2 := by
  obtain ⟨ls,rs,r,t,l,h,u,v,c⟩ := s
  let B := ((convexCount xs).log2 + (cost xs).log2 + d^2/(2*k))/2
  by_cases g : ∀ p ∈ ls, bill ls r p ≤ B
  · exact ⟨ls,r,l,u,g⟩
  refine ⟨rs,t,h,v,fun q hq => ?_⟩
  apply Classical.byContradiction
  intro no
  apply g
  intro p hp
  have := c p hp q hq
  unfold B
  omega

theorem slow (C d : Nat) (h : 2^(2*C+5) ≤ d) : C*(d.log2+1) ≤ d := by
  have u := log_large h
  have t := Pascal.enough (t:=d.log2) (by omega)
  have j := Nat.log2_self_le (n:=d) (by have : 0 < 2^(2*C+5) := Nat.pow_pos (by decide); omega)
  have a := Nat.mul_le_mul_right d.log2 (show 2*C ≤ d.log2 by omega)
  have b := Nat.mul_le_mul_left C (show 1 ≤ d.log2 by omega)
  grind

theorem of_split {k d : Nat} (hk : 2 ≤ k) (hd : 24*k ≤ d)
    (small : 10*k*k*(2000*k+9)*(d.log2+1) ≤ d)
    (s : ∀ xs : List Point, Valid xs → d ≤ 2*xs.length.log2 → xs.length.log2 ≤ d →
      (cost xs).log2 ≤ 5*d^2 → Split k d xs) : Step k d := by
  intro xs v l u c
  obtain ⟨ys,r,⟨t,p,w⟩,hr,b⟩ := good_side (s xs v l u c)
  obtain ⟨zs,q,z,g⟩ := thin (v.order.sublist t) hr p b
  have y := log_mono t.length_le
  have h := bin_bound (v.order.sublist t) p (show 1 ≤ d by omega)
    (Nat.le_trans (log_mono (cost_mono v.order t)) c)
  refine ⟨zs,q.trans t,?_,?_⟩
  · have m := Nat.le_trans (log_mono z) (log_product _ _)
    have a : xs.length.log2 - zs.length.log2 ≤ (2000*k+9)*(d.log2+1) := by grind
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (by rwa [← Nat.mul_assoc])
  · have a := Nat.mul_le_mul_left k (show 2*(cost zs).log2 ≤
        (convexCount xs).log2 + (cost xs).log2 + d^2/(2*k) + 4*d+8 by omega)
    have e := Nat.mul_div_le (d^2) (2*k)
    have h₁ := Nat.mul_le_mul_right d hd
    have h₂ := Nat.mul_le_mul_left k (show 1 ≤ d by omega)
    grind

end EH26.Splice
