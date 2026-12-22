module

public import EH26.RegisterMoment

/-! Coarse log enclosures by dyadic bins. The constant slack here
is only for pathwise errors charged before division by L. -/

@[expose] public section
namespace EH26.Registers.Box
open Erdos838.Core EH25.Geo EH25.Opt EH25.Opt.Log
variable {x a b e d : Rat}

theorem move (h : Box x a e) (l : b-d ≤ a-e) (r : a+e ≤ b+d) : Box x b d := by
  obtain ⟨f,s,n,t⟩ := h
  exact ⟨_,s,n,fun m hm => ⟨Rat.le_trans l (t m hm).1,Rat.le_trans (t m hm).2 r⟩⟩

theorem dyadic (px : 0 < x) (ux : x ≤ 1) (k : Nat)
    (lo : (1/2:Rat)^(k+1) ≤ x) (hi : x ≤ (1/2:Rat)^k) : Box x k 2 := by
  have a : 0 < (1/2:Rat) := by decide +kernel
  have b : (1/2:Rat) ≤ 1 := by decide +kernel
  have upper := power_order a b px ux (p:=k+1) (q:=1) (by rw [Rat.pow_one]; exact lo)
  have lower := power_order px ux a b (p:=1) (q:=k) (by rw [Rat.pow_one]; exact hi)
  obtain ⟨N,f⟩ := upper.eventual a
  obtain ⟨M,g⟩ := lower.eventual a
  refine ⟨fun n => series x n / norm n,⟨px,ux,by decide,Same.eq ?_⟩,N+M+1,?_⟩
  · intro n hn
    rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt (norm_pos n hn))]
  · intro n hn
    have hp : 0 < n := by omega
    have p := norm_pos n hp
    specialize f n (by omega)
    specialize g n (by omega)
    simp only [Rat.natCast_ofNat,Rat.natCast_add,Rat.one_mul] at f g
    change series x n ≤ ((k:Rat)+1)*norm n + 1/2 at f
    change (k:Rat)*norm n ≤ series x n + 1/2 at g
    have := norm_twice n hp
    have : (1/2:Rat)*2=1 := by decide +kernel
    constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;>
      rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] <;> grind

private theorem slow (n : Nat) : (n:Rat)+1 ≤ (2:Rat)^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    have := Rat.natCast_nonneg (a:=n)
    generalize (2:Rat)^n = z at *
    grind

theorem bin (px : 0 < x) (ux : x ≤ 1) : ∃ k : Nat, Box x k 2 := by
  have tiny : ∃ n : Nat, (1/2:Rat)^(n+1) ≤ x := by
    obtain ⟨n,_,_,h⟩ := huge _ 1 px 0
    refine ⟨n,?_⟩
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=n+1) (show 0 < (2:Rat) by decide))
    rw [← pow_mul,show (2:Rat)*(1/2) = 1 by decide +kernel,one_pow]
    have t := Rat.mul_le_mul_of_nonneg_right (slow (n+1)) (Rat.le_of_lt px)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at t
    grind
  obtain ⟨k,l,minimal⟩ := Geo.least tiny
  refine ⟨k,dyadic px ux k l ?_⟩
  cases k with
  | zero => rwa [Rat.pow_zero]
  | succ k =>
    have no : ¬ (1/2:Rat)^(k+1) ≤ x := fun h => Nat.not_succ_le_self k (minimal k h)
    exact Rat.le_of_lt (Rat.not_le.mp no)

/-- A conditional probability u accounts for one slot. At the two
ends posterior masses are x and y. The factor w is the product of
all other inverse gains, so x = u*y*w. -/
theorem slot_cost {u y w s t g r : Rat} (pu : 0 < u) (uu : u ≤ 1)
    (start : Box x s e) (stop : Box y t d) (extra : Box w g r)
    (nonneg : 0 ≤ g) (account : u*y*w = x) :
    Box u (s-t) (e+d+g+r+4) := by
  obtain ⟨k,h⟩ := bin pu uu
  have b := (h.mul stop).mul extra
  rw [account] at b
  have := b.compare start Rat.le_refl
  have := start.compare b Rat.le_refl
  apply h.move <;> grind

end EH26.Registers.Box
