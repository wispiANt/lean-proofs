module

public import EH26.ExtractPrune

/-! Average the one-band tariff with the exact uniform distribution.
Use the integer log count plus one for the upper end of its bit bin. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Erdos838.Core

theorem unit_base {k : Nat} (hk : 8 ≤ k) :
    0 < (mBase k:Rat) ∧ 4 ≤ unit k * mBase k := by
  have a := Rat.natCast_le_natCast.mpr (Nat.le_max_right 256 (4*k))
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at a
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (unit_bounds hk).1)
  have e : unit k * k = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
  exact ⟨Rat.natCast_pos.mpr (by unfold mBase; omega),by unfold mBase; grind⟩

theorem base_loss {k : Nat} (hk : 8 ≤ k) {q d : Rat} (pd : 0 < d) (pq : 0 ≤ q)
    (small : q*mBase k*mBase k ≤ 2*d) :
    q ≤ d ∧ q*(d/mBase k) ≤ d*d*tol k := by
  obtain ⟨pm,e⟩ := unit_base hk
  have big : (256:Rat) ≤ mBase k := Rat.natCast_le_natCast.mpr (Nat.le_max_left ..)
  have a := Rat.mul_le_mul_of_nonneg_left big pq
  have b := Rat.mul_le_mul_of_nonneg_left big (Rat.mul_nonneg pq (Rat.le_of_lt pm))
  refine ⟨by grind,?_⟩
  have l := EH25.Geo.pow_mono (show (0:Rat) ≤ 4 by decide) e 3
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at l
  have u := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.mul_pos pd pd))
  have v := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt pd)
  have f := congrArg (fun x : Rat => d*d*(mBase k:Rat)*mBase k*mBase k*x) (tol_eq k)
  dsimp only [eta] at f
  apply Rat.le_of_mul_le_mul_right _ pm
  rw [Rat.mul_assoc q,Rat.div_mul_cancel (Rat.ne_of_gt pm)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos pm pm)
  have := Rat.mul_pos pd pd
  grind

/-- Q labels occur equally often. The second inequality is the
per-tree budget and the third is the sum. -/
structure Bands {k : Nat} (P : Population k) (d : Nat) where
  q : Nat
  band : P.T → Nat
  budget : Nat → Rat
  many : 0 < q
  scale_eq : P.scale * d = q
  small : (q:Rat)*mBase k*mBase k ≤ 2*(d:Rat)
  uniform : ∀ f : Nat → Rat, (q:Rat)*P.c.law.mean (f ∘ band) = total (List.range q) f
  perTree : ∀ t, P.mask (tariff k) t * discount k * d ≤ budget (band t)
  summed : total (List.range q) budget ≤ ((Geo.g (2^d)).log2:Rat) + 1 +
    (q:Rat)*((d:Rat)/mBase k+4)

namespace Bands
variable {k d : Nat} {P : Population k} (b : Bands P d)

include b in
theorem cost (hk : 8 ≤ k) (pd : 0 < d) (large : 5 ≤ (d:Rat)*tol k) :
    P.expected (tariff k) * discount k ≤ Geo.scale (2^d) + eta k := by
  have h := Rat.natCast_pos.mpr pd
  obtain ⟨a,c⟩ := base_loss hk h (Rat.natCast_nonneg (a:=b.q)) b.small
  have u : P.c.law.mean (fun t => ((d:Rat)*discount k)*P.mask (tariff k) t) ≤
      P.c.law.mean (b.budget ∘ b.band) := by
    apply EH25.Geo.empirical_mono
    intro t _
    have := b.perTree t
    dsimp only [Function.comp_apply]
    grind
  rw [P.c.law.scale] at u
  have v := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a:=b.q))
  rw [b.uniform] at v
  have z := Rat.le_trans v b.summed
  rw [← b.scale_eq] at z
  have e := Rat.mul_le_mul_of_nonneg_right large (Rat.le_of_lt h)
  have t := congrArg (fun x : Rat => (d:Rat)*d*x) (tol_eq k)
  have one : (1:Rat) ≤ d := Rat.natCast_le_natCast.mpr pd
  have eq : Geo.scale (2^d)*(d:Rat)^2 = ((Geo.g (2^d)).log2:Rat) := by
    rw [Geo.scale,Nat.log2_two_pow,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos h))]
  rw [Rat.pow_succ,Rat.pow_one] at eq
  unfold Population.expected
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos h h)
  have r := b.scale_eq
  rw [← r] at a c
  grind

end Bands
end EH26.Extract
