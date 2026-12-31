module

public import AlonThree.Seed
public import AlonThree.PlaneStep
public import AlonThree.ScaleBounds
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Starting the iteration at arbitrarily large scales

For a large integer w, take 2^w copies of the fixed seed and omit 2^w
lines on a prime plane of order between 2^(16w) and 2^(17w). This choice
gives room for the explicit tester constants while keeping the omitted
fraction small.
-/

namespace AlonThree
namespace Initial

theorem plane_sizes {w p a s : ℕ} (hw : 5 ≤ w) (lo : 2^(16*w) ≤ p)
    (hi : p ≤ 2^(17*w)) (ha : 0 < a) (small : a ≤ 2^(2*w)) (hs : s ≤ a) :
    let H := 2^w
    5 ≤ H ∧ 4*H^2 < p / 2 / a ∧ 2*p^2*H.choose 5 < (p / 2 / a)^5 ∧
      H < p^2 ∧ 4*H*s ≤ p^2 ∧ p^2*a + 1 ≤ (2^(16*w))^6 ∧
      32 ≤ p^2 * ((2^(16*w))^500000 * a) ∧
      p^2 * ((2^(16*w))^500000 * a) ≤ 2^(10000000*w) := by
  have intervals : 2^(13*w) ≤ p / 2 / a := by
    rw [Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)) ?_
    rw [← pow_add, ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans lo
  have p2 : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have many : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw
  have fit : 2^w < p^2 :=
    (Nat.pow_lt_pow_right (by decide) (show w < 16*w by omega)).trans_le (lo.trans p2)
  refine ⟨by omega, ?_, ?_, fit, ?_, ?_, ?_, ?_⟩
  · apply lt_of_lt_of_le _ intervals
    rw [← pow_mul, show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · refine lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi 2)) (Nat.choose_le_pow _ _)) ?_
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left intervals 5)
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ (hs.trans small)) ?_
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (lo.trans p2)
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hi _) small) ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact (many.trans fit.le).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hi _)
      (Nat.mul_le_mul_left _ small)) ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem density {c d : ℝ} {H t D a s : ℕ}
    (margin : c < d) (large : d / (d - c) < H)
    (hp : 0 < H) (fit : H < t) (thin : H*H ≤ t) (hd : 0 < D) (ha : 0 < a)
    (seed : d * a < (s : ℝ)) :
    c * ((t * (D*a) : ℕ) : ℝ) < (((t-H)*(D*s) : ℕ) : ℝ) := by
  have h₁ := (div_lt_iff₀ (sub_pos.mpr margin)).mp large
  have h₂ : (H:ℝ)*H ≤ t := by exact_mod_cast thin
  have h₃ : (H:ℝ) < t := by exact_mod_cast fit
  have diff : c * t < ((t:ℝ) - H) * d := by
    linarith only [mul_lt_mul_of_pos_right h₁ (show 0 < (H:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr margin).le]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub fit.le, Nat.cast_mul]
  calc
    _ = c * t * (D * (a:ℝ)) := by ring
    _ < ((t:ℝ) - H) * d * (D * (a:ℝ)) := mul_lt_mul_of_pos_right diff (by positivity)
    _ = (((t:ℝ) - H) * D) * (d*a) := by ring
    _ < (((t:ℝ) - H) * D) * s :=
      mul_lt_mul_of_pos_left seed (mul_pos (sub_pos.mpr h₃) (by positivity))
    _ = _ := by ring

/-- Declare every nonempty deletion pattern bad without changing any
other parameter. -/
def reset {V : Type} [Fintype V] {G : SimpleGraph V} {s L loss : ℕ}
    (A : Block V G s L loss) : Block V G s L loss where
  color := A.color
  proper := A.proper
  balanced := A.balanced
  mark := A.mark
  bad := fun E => E.Nonempty
  increasing := fun _ _ h he => he.mono h
  good_empty := by simp
  positive := A.positive
  cap := A.cap
  silent := A.silent
  select := by
    intro E he
    have : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst E
    exact A.select ∅ A.good_empty

end Initial
open Filter ScaleBounds

set_option exponentiation.threshold 70000 in
/-- The initial block satisfying the size, reserve, density and tester
requirements for starting the iteration above any prescribed scale. -/
theorem exists_initial (c : ℝ) (hc : c < 1/2) (vmin : ℕ) :
    ∃ v ≥ vmin, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (s L loss : ℕ) (A : Block V G s L loss),
      32 ≤ Fintype.card V ∧ Fintype.card V ≤ 2^v ∧ 10^7*v^2 ≤ L ∧
      4*decoderCost (16*v) ≤ loss ∧ c * Fintype.card V < (s : ℝ) ∧
      ∀ E, A.bad E ↔ E.Nonempty := by
  classical
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  obtain ⟨m, r, seed⟩ := exists_seed d hd
  obtain ⟨b, hb⟩ := exists_nat_gt (d / (d-c))
  obtain ⟨w, hw, minw, bw, mw, large, poly, tester⟩ :=
    ((eventually_ge_atTop (160000000 : ℕ)).and
      ((eventually_ge_atTop vmin).and ((eventually_ge_atTop b).and
      ((eventually_ge_atTop (2^m*3)).and
      ((eventual_monomial (4*10^7*10000000^2) 2).and
      ((eventual_decoderCost 2).and eventual_rise_from_loss)))))).exists
  let v := 10000000*w
  let H := 2^w
  let D := (2^(16*w))^500000
  have hpow : w ≤ H := (Nat.lt_two_pow_self).le
  have hH : 0 < H := by omega
  have hD : 4 ≤ D := by
    unfold D
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ 16*w*500000)
  obtain ⟨p, hp, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(16*w)) (by positivity)
  let : Fact p.Prime := ⟨hp⟩
  have upper : p ≤ 2^(17*w) := by
    rw [← pow_succ'] at hi
    exact hi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ratio, A, _⟩ := seed H hH
  have ha : 0 < Fintype.card (SeedSite m H) := by rw [seed_card]; positivity
  have small : Fintype.card (SeedSite m H) ≤ 2^(2*w) := by
    rw [seed_card, two_mul, pow_add]
    exact Nat.mul_le_mul_left H (mw.trans hpow)
  have hs : H * (cubeVolume m r * 3) ≤ Fintype.card (SeedSite m H) := by
    obtain ⟨I,hI,_⟩ := A.select ∅ A.good_empty ∅ (by simp) 0
    exact hI.card_eq ▸ Finset.card_le_univ I
  obtain ⟨many, few, rare, fit, budget, jobs, lower, size⟩ :=
    Initial.plane_sizes (by omega : 5 ≤ w) lo.le upper ha small hs
  have hq : 4*decoderCost (16*w) ≤ H :=
    (poly (16*w) (by omega) (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))).le
  obtain ⟨hn, room, pay⟩ := tester 500000 D H le_rfl le_rfl hq
  obtain ⟨G, ⟨B⟩⟩ := Plane.step A many few rare fit.le hD budget ha hn jobs room pay
  have count : Fintype.card (Plane.Unit p × Fin D × SeedSite m H) =
      p^2 * (D * Fintype.card (SeedSite m H)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, sq]
  refine ⟨v, by unfold v; omega, Plane.Unit p × Fin D × SeedSite m H,
    inferInstance, inferInstance, G, _, _, _, Initial.reset B, ?_, ?_, ?_, ?_, ?_,
    fun _ => Iff.rfl⟩
  · rw [count]
    exact lower
  · rw [count]
    exact size
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show 10^7 * v^2 * 4 = 4*10^7*10000000^2*w^2 by unfold v; ring]
    exact large.le
  · have val := poly (16*v) (by unfold v; omega)
      (by rw [sq]; unfold v; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hw)
    have hle : 2^w ≤ 2^(16*w) := Nat.pow_le_pow_right (by decide) (by omega)
    exact val.le.trans (hle.trans (lo.le.trans (Nat.le_self_pow (by decide) _)))
  · rw [count]
    have thin : H*H ≤ p^2 := by
      rw [← sq]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide)
        (show w ≤ 16*w by omega)).trans lo.le) _
    exact Initial.density hcd (hb.trans_le (Nat.cast_le.mpr (bw.trans hpow))) hH fit thin
      (by omega : 0 < D) ha ratio

end AlonThree
