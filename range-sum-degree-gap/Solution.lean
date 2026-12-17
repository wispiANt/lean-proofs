module

public import RangeSumDegreeGap

@[expose] public section

open Polynomial

namespace RangeSumDegreeGap

theorem classification {p : ℕ} [Fact p.Prime] (ho : Odd p) (h : (ZMod p)[X]) :
    (h.natDegree = (p-1)/2 ∧ (∑ x : ZMod p, (h.eval x).val) = p) ↔
    (∃ a b : ZMod p, a ≠ 0 ∧
      (h = 1 + (C a * X + C b)^((p-1)/2) ∨
       h = C ((2 : ZMod p)⁻¹) * (1 + (C a * X + C b)^((p-1)/2)))) := by
  exact (RangeGap.exceptional_iff h ho).symm

theorem gap {p : ℕ} [Fact p.Prime] (ho : Odd p) (h : (ZMod p)[X])
    (hpos : 0 < h.natDegree) (hs : (∑ x : ZMod p, (h.eval x).val) = p)
    (hne : ¬ (∃ a b : ZMod p, a ≠ 0 ∧
      (h = 1 + (C a * X + C b)^((p-1)/2) ∨
       h = C ((2 : ZMod p)⁻¹) * (1 + (C a * X + C b)^((p-1)/2))))) :
    5 * (p-1) ≤ 9 * h.natDegree := by
  exact RangeGap.uniform_gap h ho hpos hs hne

theorem sharpness :
    let h : (ZMod 19)[X] :=
      C 5 + C 17 * X^2 + C 6 * X^4 + C 3 * X^6 + C 14 * X^8 + C 15 * X^10
    (∑ x : ZMod 19, (h.eval x).val) = 19 ∧
    (∀ x : ZMod 19, h.eval (-x) = h.eval x) ∧ h.natDegree = 10 := by
  exact RangeGap.sharp_example

theorem cubic {p k : ℕ} [Fact p.Prime] (hpk : p = 3*k + 2) (hk : 3 ≤ k) :
    let h : (ZMod p)[X] := ∑ x : ZMod p, (1 - (X - C (x^3 + x))^(p-1))
    (∑ y : ZMod p, (h.eval y).val) = p ∧ h.natDegree = 2*k := by
  exact RangeGap.cubic_profile hpk hk

theorem no_cutoff (N : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, N < p ∧ Odd p ∧
      (letI : Fact p.Prime := ⟨hp⟩
       ∃ h : (ZMod p)[X], (∑ a : ZMod p, (h.eval a).val) = p ∧
         (p-1)/2 < h.natDegree ∧ h.natDegree ≤ p-1 ∧ ¬ (∃ a b : ZMod p, a ≠ 0 ∧
             (h = 1 + (C a * X + C b)^((p-1)/2) ∨
              h = C ((2 : ZMod p)⁻¹) * (1 + (C a * X + C b)^((p-1)/2)))) ∧
         h.natDegree = 2*(p-1)/3 ∧ 3*h.natDegree < 2*(p-1)) := by
  exact RangeGap.no_two_thirds_cutoff N

end RangeSumDegreeGap
