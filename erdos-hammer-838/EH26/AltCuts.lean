module

public import EH26.AltFinite
public import EH26.Restore

/-!
The optimized predecessor program has exactly the two cuts of the
planar cup-cap product, independently of convergence or markedness.
-/

@[expose] public section
namespace EH26.Alt
open EH26.Geo

theorem square_pow {a : Nat} (h : 4 ≤ a) : a^2 ≤ 2^a := by
  induction h with
  | refl => decide
  | @step a ha ih =>
    have t := Nat.mul_le_mul_right a ha
    rw [Nat.pow_succ 2]
    have e : (a+1)^2 = a*a+2*a+1 := by grind
    rw [Nat.pow_two] at ih
    rw [Nat.succ_eq_add_one,e]
    change 4 ≤ a at ha
    omega

theorem close_below {f g : Nat → Rat}
    (h₀ : ∀ e : Rat, 0 < e → ∃ N : Nat, ∀ n ≥ N, f n ≤ g n ∧ g n ≤ f n + e)
    (z : Rat) : (cuts f).belowSup z ↔ (cuts g).belowSup z := by
  constructor
  · rintro ⟨w,zw,h⟩
    obtain ⟨N,f⟩ := h₀ (e:=1) (by decide)
    refine ⟨w,zw,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (D+N)
    exact ⟨n,by omega,Rat.le_trans b (f n (by omega)).1⟩
  · rintro ⟨w,zw,h⟩
    have mid : (w-z)/2 * 2 = w-z := Rat.div_mul_cancel (by decide)
    obtain ⟨N,f⟩ := h₀ (e:=(w-z)/2) (by grind)
    refine ⟨w-(w-z)/2,by grind,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (D+N)
    have u := (f n (by omega)).2
    exact ⟨n,by omega,by grind⟩

theorem close_above {f g : Nat → Rat}
    (h₀ : ∀ e : Rat, 0 < e → ∃ N : Nat, ∀ n ≥ N, f n ≤ g n ∧ g n ≤ f n + e)
    (z : Rat) : (cuts f).aboveInf z ↔ (cuts g).aboveInf z := by
  constructor
  · rintro ⟨w,wz,h⟩
    have mid : (z-w)/2 * 2 = z-w := Rat.div_mul_cancel (by decide)
    obtain ⟨N,f⟩ := h₀ (e:=(z-w)/2) (by grind)
    refine ⟨w+(z-w)/2,by grind,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (D+N)
    have u := (f n (by omega)).2
    exact ⟨n,by omega,by grind⟩
  · rintro ⟨w,wz,h⟩
    obtain ⟨N,f⟩ := h₀ (e:=1) (by decide)
    refine ⟨w,wz,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (D+N)
    exact ⟨n,by omega,Rat.le_trans (f n (by omega)).1 b⟩

theorem close_tests {f g : Nat → Rat}
    (h : ∀ e : Rat, 0 < e → ∃ N : Nat, ∀ n ≥ N, f n ≤ g n ∧ g n ≤ f n + e) :
    cuts f = cuts g := by
  have a : (cuts f).belowSup = (cuts g).belowSup := funext fun z => propext (close_below h z)
  have b : (cuts f).aboveInf = (cuts g).aboveInf := funext fun z => propext (close_above h z)
  change Erdos838.Core.Tests.mk (cuts f).belowSup (cuts f).aboveInf = cuts g
  rw [a,b]

end EH26.Alt
