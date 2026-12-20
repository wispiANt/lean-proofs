module
public import Multipartite.Integers
public import Mathlib.Data.Nat.Prime.Infinite
@[expose] public section
namespace Gap.Construction
open Real

theorem select (ε : ℝ) (hε : 0 < ε) :
    ∃ d D Q T : ℕ, 100 ≤ d ∧ 0 < D ∧ Q.Prime ∧ T.Prime ∧ 2*Q ≤ T ∧ 10*d ≤ T ∧
    let e := (d:ℝ)⁻¹
    let C := 10*(d:ℝ)
    let v := 64*C/e
    30*e ≤ ε ∧ 4*exp v ≤ D ∧ 1 ≤ e*Q ∧ exp v ≤ ((Q-1:ℕ):ℝ) ∧
      32*C*D ≤ e^3*Q ∧ (10:ℝ)+((4*(Q*Q) : ℕ):ℝ) ≤ e^2*T/8 ∧ 256 ≤ e^6*T := by
  let d := 100 + ⌈30 / ε⌉₊
  have hd : 100 ≤ d := Nat.le_add_right _ _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let e := (d:ℝ)⁻¹
  have he : 0 < e := inv_pos.mpr hd'
  let C := 10*(d:ℝ)
  let v := 64*C/e
  let D := 1 + ⌈4*exp v⌉₊
  let q := ⌈32*C*D/e^3⌉₊
  obtain ⟨Q,hQ,pQ⟩ := Nat.exists_infinite_primes (d + ⌈exp v⌉₊ + 1 + q)
  let t := ⌈((10:ℝ)+((4*(Q*Q) : ℕ):ℝ))*8/e^2⌉₊
  let u := ⌈256/e^6⌉₊
  obtain ⟨T,hT,pT⟩ := Nat.exists_infinite_primes (2*Q + 10*d + t + u)
  refine ⟨d,D,Q,T,hd,Nat.add_pos_left one_pos _,pQ,pT,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hd', ← div_le_iff₀' hε]
    exact Nat.ceil_le.mp (Nat.le_add_left _ _)
  · exact Nat.ceil_le.mp (Nat.le_add_left _ _)
  · rw [inv_mul_eq_div, le_div_iff₀ hd', one_mul]
    exact_mod_cast (show d ≤ Q by omega)
  · exact Nat.ceil_le.mp (show ⌈exp v⌉₊ ≤ Q - 1 by omega)
  · exact (div_le_iff₀' (pow_pos he 3)).mp (Nat.ceil_le.mp (show q ≤ Q by omega))
  · exact (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
      ((div_le_iff₀' (pow_pos he 2)).mp (Nat.ceil_le.mp (show t ≤ T by omega)))
  · exact (div_le_iff₀' (pow_pos he 6)).mp (Nat.ceil_le.mp (show u ≤ T by omega))
end Gap.Construction
