module

public import Tuza32.OddK5
public import Tuza32.Finite23
public import Tuza32.Finite35
public import Tuza32.Finite47

@[expose] public section

/-!
# Tuza 32, odd orders: assembly

`P(n)`, i.e. `NuLB n g(n)` with `g(n) = ((n-1)^2/4 + 1)/2` (`= Tuza32.Margin.gN n` by `rfl`), for every
odd `n ≥ 5` except `n ≡ 11 (mod 12)` with `n ≥ 59`:
* `n ≡ 1, 3 (mod 6)`: `P_sts` (STS + Theorem A);
* `n ≡ 5 (mod 12)`: `P_k5` (`K_5` + `K_n − K_5` + Theorem A);
* `n = 11`: lean6 `nuLB_eleven`; `n = 23, 35, 47`: lean12 `Tuza32.Finite.nuLB_23/35/47`.
For `n ≡ 11 (mod 12)`, `n ≥ 59`, only Lemma Z's off-balance branch is proved (`k5_branch_11`).
-/

namespace Tuza32.Odd

open Tuza32

theorem P_odd (n : ℕ) (hodd : n % 2 = 1) (h5 : 5 ≤ n) (hZ : n % 12 = 11 → n ≤ 47) :
    NuLB n (((n - 1) ^ 2 / 4 + 1) / 2) := by
  have h6 : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 12 = 5 ∨ n % 12 = 11 := by omega
  rcases h6 with h | h | h | h
  · exact P_sts n (Or.inl h) h5
  · exact P_sts n (Or.inr h) h5
  · exact P_k5 n h
  · have hn := hZ h
    have : n = 11 ∨ n = 23 ∨ n = 35 ∨ n = 47 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact nuLB_eleven
    · exact Tuza32.Finite.nuLB_23
    · exact Tuza32.Finite.nuLB_35
    · exact Tuza32.Finite.nuLB_47

end Tuza32.Odd
