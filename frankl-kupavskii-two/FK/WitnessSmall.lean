module

public import FK.Witness

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k : ℕ} {a b : Fin n} {F : Finset (Finset (Fin n))}

set_option maxHeartbeats 2000000 in
theorem witness_small (hk : 7 ≤ k) (hk' : k ≤ 19) (hn : n = 3*k+1) (hab : a ≠ b)
    (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F) (hd : (dPart F a b).Nonempty)
    (hf : hmSize n k < F.card) :
    (2*k-1).choose (k-1) - 2*(2*k-1 - (if k = 18 then 10 else (k+1)/2)).choose (k-1)
      ≤ (dPart F a b).card := by
  have h := witness_init (by omega) hn hab hu ht hd hf
  have step (d) (hp : 1 ≤ d) (hd' : d ≤ k)
      (tr : (3*k-1).choose (d-1) < (dPart F a b).card) :=
    witness_update (by omega) hn hab hu ht hd hf hp hd'
      (by rw [show n-2=3*k-1 by omega]; exact tr)
  interval_cases k
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h2 := step 2 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h2
    have h3 := step 3 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h3
    have h4 := step 4 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h4
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h2 := step 2 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h2
    have h4 := step 4 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h4
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h3 := step 3 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h3
    have h5 := step 5 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h5
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h3 := step 3 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h3
    have h5 := step 5 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h5
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h4 := step 4 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h4
    have h6 := step 6 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h6
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h4 := step 4 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h4
    have h6 := step 6 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h6
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h5 := step 5 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h5
    have h7 := step 7 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h7
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h5 := step 5 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h5
    have h7 := step 7 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h7
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h6 := step 6 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h6
    have h8 := step 8 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h8
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h6 := step 6 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h6
    have h8 := step 8 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h8
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h7 := step 7 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h7
    have h9 := step 9 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h9
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h7 := step 7 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h7
    have h10 := step 10 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h10
    omega
  · norm_num [Nat.choose_eq_factorial_div_factorial] at h ⊢
    have h8 := step 8 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h8
    have h10 := step 10 (by decide) (by decide) (by norm_num [Nat.choose_eq_factorial_div_factorial]; omega)
    norm_num [Nat.choose_eq_factorial_div_factorial] at h10
    omega

end FK
