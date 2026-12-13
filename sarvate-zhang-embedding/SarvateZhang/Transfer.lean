module

public import SarvateZhang.HoleFive

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Local fills for every large order from one base

A local fill at order `n₁` (hole `w = n₁ + s`, odd) gives a local fill at every order
`n ≡ n₁ (mod 6)` with `2*n₁ + s + 1 ≤ n`, at the same index `k` and quota: put the base fill in
the hole of a one-hole 3-GDD `1^t w^1` with `t = n - n₁ ≡ 0 (mod 6)` (`SarvateZhang.oneHoleTransfer_odd`;
holes `w ≡ 1, 3` come from `SarvateZhang.singletonHoleGDD_exists`, holes `w ≡ 5` from the cyclic
hole construction). With base
fills at every `n₀ + 6*j` up to `2*n₀ + s`, this covers every `n ≥ n₀`, `n ≡ n₀ (mod 6)`.
-/

@[expose] public section

namespace SarvateZhang

/-- One step: a base fill at `n₁` with `n₁ + s` odd transfers to every `n ≡ n₁ (mod 6)`
with `2*n₁ + s + 1 ≤ n`, at any index `k` and quota. -/
theorem transfer_of_base {n n₁ s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {A : Blocks (Fin n₁ ⊕ Fin s)} (hA : IsLocalFill k quota A)
    (hodd : (n₁ + s) % 2 = 1) (hmod : n % 6 = n₁ % 6) (hn : 2*n₁ + s + 1 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B := by
  refine oneHoleTransfer_odd (t := n - n₁) hA (by omega) ?_ (by omega)
  have ht : (n - n₁) % 6 = 0 := by omega
  rcases (by omega : (n₁+s) % 6 = 1 ∨ (n₁+s) % 6 = 3 ∨ (n₁+s) % 6 = 5) with h | h | h
  · exact Or.inl ⟨Or.inl h, Or.inl (by omega)⟩
  · exact Or.inl ⟨Or.inr h, Or.inr (by omega)⟩
  · exact Or.inr ⟨h, ht⟩

/-- If `n₀ + s` is odd, base fills at every order `n₁ ≡ n₀ (mod 6)` with `n₀ ≤ n₁ ≤ 2*n₀ + s` give a fill at
every order `n ≡ n₀ (mod 6)`, `n₀ ≤ n` (the large ones from the base `n₀`, hole `n₀ + s`). -/
theorem transfer_of_bases {n₀ s k : ℕ} {quota : Fin s → Fin s → ℕ}
    (hodd : (n₀ + s) % 2 = 1)
    (hbase : ∀ n₁, n₀ ≤ n₁ → n₁ % 6 = n₀ % 6 → n₁ ≤ 2*n₀ + s →
      ∃ A : Blocks (Fin n₁ ⊕ Fin s), IsLocalFill k quota A) :
    ∀ n, n₀ ≤ n → n % 6 = n₀ % 6 → ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B := by
  intro n hn hmod
  by_cases hsmall : n ≤ 2*n₀ + s
  · exact hbase n hn hmod hsmall
  · obtain ⟨A, hA⟩ := hbase n₀ le_rfl rfl (by omega)
    exact transfer_of_base hA hodd hmod (by omega)

/-- If `n₀ + s` is odd, base fills at every order `n₀ + 6*j` for every `j` with `n₀ + 6*j ≤ 2*n₀ + s`
give a fill at every `n ≥ n₀`, `n ≡ n₀ (mod 6)`. -/
theorem transfer_of_bases_six {n₀ s k : ℕ} {quota : Fin s → Fin s → ℕ}
    (hodd : (n₀ + s) % 2 = 1)
    (hbase : ∀ j, n₀ + 6*j ≤ 2*n₀ + s →
      ∃ A : Blocks (Fin (n₀ + 6*j) ⊕ Fin s), IsLocalFill k quota A) :
    ∀ n, n₀ ≤ n → n % 6 = n₀ % 6 → ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B :=
  transfer_of_bases hodd fun n₁ h₁ hm hle => by
    obtain ⟨j, rfl⟩ : ∃ j, n₁ = n₀ + 6*j := ⟨(n₁ - n₀) / 6, by omega⟩
    exact hbase j hle

#print axioms transfer_of_base
#print axioms transfer_of_bases
#print axioms transfer_of_bases_six

end SarvateZhang
