module

public import Alspach.BFMMain
public import Alspach.BFMFam

@[expose] public section

/-!
# BFM, part 9: the base `Γ(1, k, c)` with `c` not a unit

`Γ(1, k, c)` is the circulant `⟨{1, c}⟩_k`. With `β = gcd(k, c) ≥ 2`, `k = β m`, `c = β c₁`,
it is also `Γ(β, m, c')` seen from the generator `c`, where `c' c₁ = 1` in `ZMod m`, by
`(i, j) ↦ i + j c` (`of1`). `c'` is a unit, so part 5's `exists_HD` decomposes `Γ(β, m, c')`;
`swapHD` carries it over. Property P (both colours use a `c`-edge) holds because a colour
without `c`-edges would leave the other colour inside the `β ≥ 2` cycles of `c`.
-/

namespace Alspach
namespace BFM

section One

variable {β m k c1 : ℕ} [NeZero m] [NeZero k] {c : ZMod k} {c' : ZMod m}

def of1 (c : ZMod k) (v : Vx β m) : Vx 1 k :=
  (⟨0, Nat.one_pos⟩, ((v.1.val : ℕ) : ZMod k) + ((v.2.val : ℕ) : ZMod k) * c)

/-- In a decomposition of `Γ(β, m, c')`, `β ≥ 2`, both colours use a first-kind edge. -/
theorem both_A (hβ : 2 ≤ β) (H : HD β m c') (b : Bool) : ∃ v, H.cA v = b := by
  by_contra hno
  push_neg at hno
  have hB : ∀ u, H.cB u = b := by
    intro u
    have d := H.deg u
    have h1 := hno u
    have h2 := hno (Ai u)
    revert d h1 h2
    generalize H.cA u = x1
    generalize H.cA (Ai u) = x2
    generalize H.cB u = x3
    generalize H.cB (Bi c' u) = x4
    revert x1 x2 x3 x4
    cases b <;> decide
  have inv : ∀ u w, Reach c' H.cA H.cB (!b) u w → w.1 = u.1 := by
    intro u w hr
    induction hr with
    | refl => rfl
    | tail _ hs ih =>
      rw [← ih]
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rfl
      · rfl
      · rw [hB] at h; cases b <;> simp at h
      · rw [hB] at h; cases b <;> simp at h
  have := inv (⟨0, by omega⟩, 0) (⟨1, by omega⟩, 0) (H.conn _ _ _)
  simp at this

variable (hk : k = β * m) (hc : c = ((β * c1 : ℕ) : ZMod k)) (hcop : Nat.Coprime c1 m)
  (hc' : c' * (c1 : ZMod m) = 1) (hβ : 2 ≤ β) (hm : 3 ≤ m)
include hk hc

theorem mc_zero : (m : ZMod k) * c = 0 := by
  rw [hc, ← Nat.cast_mul, show m * (β * c1) = k * c1 by rw [hk]; ring, Nat.cast_mul,
    ZMod.natCast_self, zero_mul]

theorem mod_mul_c (p : ℕ) : ((p % m : ℕ) : ZMod k) * c = (p : ZMod k) * c := by
  have e : (p : ZMod k) = ((p % m : ℕ) : ZMod k) + (m : ZMod k) * ((p / m : ℕ) : ZMod k) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  rw [e]
  linear_combination (-((p / m : ℕ) : ZMod k)) * mc_zero hk hc

include hm in
theorem of1_A (v : Vx β m) : of1 c (A v) = B c (of1 c v) := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  rw [B_of_last c (of1 c v) rfl]
  obtain ⟨i, j⟩ := v
  refine vx_ext _ _ rfl ?_
  show ((i.val : ℕ) : ZMod k) + (((j + 1).val : ℕ) : ZMod k) * c =
    ((i.val : ℕ) : ZMod k) + ((j.val : ℕ) : ZMod k) * c + c
  rw [ZMod.val_add, ZMod.val_one, mod_mul_c hk hc]
  push_cast; ring

include hc' in
theorem cval_c : ((c'.val : ℕ) : ZMod k) * c = (β : ZMod k) := by
  have h1 : ((c'.val * c1 : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hc', Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 := Nat.ModEq.mul_left' β h1
  rw [← hk] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  rw [hc]
  push_cast at h3 ⊢
  linear_combination h3

include hc' in
theorem of1_B (v : Vx β m) : of1 c (B c' v) = A (of1 c v) := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  by_cases h : i + 1 < β
  · rw [B_lt' c' i hi h]
    refine vx_ext _ _ rfl ?_
    show ((i + 1 : ℕ) : ZMod k) + ((j.val : ℕ) : ZMod k) * c =
      ((i : ℕ) : ZMod k) + ((j.val : ℕ) : ZMod k) * c + 1
    push_cast; ring
  · rw [B_last' c' i hi (by omega)]
    refine vx_ext _ _ rfl ?_
    show ((0 : ℕ) : ZMod k) + (((j + c').val : ℕ) : ZMod k) * c =
      ((i : ℕ) : ZMod k) + ((j.val : ℕ) : ZMod k) * c + 1
    rw [ZMod.val_add, mod_mul_c hk hc]
    have e1 := cval_c hk hc hc'
    have e2 : ((i + 1 : ℕ) : ZMod k) = (β : ZMod k) := by congr 1; omega
    push_cast at e1 e2 ⊢
    linear_combination e1 - e2

include hcop hβ in
theorem of1_inj : Function.Injective (of1 (β := β) (m := m) c) := by
  rintro ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ h
  have h0 : ((i : ℕ) : ZMod k) + ((j.val : ℕ) : ZMod k) * c =
      ((i' : ℕ) : ZMod k) + ((j'.val : ℕ) : ZMod k) * c := congrArg Prod.snd h
  rw [hc] at h0
  have h' : ((i + β * (j.val * c1) : ℕ) : ZMod k) = ((i' + β * (j'.val * c1) : ℕ) : ZMod k) := by
    push_cast at h0 ⊢; linear_combination h0
  rw [ZMod.natCast_eq_natCast_iff, hk] at h'
  have hmodβ : i + β * (j.val * c1) ≡ i' + β * (j'.val * c1) [MOD β] :=
    Nat.ModEq.of_mul_right m h'
  have hii : i = i' := by
    unfold Nat.ModEq at hmodβ
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hi'] at hmodβ
  subst hii
  have hj : β * (j.val * c1) ≡ β * (j'.val * c1) [MOD β * m] := Nat.ModEq.add_left_cancel' _ h'
  have hj2 : j.val * c1 ≡ j'.val * c1 [MOD m] := Nat.ModEq.mul_left_cancel' (by omega) hj
  have hj3 : j.val ≡ j'.val [MOD m] :=
    Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) hj2
  have hj4 : j.val = j'.val := by
    unfold Nat.ModEq at hj3
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt j), Nat.mod_eq_of_lt (ZMod.val_lt j')] at hj3
  rw [ZMod.val_injective m hj4]

include hcop hβ in
theorem of1_bij : Function.Bijective (of1 (β := β) (m := m) c) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨of1_inj hk hc hcop hβ, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card,
    ZMod.card, hk, one_mul]

end One

/-- `Γ(1, k, c)` with `c` not a unit, `c ≠ 0`, `2c ≠ 0`: a Hamilton decomposition with property P. -/
theorem base1nu (k : ℕ) [NeZero k] (c : ZMod k) (hu : ¬ IsUnit c) (hc0 : c ≠ 0)
    (h2c : 2 * c ≠ 0) : Nonempty (HD 1 k c) := by
  obtain ⟨β, hβdef⟩ : ∃ β, β = Nat.gcd k c.val := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := NeZero.ne k
  have hβpos : 0 < β := by rw [hβdef]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨m, hkm⟩ : β ∣ k := by rw [hβdef]; exact Nat.gcd_dvd_left _ _
  obtain ⟨c1, hc1⟩ : β ∣ c.val := by rw [hβdef]; exact Nat.gcd_dvd_right _ _
  have hcc : c = ((β * c1 : ℕ) : ZMod k) := by rw [← hc1, ZMod.natCast_zmod_val]
  have hcv0 : c.val ≠ 0 := fun h => hc0 ((ZMod.val_eq_zero c).1 h)
  have hcvk : c.val < k := ZMod.val_lt c
  have hβ1 : β ≠ 1 := by
    intro h1
    apply hu
    have hcop : Nat.Coprime c.val k := by
      rw [Nat.Coprime, Nat.gcd_comm, ← hβdef, h1]
    have := (ZMod.isUnit_iff_coprime c.val k).2 hcop
    rwa [ZMod.natCast_zmod_val] at this
  have hcop : Nat.Coprime c1 m := by
    have h := Nat.coprime_div_gcd_div_gcd (m := k) (n := c.val) (by rw [← hβdef]; exact hβpos)
    have e1 : k / β = m := by rw [hkm, Nat.mul_div_cancel_left _ hβpos]
    have e2 : c.val / β = c1 := by rw [hc1, Nat.mul_div_cancel_left _ hβpos]
    rw [← hβdef, e1, e2] at h
    exact h.symm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hkm; omega
  have hc1m : c1 < m := by
    by_contra h
    have : β * m ≤ β * c1 := Nat.mul_le_mul_left β (by omega)
    omega
  have hm3 : 3 ≤ m := by
    by_contra h
    have hc10 : c1 ≠ 0 := by rintro rfl; rw [mul_zero] at hc1; exact hcv0 hc1
    have hm2 : m = 2 := by omega
    have hc11 : c1 = 1 := by omega
    apply h2c
    rw [hcc, hc11, ← Nat.cast_ofNat, ← Nat.cast_mul]
    have : 2 * (β * 1) = k := by rw [hkm, hm2]; ring
    rw [this, ZMod.natCast_self]
  haveI : NeZero m := ⟨hm0⟩
  set c' : ZMod m := (c1 : ZMod m)⁻¹ with hc'def
  have hc' : c' * (c1 : ZMod m) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one c1 hcop
  have hcu : IsUnit c' := isUnit_iff_exists_inv.2 ⟨_, hc'⟩
  obtain ⟨H⟩ := exists_HD m hm3 c' hcu β hβpos (fun h => absurd h hβ1)
  have hbij := of1_bij (c := c) hkm hcc hcop (by omega)
  let e := Equiv.ofBijective _ hbij
  refine ⟨swapHD H (of1 c) e.symm (fun v => e.symm_apply_apply v) (fun w => e.apply_symm_apply w)
    (of1_A hkm hcc hm3) (of1_B hkm hcc hc') ?_⟩
  intro b
  obtain ⟨v, hv⟩ := both_A (by omega) H b
  exact ⟨v, rfl, hv⟩

end BFM
end Alspach
