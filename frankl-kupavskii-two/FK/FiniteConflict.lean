module
public import FK.FiniteBits
@[expose] public section
namespace FK.Finite

def bias : ℕ := 232422330328730565834024212606338910

theorem bias_dig {i : ℕ} (hi : i < 20) : dig 6 bias i = 30-i := by
  have h : ∀ j : Fin 20, dig 6 bias j = 30-j.val := by decide +kernel
  exact h ⟨i, hi⟩

def clash (P : ℕ → ℕ) (i j l : ℕ) : Bool :=
  ((packed P i + packed P j + packed P l + bias) &&& tile 6 32 5) == 0

variable {n k : ℕ} {P : ℕ → ℕ} {x : ℕ} {mask : ℕ → ℕ → ℕ} {F : Finset ℕ}

theorem clash_sound (h : Context n k P x mask F) (hn : n ≤ 20) (hk : k ≤ 6)
    {i j l : ℕ} (hc : clash P i j l) (hi : i ∈ F) (hj : j ∈ F) (hl : l ∈ F) : False := by
  obtain ⟨t, ht, ht'⟩ := h.conflict i hi j hj l hl
  have small (a : ℕ) (ha : a ∈ F) (q : ℕ) (hq : q ≤ t) :
      dig 6 (packed P a) q ≤ 6 := by
    have b := (h.small a (h.valid a ha) q (hq.trans_lt ht)).trans hk
    simpa [dig, pref, Nat.shiftRight_eq_div_pow] using b
  have e (q : ℕ) (hq : q ≤ t) : dig 6 (packed P i + packed P j) q =
      dig 6 (packed P i) q + dig 6 (packed P j) q := by
    exact dig_add fun r hr => by
      have := small i hi r (hr.trans hq)
      have := small j hj r (hr.trans hq)
      omega
  have e' (q : ℕ) (hq : q ≤ t) : dig 6 (packed P i + packed P j + packed P l) q =
      dig 6 (packed P i) q + dig 6 (packed P j) q + dig 6 (packed P l) q := by
    rw [dig_add, e q hq]
    intro r hr
    rw [e r (hr.trans hq)]
    have := small i hi r (hr.trans hq)
    have := small j hj r (hr.trans hq)
    have := small l hl r (hr.trans hq)
    omega
  have b (q : ℕ) (hq : q ≤ t) := bias_dig (i := q) (by omega)
  have a : ∀ q ≤ t, dig 6 (packed P i + packed P j + packed P l) q + dig 6 bias q < 2^6 := by
    intro q hq
    rw [e' q hq, b q hq]
    have := small i hi q hq
    have := small j hj q hq
    have := small l hl q hq
    omega
  unfold clash at hc
  have z := congrArg (fun v => dig 6 v t) (eq_of_beq hc)
  rw [dig_and, dig_tile (by decide) (by omega), dig_add a, e' t le_rfl, b t le_rfl] at z
  have bit := congrArg (fun v : ℕ => v.testBit 5) z
  simp only [Nat.testBit_and] at bit
  simp [Nat.testBit_eq_decide_div_mod_eq, dig] at bit
  have aa := a t le_rfl
  rw [e' t le_rfl, b t le_rfl] at aa
  simp [dig, pref, Nat.shiftRight_eq_div_pow] at aa ht'
  omega

end FK.Finite
