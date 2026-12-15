module

public import Mathlib
public import ErdosRothschild.Agreement
public import ErdosRothschild.BoxDominance

@[expose] public section

/-!
# Normalising the counting bounds of Proposition 5.3

For part sizes `m : Fin r → ℕ` and small part `L` with `Σ m + L = n = r d + j` (`j < r`), the paper's
`h(m; L) = 2^(Σ_{i<t} mᵢmₜ + L Σ m) (Σ 2^(-mᵢ))^L` and
`h*(m; L) = 2^(Σ_{i<t} mᵢmₜ + L Σ m) (Σ 2^(-mᵢ) - Σ_{i<t} 2^(-mᵢ-mₜ))^L`
are defined literally (rational, integer exponents, no truncated subtraction).
`h / 2^(turanNumber n r) = Optimisation.H r L (m - d)` exactly; the box caller applies
`BoxDominance.box_main`; `h* / 2^(turanNumber n r) → Optimisation.f r j L` along the balanced sizes.
No graph statement and no claim that `h*` or `h` count colourings is made here.
-/

namespace ErdosRothschild.Normalisation

open Finset ErdosRothschild.Optimisation Filter Topology

variable {r : ℕ}

/-- `M = Σ mᵢ`. -/
def M (m : Fin r → ℕ) : ℕ := ∑ i, m i

/-- `E = Σ_{i<t} mᵢ mₜ`. -/
def E (m : Fin r → ℕ) : ℕ := ∑ i, ∑ t, if i < t then m i * m t else 0

/-- `S = Σ 2^(-mᵢ)` (integer exponent). -/
def S (m : Fin r → ℕ) : ℚ := ∑ i, (2 : ℚ) ^ (-(m i : ℤ))

/-- `P = Σ_{i<t} 2^(-mᵢ-mₜ)` (integer exponent). -/
def Pp (m : Fin r → ℕ) : ℚ := ∑ i, ∑ t, if i < t then (2 : ℚ) ^ (-(m i : ℤ) - (m t : ℤ)) else 0

/-- The paper's `h(m; L)` (Proposition 5.3). -/
def h (L : ℕ) (m : Fin r → ℕ) : ℚ := (2 : ℚ) ^ (E m + L * M m) * S m ^ L

/-- The paper's `h*(m; L)` (Proposition 5.3), rational subtraction. -/
def hStar (L : ℕ) (m : Fin r → ℕ) : ℚ := (2 : ℚ) ^ (E m + L * M m) * (S m - Pp m) ^ L

/-- Integer offsets `bᵢ = mᵢ - d`. -/
def offs (d : ℕ) (m : Fin r → ℕ) : Fin r → ℤ := fun i => (m i : ℤ) - d

/-! ## Turán number at `n = r d + j` -/

theorem choose_two_cast (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) = C n := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  rw [two_mul_C]
  have e : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel] at e
    have e' : ((2 * (k + 1).choose 2 : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by rw [e]
    push_cast at e' ⊢
    linarith

/-- Mathlib's Turán edge count (`turanNumber n r`, `n` first) at `n = r d + j`, `j < r`. -/
theorem turan_rd {r j : ℕ} (hj : j < r) (d : ℕ) :
    (SimpleGraph.turanNumber (r * d + j) r : ℤ) = C r * (d : ℤ) ^ 2 + ((r : ℤ) - 1) * d * j + C j := by
  induction d with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero]
    rw [SimpleGraph.turanNumber_eq, Nat.mod_eq_of_lt hj, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
      Nat.zero_add, choose_two_cast]
    ring
  | succ d ih =>
    rw [show r * (d + 1) + j = (r * d + j) + r by ring, SimpleGraph.turanNumber_add]
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    rw [ih, choose_two_cast]
    linear_combination (-(d : ℤ)) * two_mul_C (r : ℤ)

/-! ## The exact bridge -/

theorem M_cast (m : Fin r → ℕ) : ((M m : ℕ) : ℤ) = ∑ i, (m i : ℤ) := by simp [M]

theorem E_cast (m : Fin r → ℕ) : ((E m : ℕ) : ℤ) = P (fun i => (m i : ℤ)) := by
  simp only [E, P]; push_cast; rfl

theorem offs_sum_eq {d : ℕ} (m : Fin r → ℕ) : ∑ i, offs d m i = ∑ i, (m i : ℤ) - r * d := by
  simp [offs, Finset.sum_sub_distrib]

theorem offs_sum {j d L : ℕ} (m : Fin r → ℕ) (hsum : M m + L = r * d + j) :
    ∑ i, offs d m i + (L : ℤ) = (j : ℤ) := by
  have := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast [M_cast] at this
  rw [offs_sum_eq]; linarith

/-- The exponent identity behind (5.1): `E + L M − t_r(n) = L Σb + P(b) − C(j) + d L`. -/
theorem exp_id {j d L : ℕ} (hj : j < r) (m : Fin r → ℕ) (hsum : M m + L = r * d + j) :
    (((E m + L * M m : ℕ) : ℤ) - (SimpleGraph.turanNumber (r * d + j) r : ℤ))
      = (L : ℤ) * ∑ i, offs d m i + P (offs d m) - C j + (d : ℤ) * L := by
  have hM := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast [M_cast] at hM
  have hE := two_mul_P (fun i => (m i : ℤ))
  have hP := two_mul_P (offs d m)
  have hSb := offs_sum_eq (d := d) m
  have hSb2 : ∑ i, offs d m i ^ 2
      = ∑ i, (m i : ℤ) ^ 2 - 2 * d * ∑ i, (m i : ℤ) + r * (d : ℤ) ^ 2 := by
    have : ∀ i, offs d m i ^ 2 = (m i : ℤ) ^ 2 - 2 * d * (m i : ℤ) + (d : ℤ) ^ 2 := fun i => by
      simp only [offs]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have ht := turan_rd hj d
  have hCr := two_mul_C (r : ℤ)
  push_cast [M_cast, E_cast]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  linear_combination hE - hP - 2 * ht
    + (-2 * (L : ℤ) - ∑ i, (m i : ℤ) - ∑ i, offs d m i + (d : ℤ) * r) * hSb + hSb2
    - (d : ℤ) ^ 2 * hCr + (2 * (d : ℤ) * r - 2 * d) * hM

/-- **Exact bridge.** `h(m; L) / 2^(t_r(n)) = Optimisation.H r L (m − d)` for `n = r d + j`, `j < r`, `Σ m + L = n`. -/
theorem bridge {j d L : ℕ} (hj : j < r) (m : Fin r → ℕ) (hsum : M m + L = r * d + j) :
    h L m / 2 ^ SimpleGraph.turanNumber (r * d + j) r = H r L (offs d m) := by
  rw [H_eq_52 (offs d m) (offs_sum m hsum)]
  have hS : ∑ i, (2 : ℚ) ^ (-offs d m i) = (2 : ℚ) ^ (d : ℤ) * S m := by
    unfold S; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [← zpow_add₀ two_ne_zero]; congr 1; simp only [offs]; ring
  have X := exp_id hj m hsum
  rw [hS]
  calc h L m / 2 ^ SimpleGraph.turanNumber (r * d + j) r
      = (2 : ℚ) ^ (((E m + L * M m : ℕ) : ℤ) - (SimpleGraph.turanNumber (r * d + j) r : ℤ)) * S m ^ L := by
        rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]; unfold h; ring
    _ = (2 : ℚ) ^ ((L : ℤ) * ∑ i, offs d m i + P (offs d m) - C j + (d : ℤ) * L) * S m ^ L := by rw [X]
    _ = _ := by
        rw [zpow_add₀ two_ne_zero, zpow_mul, mul_pow]
        simp only [zpow_natCast]
        ring

/-- The quotient/remainder form: `d = n / r`, `j = n % r`. -/
theorem bridge_divmod {n L : ℕ} (hr : 1 ≤ r) (m : Fin r → ℕ) (hsum : M m + L = n) :
    h L m / 2 ^ SimpleGraph.turanNumber n r = H r L (offs (n / r) m) ∧
      ∑ i, offs (n / r) m i + (L : ℤ) = ((n % r : ℕ) : ℤ) := by
  have hn : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  have hs : M m + L = r * (n / r) + n % r := by rw [← hn]; exact hsum
  have hj : n % r < r := Nat.mod_lt n (by omega)
  refine ⟨?_, offs_sum m hs⟩
  have := bridge hj m hs
  rwa [← hn] at this

/-- Box membership from the actual sum, `2 ≤ L ≤ 2r` and spread `≤ 2r`. -/
theorem box_of {j d L : ℕ} (m : Fin r → ℕ) (hsum : M m + L = r * d + j) (hL2 : 2 ≤ L) (hL : L ≤ 2 * r)
    (hsp : ∀ i t, (m i : ℤ) - m t ≤ 2 * r) : BoxDominance.Box r j L (offs d m) := by
  refine ⟨hL2, hL, offs_sum m hsum, fun i t => ?_⟩
  have := hsp i t
  simp only [offs]; linarith

theorem orbit_iff {j d Ls : ℕ} (m : Fin r → ℕ) :
    (∃ σ : Equiv.Perm (Fin r), ∀ i, offs d m i = bal r j Ls (σ i)) ↔
      (∃ σ : Equiv.Perm (Fin r), ∀ i, (m i : ℤ) = d + bal r j Ls (σ i)) := by
  simp only [offs, sub_eq_iff_eq_add, add_comm]

/-- **Caller of `BoxDominance.box_main` in the actual sizes.** For every `d`, every `m` with `Σ m + L = r d + j`,
`2 ≤ L ≤ 2r`, spread `≤ 2r`: normalised dominance, equality exactly on the balanced orbit, and the gap. -/
theorem norm_main {j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    ∃ Ls : ℕ, ∃ γ : ℚ, 2 ≤ Ls ∧ Ls ≤ r ∧ 0 < γ ∧ γ < 1 ∧
      (∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls) ∧
      ∀ (d L : ℕ) (m : Fin r → ℕ), M m + L = r * d + j → 2 ≤ L → L ≤ 2 * r →
        (∀ i t, (m i : ℤ) - m t ≤ 2 * r) →
        h L m / 2 ^ SimpleGraph.turanNumber (r * d + j) r ≤ f r j Ls ∧
        (h L m / 2 ^ SimpleGraph.turanNumber (r * d + j) r = f r j Ls ↔
          L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, (m i : ℤ) = d + bal r j Ls (σ i)) ∧
        (¬ (L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, (m i : ℤ) = d + bal r j Ls (σ i)) →
          h L m / 2 ^ SimpleGraph.turanNumber (r * d + j) r ≤ (1 - γ) * f r j Ls) := by
  obtain ⟨Ls, γ, h2, hle, hγ0, hγ1, hpeak, -, hdom, hiff, hgap⟩ := BoxDominance.box_main hr hj
  refine ⟨Ls, γ, h2, hle, hγ0, hγ1, hpeak, fun d L m hsum hL2 hL hsp => ?_⟩
  have hB := box_of (j := j) (d := d) m hsum hL2 hL hsp
  rw [bridge hj m hsum]
  refine ⟨hdom L _ hB, ?_, fun hn => hgap L _ hB ?_⟩
  · rw [hiff L _ hB, orbit_iff]
  · rwa [orbit_iff]

/-! ## The balanced family and the limit of `h*` -/

/-- Balanced sizes `mᵢ(d) = toNat (d + bal r j L i)`. -/
def mbal (r j L d : ℕ) : Fin r → ℕ := fun i => Int.toNat ((d : ℤ) + bal r j L i)

theorem bal_ge (r j L : ℕ) (i : Fin r) : -1 ≤ bal r j L i := by unfold bal; split_ifs <;> norm_num

theorem bal_le (r j L : ℕ) (i : Fin r) : bal r j L i ≤ 1 := by unfold bal; split_ifs <;> norm_num

theorem mbal_cast {j L d : ℕ} (hd : 1 ≤ d) (i : Fin r) : (mbal r j L d i : ℤ) = d + bal r j L i := by
  have := bal_ge r j L i
  exact Int.toNat_of_nonneg (by omega)

/-- Eventually exact offsets. -/
theorem mbal_offs {j L d : ℕ} (hd : 1 ≤ d) : offs d (mbal r j L d) = bal r j L := by
  funext i; simp only [offs, mbal_cast hd]; ring

/-- Eventually the exact sum `Σ m + L = r d + j`. -/
theorem mbal_sum {j L d : ℕ} (hj : j ≤ r) (hL : L ≤ r) (hd : 1 ≤ d) : M (mbal r j L d) + L = r * d + j := by
  have h1 : ((M (mbal r j L d) + L : ℕ) : ℤ) = ((r * d + j : ℕ) : ℤ) := by
    push_cast [M_cast, mbal_cast hd]
    rw [Finset.sum_add_distrib, BoxDominance.bal_sum hj hL]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact_mod_cast h1

/-- Eventually all large sizes are at least `L`. -/
theorem mbal_large {j L d : ℕ} (hd : L + 1 ≤ d) (i : Fin r) : L ≤ mbal r j L d i := by
  have := mbal_cast (j := j) (L := L) (by omega : 1 ≤ d) i
  have := bal_ge r j L i
  omega

/-- Eventually balanced: spread at most one. -/
theorem mbal_balance {j L d : ℕ} (hd : 1 ≤ d) (i t : Fin r) :
    (mbal r j L d i : ℤ) - mbal r j L d t ≤ 1 := by
  rw [mbal_cast hd, mbal_cast hd]; have := BoxDominance.bal_spread r j L i t; linarith

/-- Closed form of `h* / 2^t` along the balanced family (for `d ≥ 1`). -/
theorem hStar_closed {j L : ℕ} (hj : j < r) (hL : L ≤ r) :
    ∃ c : ℚ, ∀ d : ℕ, 1 ≤ d →
      hStar L (mbal r j L d) / 2 ^ SimpleGraph.turanNumber (r * d + j) r
        = f r j L * (1 - ((1 : ℚ) / 2) ^ d * c) ^ L := by
  set S0 : ℚ := ∑ i, (2 : ℚ) ^ (-bal r j L i)
  set P0 : ℚ := ∑ i, ∑ t, if i < t then (2 : ℚ) ^ (-bal r j L i - bal r j L t) else 0
  have hS0 : 0 < S0 := by
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  refine ⟨P0 / S0, fun d hd => ?_⟩
  set m := mbal r j L d
  set u : ℚ := ((1 : ℚ) / 2) ^ d
  have hu : (2 : ℚ) ^ (-(d : ℤ)) = u := by
    simp only [u, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hS : S m = u * S0 := by
    unfold S; rw [Finset.mul_sum, ← hu]; apply Finset.sum_congr rfl; intro i _
    rw [mbal_cast hd, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hP : Pp m = u ^ 2 * P0 := by
    unfold Pp; rw [Finset.mul_sum, ← hu]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
    split_ifs
    · rw [mbal_cast hd, mbal_cast hd, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; ring
    · simp
  have hst : hStar L m = h L m * (1 - u * (P0 / S0)) ^ L := by
    unfold hStar h
    rw [hS, hP, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [hst, mul_div_right_comm, bridge hj m (mbal_sum hj.le hL hd), mbal_offs hd, H_bal hj.le hL]

/-- **Limit of the lower count.** Along `mᵢ(d) = toNat (d + bal r j L i)`, for fixed `L ≤ r`, `j < r`:
`h*(m(d); L) / 2^(t_r(r d + j)) → f r j L` in `ℝ`. -/
theorem hStar_limit {j L : ℕ} (hj : j < r) (hL : L ≤ r) :
    Tendsto (fun d : ℕ => ((hStar L (mbal r j L d) / 2 ^ SimpleGraph.turanNumber (r * d + j) r : ℚ) : ℝ))
      atTop (𝓝 (f r j L : ℝ)) := by
  obtain ⟨c, hc⟩ := hStar_closed hj hL
  have h1 : Tendsto (fun d : ℕ => ((1 : ℝ) / 2) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun d : ℕ => (f r j L : ℝ) * (1 - ((1 : ℝ) / 2) ^ d * (c : ℝ)) ^ L) atTop
      (𝓝 ((f r j L : ℝ) * (1 - 0 * (c : ℝ)) ^ L)) :=
    ((tendsto_const_nhds.sub (h1.mul_const _)).pow L).const_mul _
  rw [zero_mul, sub_zero, one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [hc d hd]
  push_cast
  ring

/-- The exact `h` along the balanced family is `f` for every `d ≥ 1` (upper count matches). -/
theorem h_bal_exact {j L d : ℕ} (hj : j < r) (hL : L ≤ r) (hd : 1 ≤ d) :
    h L (mbal r j L d) / 2 ^ SimpleGraph.turanNumber (r * d + j) r = f r j L := by
  rw [bridge hj _ (mbal_sum hj.le hL hd), mbal_offs hd, H_bal hj.le hL]

end ErdosRothschild.Normalisation
