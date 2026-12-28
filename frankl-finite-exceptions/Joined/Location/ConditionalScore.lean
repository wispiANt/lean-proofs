module

public import Joined.Location.ExchangeConditioning

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

noncomputable section

/-- Centering the coefficients after the two exchanged labels are fixed. -/
def exchangeCoefficients (M : Finset α) (c : α → ℝ) (x y : α) (z : α) : ℝ :=
  c z + (c x+c y) / ((M.card : ℝ)-2)

theorem exchange_complement_card (M : Finset α) {x y : α} (hx : x ∈ M)
    (hy : y ∈ M) (hxy : x ≠ y) : ((M.erase x).erase y).card = M.card-2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩), card_erase_of_mem hx]
  omega

private theorem exchange_complement_sum (M : Finset α) (c : α → ℝ) {x y : α} (hx : x ∈ M)
    (hy : y ∈ M) (hxy : x ≠ y) :
    (∑ z ∈ (M.erase x).erase y, c z) = (∑ z ∈ M, c z)-c x-c y := by
  rw [sum_erase_eq_sub (mem_erase.mpr ⟨hxy.symm,hy⟩), sum_erase_eq_sub hx]

theorem exchange_coefficients_centered (M : Finset α) (c : α → ℝ) (hc : ∑ z ∈ M, c z = 0)
    (hM : 2 < M.card) {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    ∑ z ∈ (M.erase x).erase y, exchangeCoefficients M c x y z = 0 := by
  have hN : (2 : ℝ) < M.card := by exact_mod_cast hM
  unfold exchangeCoefficients
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, exchange_complement_card M hx hy hxy,
    exchange_complement_sum M c hx hy hxy, hc, Nat.cast_sub hM.le]
  field_simp
  ring

theorem exchange_coefficients_energy (M : Finset α) (c : α → ℝ) (hc : ∑ z ∈ M, c z = 0)
    (hM : 2 < M.card) {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    (∑ z ∈ (M.erase x).erase y, (exchangeCoefficients M c x y z)^2) =
      (∑ z ∈ M, c z^2)-(c x)^2-(c y)^2-(c x+c y)^2/((M.card : ℝ)-2) := by
  let D := (M.card : ℝ)-2
  let A := (c x+c y)/D
  let I := (M.erase x).erase y
  have hN : (2 : ℝ) < M.card := by exact_mod_cast hM
  have hI : (I.card : ℝ) = D := by
    dsimp [I,D]
    rw [exchange_complement_card M hx hy hxy, Nat.cast_sub hM.le]
    norm_num
  have hsum : ∑ z ∈ I, c z = -(c x+c y) := by
    dsimp only [I]
    rw [exchange_complement_sum M c hx hy hxy, hc]
    ring
  have hsquares : (∑ z ∈ I, c z^2) = (∑ z ∈ M, c z^2)-c x^2-c y^2 :=
    exchange_complement_sum M (fun z => c z^2) hx hy hxy
  change (∑ z ∈ I, (c z+A)^2) = _
  calc
    _ = ∑ z ∈ I, (c z^2+(2*A)*c z+A^2) := sum_congr rfl fun _ _ => by ring
    _ = (∑ z ∈ I, c z^2)+(2*A)*(∑ z ∈ I, c z)+D*A^2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hI]
    _ = _ := by
      rw [hsum,hsquares]
      change _ = (∑ z ∈ M, c z^2)-c x^2-c y^2-(c x+c y)^2/D
      have hD : D ≠ 0 := (sub_pos.mpr hN).ne'
      dsimp only [A]
      field_simp
      ring

theorem exchange_conditioned_score (M : Finset α) (c : α → ℝ) {x y : α}
    {Z : Finset α} (hZ : Z ⊆ (M.erase x).erase y) :
    (∑ z ∈ insert x Z, c z) = (∑ z ∈ Z, exchangeCoefficients M c x y z) +
      (c x - Z.card * ((c x+c y)/((M.card : ℝ)-2))) := by
  have hx : x ∉ Z := fun h => (mem_erase.mp (mem_of_mem_erase (hZ h))).1 rfl
  rw [sum_insert hx]
  simp only [exchangeCoefficients, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

end
end Location
