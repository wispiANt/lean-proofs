module
public import SignBounds.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Budget
open Finset
variable {n : ℕ}
def e (f : Cube n → ℝ) (i : Fin n) := Tail.avg (fun x => diff i f x ^ 2)
theorem e_nn (f : Cube n → ℝ) (i : Fin n) : 0 ≤ e f i :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem energy2 (B : Mat n) (hn : mass (pos B) = Fintype.card (Cube n)) :
    ∑ i, e (pos B) i ≤ 2 := by
  have h : ∑ i, mass (diff i (pos B)) ≤ 2 * mass (pos B) := energy_upper B
  change ∑ i, mass (diff i (pos B)) / (Fintype.card (Cube n):ℝ) ≤ _
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← hn]
  exact h

theorem overlap_bound (B : Mat n) (hn : mass (pos B) = Fintype.card (Cube n))
    {p m d : ℝ} (hp : 1/8 ≤ p) (hu : p ≤ 2/15)
    (he : p = (wins B).card / (Fintype.card (Cube n) : ℝ))
    (hm : m = Tail.avg (pos B)) (hd : m^2 = (1-d)*p) :
    (∑ i, e (pos B) i * (overlap (wins B) i).card) ≤
        (wins B).card * (9/20-3*d) := by
  let N := (Fintype.card (Cube n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  let f := pos B
  let A := wins B
  let R := 3/4+14/5*(p-1/8)
  let I (i : Fin n) := ((overlap A i).card:ℝ)/N
  have h (i : Fin n) :
      mass (lowPart (diff i f))/N ≤ R * e f i - 4/3 * (e f i * I i) := by
    apply le_trans (div_le_div_of_nonneg_right
      (scaled_proj f A (lose_zero B) i hp hu he) hN.le)
    change (R - 4/3 * I i) * mass (diff i f) / N ≤
      R * (mass (diff i f) / N) - 4/3 * (mass (diff i f) / N * I i)
    exact le_of_eq (by ring)
  have h1 := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 := spectral_gap f (pos_anti B)
  change 4*(mass (pos B)/N - (Tail.avg (pos B))^2) ≤
    (∑ i, e f i) + ∑ i, mass (lowPart (diff i f))/N at h2
  rw [hn, ← hm, hd, show (Fintype.card (Cube n):ℝ)/N = 1 from div_self hN.ne'] at h2
  have hr : 0 ≤ R := by unfold R; linarith
  have h3 : ∑ i, e f i ≤ 2 := energy2 B hn
  have h4 := mul_le_mul_of_nonneg_left h3 hr
  have h5 : (∑ i, e f i * I i) ≤ p*(9/20-3*d) := by
    unfold R at h1 h4
    linarith only [h1,h2,h3,h4,hu]
  unfold I at h5
  rw [he] at h5
  change (∑ i, e f i * ((overlap A i).card / N)) ≤ A.card / N * _ at h5
  simp only [← mul_div_assoc,div_mul_eq_mul_div] at h5
  simp only [div_eq_mul_inv, ← sum_mul] at h5
  exact le_of_mul_le_mul_right h5 (by positivity)

end QuadraticSigns.Budget
