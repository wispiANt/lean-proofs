module

public import Joined.LastStretch.Removal
public import Joined.PartitionProductDeviation

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

/-- The missing-density mean after deleting a row through a specified
label. Both coordinates of the deletion are uniform on their slices. -/
theorem partition_product_mean_through {V W : Finset ℕ} {h k l x : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 2 ≤ h) (hk : 0 < k)
    (hx : x ∈ V) (F : Finset ℕ → Finset ℕ → ℝ) :
    let b := avg V k (fun A => avg W l (F A))
    let Δ := avg (V.erase x) (k-1) (fun A => avg W l (F (insert x A)))
    avg (V.erase x) (k-1) (fun P => avg W l (fun Q =>
      avg (V \ insert x P) k (fun A => avg (W \ Q) l (F A)))) =
      b - (Δ-b)/((h : ℝ)-1) := by
  let b := avg V k (fun A => avg W l (F A))
  let Δ := avg (V.erase x) (k-1) (fun A => avg W l (F (insert x A)))
  let m := avg (V.erase x) k (fun A => avg W l (F A))
  have hV₀ : k ≤ V.card := by rw [hV]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hV₁ : k + (k-1) ≤ (V.erase x).card := by
    have hm := Nat.mul_le_mul_right k hh
    rw [card_erase_of_mem hx,hV]
    omega
  have hW₁ : l+l ≤ W.card := by rw [hW]; nlinarith
  have hcast : (V.card : ℝ) = h*k := by exact_mod_cast hV
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsplit : b = Δ/h + (1-1/(h : ℝ))*m := by
    have H := avg_split (a := k-1) hx (by omega : k-1+1 ≤ V.card)
      (fun A => avg W l (F A))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hcast] at H
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel,
      show (k:ℝ) / (h*k) = 1/h by field_simp] at H
    change b = _ at H
    simpa only [Δ, m, div_eq_mul_inv, one_mul, mul_one, mul_comm] using H
  change _ = b - (Δ-b)/((h : ℝ)-1)
  have hm' : avg (V.erase x) (k-1) (fun P => avg W l (fun Q =>
      avg (V \ insert x P) k (fun A => avg (W \ Q) l (F A)))) = m := by
    have he (P : Finset ℕ) (hP : P ⊆ V.erase x) (_ : P.card = k-1) :
        avg W l (fun Q => avg (V \ insert x P) k (fun A => avg (W \ Q) l (F A))) =
          avg ((V.erase x) \ P) k (fun A => avg W l (F A)) := by
      have heq : V \ insert x P = (V.erase x) \ P := by
        ext z
        simp [and_assoc, and_left_comm, not_or]
      rw [heq, partition_average_commute W _ l k]
      exact avg_congr fun A _ _ => avg_disj hW₁ (F A)
    rw [avg_congr he]
    exact avg_disj hV₁ _
  rw [hm']
  have hh₀ : (h : ℝ) ≠ 0 := by positivity
  have hhm : (h : ℝ) - 1 ≠ 0 := by linarith
  field_simp at hsplit ⊢
  linarith only [hsplit]

end WindowCompare
