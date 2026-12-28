module

public import FixedProof.Corner.CalcWin

@[expose] public section

/-! Exact recurrences between the widths `s` and `s + 1`, and the function `Rs = (F_s - F_{s+1}) / W_{s+1}`. -/
open Finset
namespace Corner

theorem W_down {r : ℕ} (P : Dat r) {s : ℕ} (hs : s < P.n) (D z : ℝ) :
    P.W s D z * (1 - (D - z) / ((P.n:ℝ) - s)) = P.W (s + 1) D z * (1 - z / (s + 1)) := by
  obtain ⟨N, hN⟩ : ∃ N, P.n - s = N + 1 := ⟨P.n - s - 1, by omega⟩
  have h1 : P.n - (s + 1) = N := by omega
  have h2 : (P.n:ℝ) - s = N + 1 := by
    have : ((P.n - s : ℕ) : ℝ) = (N:ℝ) + 1 := by rw [hN]; push_cast; ring
    rw [← this, Nat.cast_sub hs.le]
  rw [Dat.W, Dat.W, hN, h1, h2, gb_pred s z, gb_pred N (D - z)]; ring

theorem W_up {r : ℕ} (P : Dat r) {s : ℕ} (hs : s < P.n) (D z : ℝ) :
    P.W (s + 1) D z = P.W s D z * (1 - (D - z) / ((P.n:ℝ) - s)) + P.W s D (z - 1) * ((D - (z - 1)) / ((P.n:ℝ) - s)) := by
  obtain ⟨N, hN⟩ : ∃ N, P.n - s = N + 1 := ⟨P.n - s - 1, by omega⟩
  have h1 : P.n - (s + 1) = N := by omega
  have h2 : (P.n:ℝ) - s = N + 1 := by
    have : ((P.n - s : ℕ) : ℝ) = (N:ℝ) + 1 := by rw [hN]; push_cast; ring
    rw [← this, Nat.cast_sub hs.le]
  have h3 := gb_pred' N (D - (z - 1))
  have e : D - (z - 1) - 1 = D - z := by ring
  rw [e] at h3
  have h4 : gb (s + 1) z = gb s z + gb s (z - 1) := by rw [gb_pred s z, gb_pred' s z]; ring
  rw [Dat.W, Dat.W, Dat.W, hN, h1, h2, h4, add_mul]
  nth_rewrite 1 [gb_pred N (D - z)]
  rw [h3]; ring

theorem F_step {r : ℕ} (P : Dat r) {s : ℕ} (hs : s < P.n) (D z : ℝ) :
    P.F (s + 1) D z = P.F s D z - P.W s D z * ((D - z) / ((P.n:ℝ) - s))
      + P.W s D (z - (P.t + 1 : ℕ)) * ((D - (z - (P.t + 1 : ℕ))) / ((P.n:ℝ) - s)) := by
  have h := Finset.sum_range_sub (fun l : ℕ => P.W s D (z - l) * ((D - (z - l)) / ((P.n:ℝ) - s))) (P.t + 1)
  have h2 : ∀ l : ℕ, P.W (s + 1) D (z - l) = P.W s D (z - l) + (P.W s D (z - (l + 1 : ℕ)) * ((D - (z - (l + 1 : ℕ))) / ((P.n:ℝ) - s))
      - P.W s D (z - l) * ((D - (z - l)) / ((P.n:ℝ) - s))) := fun l => by
    have e : z - (l + 1 : ℕ) = z - l - 1 := by push_cast; ring
    rw [W_up P hs, e]; ring
  rw [Dat.F, Finset.sum_congr rfl fun l _ => h2 l, sum_add_distrib, h, Dat.F]
  simp only [Nat.cast_zero, sub_zero]; ring

section
variable (α β D : ℝ)
/-- `ρ z = (1 - α z) b / (1 - b)`, `b = β (D - z)` -/
noncomputable def ro (z : ℝ) : ℝ := (1 - α * z) * (β * (D - z)) / (1 - β * (D - z))
noncomputable def ro1 (z : ℝ) : ℝ := -(α * (β * (D - z)) / (1 - β * (D - z))) - (1 - α * z) * β / (1 - β * (D - z)) ^ 2
noncomputable def ro2 (z : ℝ) : ℝ := 2 * α * β / (1 - β * (D - z)) ^ 2 + 2 * (1 - α * z) * β ^ 2 / (1 - β * (D - z)) ^ 3
end

theorem dro {α β D z : ℝ} (h : 1 - β * (D - z) ≠ 0) : HasDerivAt (ro α β D) (ro1 α β D z) z := by
  have i := hasDerivAt_id z
  have b := (i.const_sub D).const_mul β
  refine (((i.const_mul α).const_sub 1).fun_mul b).fun_div (b.const_sub 1) h |>.congr_deriv ?_
  rw [ro1]; simp only [id]; field_simp; ring

theorem dro1 {α β D z : ℝ} (h : 1 - β * (D - z) ≠ 0) : HasDerivAt (ro1 α β D) (ro2 α β D z) z := by
  have i := hasDerivAt_id z
  have b := (i.const_sub D).const_mul β
  have b1 := b.const_sub 1
  refine ((((b.const_mul α).fun_div b1 h).fun_neg).fun_sub ((((i.const_mul α).const_sub 1).mul_const β).fun_div (b1.fun_pow 2)
    (pow_ne_zero 2 h))).congr_deriv ?_
  rw [ro2]; simp only [id]; field_simp; ring

section
variable (t : ℕ) (W Φ Φ1 : ℝ → ℝ) (α β D : ℝ)
noncomputable def Rs (z : ℝ) : ℝ := ro α β D z - ro α β D (z - (t + 1 : ℕ)) * om W z (t + 1)
noncomputable def Rs1 (z : ℝ) : ℝ := ro1 α β D z - (ro1 α β D (z - (t + 1 : ℕ)) * om W z (t + 1)
  + ro α β D (z - (t + 1 : ℕ)) * (om W z (t + 1) * dl Φ z (t + 1)))
noncomputable def Rs2 (z : ℝ) : ℝ := ro2 α β D z - (ro2 α β D (z - (t + 1 : ℕ)) * om W z (t + 1)
  + 2 * (ro1 α β D (z - (t + 1 : ℕ)) * (om W z (t + 1) * dl Φ z (t + 1)))
  + ro α β D (z - (t + 1 : ℕ)) * (om W z (t + 1) * dl Φ z (t + 1) * dl Φ z (t + 1) + om W z (t + 1) * dl Φ1 z (t + 1)))
end

theorem dRs {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {α β D z : ℝ}
    (hz : z ∈ Set.Ioo (A + t + 1) B) (h1 : 1 - β * (D - z) ≠ 0) (h2 : 1 - β * (D - (z - (t + 1 : ℕ))) ≠ 0) :
    HasDerivAt (Rs t W α β D) (Rs1 t W Φ α β D z) z ∧ HasDerivAt (Rs1 t W Φ α β D) (Rs2 t W Φ Φ1 α β D z) z := by
  have o := S.dom_ hz (le_refl (t + 1))
  have d := S.ddl hz (le_refl (t + 1))
  refine ⟨?_, ?_⟩
  · refine ((dro h1).fun_sub ((Sys.shift (t + 1) (dro h2)).fun_mul o)).congr_deriv ?_
    rw [Rs1]
  · refine ((dro1 h1).fun_sub (((Sys.shift (t + 1) (dro1 h2)).fun_mul o).fun_add
      ((Sys.shift (t + 1) (dro h2)).fun_mul (o.fun_mul d)))).congr_deriv ?_
    rw [Rs2]; ring

theorem Rs_eq {r : ℕ} (P : Dat r) {s : ℕ} (hs : s < P.n) {D z : ℝ} (hW : P.W (s + 1) D z ≠ 0)
    (h1 : 1 - 1 / ((P.n:ℝ) - s) * (D - z) ≠ 0) (h2 : 1 - 1 / ((P.n:ℝ) - s) * (D - (z - (P.t + 1 : ℕ))) ≠ 0) :
    P.F s D z - P.F (s + 1) D z = Rs P.t (P.W (s + 1) D) (1 / ((s + 1 : ℕ) : ℝ)) (1 / ((P.n:ℝ) - s)) D z * P.W (s + 1) D z := by
  have a1 := W_down P hs D z
  have a2 := W_down P hs D (z - (P.t + 1 : ℕ))
  have e : ∀ y : ℝ, (D - y) / ((P.n:ℝ) - s) = 1 / ((P.n:ℝ) - s) * (D - y) := fun y => by ring
  rw [F_step P hs, Rs, om, ro, ro]
  rw [e] at a1 a2 ⊢
  rw [e]
  have e2 : ∀ y : ℝ, y / ((s:ℝ) + 1) = 1 / ((s + 1 : ℕ) : ℝ) * y := fun y => by push_cast; ring
  rw [e2] at a1 a2
  have b1 := eq_div_of_mul_eq h1 a1
  have b2 := eq_div_of_mul_eq h2 a2
  rw [b1, b2]
  clear b1 b2 a1 a2 e e2
  generalize 1 / ((P.n:ℝ) - s) = β at *
  generalize 1 / ((s + 1 : ℕ) : ℝ) = α
  generalize z - (P.t + 1 : ℕ) = z' at *
  generalize P.W (s + 1) D z = x at *
  generalize P.W (s + 1) D z' = y
  generalize P.F s D z = F
  generalize 1 - β * (D - z) = a at *
  generalize 1 - β * (D - z') = b at *
  field_simp; ring

end Corner
