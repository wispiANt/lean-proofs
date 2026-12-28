module

public import FixedProof.ResidualLayers
public import FixedProof.ResidualCharge
public import FixedProof.ResidualRankWeights
public import FixedProof.Locate.Master
public import FixedProof.ModifiedTest
public import FixedProof.Greedy.Point
public import FixedProof.Scores.Greedy

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

private theorem defect_eq_charge {n : ℕ} (F : Finset (Finset (Fin n)))
    (a : Fin n → ℝ) (X : Finset (Fin n)) :
    Locate.famD F a X =
      if ¬ (X ∈ F ↔ 0 ≤ lin a X) then min |lin a X| 1 else 0 := by
  unfold Locate.famD Locate.half ind
  by_cases hf : X ∈ F <;> by_cases ha : 0 ≤ lin a X <;> simp [hf, ha]

set_option maxHeartbeats 1000000 in
/-- The deterministic R62 charge on a good chain. Every crossed rank
beyond the score-variation margin contributes a portion of the
original family's weighted defect. -/
theorem score_clip_residual_charge {r n m t u d K L : ℕ} {h η δ D Δ ℓ U : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    (small : h * √(m : ℝ) ≤ 1)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r))
    (cubic : (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    {c a : Fin n → ℝ}
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hΔ : 0 < Δ) (hℓ : 0 ≤ ℓ) (hU : 0 ≤ U)
    (scale : 1 / 2 ≤ Δ * √(m : ℝ))
    (expRate : lam r n m + (4 * (r : ℝ) + 500 * r ^ 2) ≤ δ)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
    let B := (r - 1) * L
    let P := √(m : ℝ)
    let T := (Test.scoreClip r m d K L D c F cut.shifted cross).cut σ
    let Z := lin c (chain m d σ K)
    let Y := Z / P
    let w := Curved.weight (lam r n m) Y * Real.exp (-δ * |Y|)
    let γ := (1 / 4) * weight n d m K *
      Real.exp (-(500 * (r : ℝ) ^ 2 + lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)))
    (-(B : ℝ) ≤ Z) → Z ≤ L → |(T : ℝ) - Z| ≤ P →
    (∀ j ∈ Ioc (-(B : ℤ)) (L : ℤ),
      |(j : ℝ) - Z| ≤ P →
      |lin c (chain m d σ (rank K j)) - Z| ≤ U ∧
        lin a (chain m d σ (rank K j)) / Δ =
          lin c (chain m d σ (rank K j)) - (j : ℝ) + ℓ) →
    w * |(T : ℝ) - Z| ^ 2 ≤ w * (16 + 4 * (2 * (U + ℓ + 1)) ^ 2) +
      8 * (P / γ) * (∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ),
        weight n d m (rank K j) * Locate.famD F a (chain m d σ (rank K j))) := by
  intro B P T Z Y w γ hZlo hZhi close hlocal
  let E := Ioc (-(B : ℤ)) (L : ℤ)
  let f := Test.scoreClip r m d K L D c F cut.shifted cross
  let ρ := 2 * (U + ℓ + 1)
  let C := 500 * (r : ℝ) ^ 2
  let C' := 4 * (r : ℝ) + C
  let lam₀ := lam r n m
  let g (j : ℤ) := weight n d m (rank K j) * Locate.famD F a (chain m d σ (rank K j))
  let levels := (Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter (fun j : ℤ => ρ ≤ |(j : ℝ) - Z|)
  have P0 : 0 < P := cut.P0
  have w0 : 0 ≤ w := by dsimp [w, Curved.weight]; positivity
  have γ0 : 0 < γ := by dsimp [γ]; have := cut.W0; positivity
  have g0 (j : ℤ) : 0 ≤ g j := by
    dsimp [g, Locate.famD]
    exact mul_nonneg (weight_nonneg _ _ _ _) (mul_nonneg (abs_nonneg _)
      (le_min (abs_nonneg _) zero_le_one))
  have sub : levels ⊆ E := by
    intro j hj
    have hj := mem_Ioc.mp (mem_filter.mp hj).1
    have t0 : -(B : ℤ) ≤ T := by unfold T Test.cut; omega
    have t1 : T ≤ L := by
      have h := Last.cut_le (fun j => f.acc j (chain m d σ (rank K j)))
        (lo := -(B : ℤ)) (hi := L) (by omega)
      exact h
    have z0 : -(B : ℤ) ≤ ⌊Z⌋ := Int.le_floor.mpr (by exact_mod_cast hZlo)
    have z1 : ⌊Z⌋ ≤ (L : ℤ) := (Int.floor_mono hZhi).trans_eq (Int.floor_natCast L)
    exact mem_Ioc.mpr ⟨(le_min t0 z0).trans_lt hj.1, hj.2.trans (max_le t1 z1)⟩
  have charge (j : ℤ) (hj : j ∈ levels) : γ * w * |(j : ℝ) - Z| ≤ P * g j := by
    have ⟨hij, far⟩ := mem_filter.mp hj
    have ⟨lo, hi⟩ := mem_Ioc.mp hij
    have ineq : |(j : ℝ) - Z| ≤ |(T : ℝ) - Z| := by
      rw [abs_le]
      by_cases zj : j ≤ ⌊Z⌋
      · have tz : T < j := by omega
        have t' : (T : ℝ) ≤ j := by exact_mod_cast tz.le
        have j' : (j : ℝ) ≤ Z := Int.le_floor.mp zj
        exact ⟨by linarith only [neg_abs_le ((T : ℝ) - Z), t'],
          by linarith only [abs_nonneg ((T : ℝ) - Z), j']⟩
      · have tj : j ≤ T := by omega
        have t' : (j : ℝ) ≤ T := by exact_mod_cast tj
        have j' : Z < (j : ℝ) := (Int.floor_lt.mp (lt_of_not_ge zj))
        exact ⟨by linarith only [abs_nonneg ((T : ℝ) - Z), j'],
          by linarith only [le_abs_self ((T : ℝ) - Z), t']⟩
    have near := ineq.trans close
    have hE := sub hj
    obtain ⟨var, offset⟩ := hlocal j hE near
    have cutTest := f.le_cut frame hσ (l := j) (mem_Ioc.mp hE).1 (mem_Ioc.mp hE).2
    have crossed : ¬ (Curved.accept ((r : ℝ) - 1) D
        ((j : ℝ) - lin c (chain m d σ (rank K j))) (chain m d σ (rank K j) ∈ F) ↔ (j : ℝ) ≤ Z) := by
      intro eq
      have h := cutTest.trans eq
      change j ≤ T ↔ (j : ℝ) ≤ Z at h
      rw [← Int.le_floor] at h
      omega
    have b0 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith only [cut.r3]
    have localDef := Curved.r62_crossed_charge (c₀ := 1 / 2) b0 hD hℓ hU hΔ P0 scale
      offset var far near crossed
    change min (1 / 2 / 2) 1 * (|(j : ℝ) - Z| / P) ≤ _ at localDef
    have localDef' : |(j : ℝ) - Z| / (4 * P) ≤ Locate.famD F a (chain m d σ (rank K j)) := by
      rw [defect_eq_charge F a (chain m d σ (rank K j))]
      have e : |(j : ℝ) - Z| / (4 * P) = min (1 / 2 / 2) 1 * (|(j : ℝ) - Z| / P) := by
        norm_num
        ring
      rw [e]
      convert localDef using 1
      split_ifs <;> rfl
    have rankBound := cut.long_rank_gaussian_lower small fit cubic frame j hE
    have unitShift : |(j : ℝ) / P - Y| ≤ 1 := by
      change |(j : ℝ) / P - Z / P| ≤ 1
      rw [← sub_div, abs_div, abs_of_pos P0, div_le_one P0]
      exact near
    have rb : (weight n d m K * Real.exp (-C)) * Curved.weight lam₀ ((j : ℝ) / P) *
        Real.exp (-C' * |(j : ℝ) / P|) ≤ weight n d m (rank K j) := by
      simpa only [mul_assoc] using rankBound
    have W := Curved.r62_weight (lam := lam₀) (c := weight n d m K * Real.exp (-C)) (B := C')
      cut.lam_pos.le (by have := cut.W0; positivity) (by dsimp [C', C]; positivity) expRate
      unitShift rb
    have W' : 4 * γ * w ≤ weight n d m (rank K j) := by
      dsimp only [γ, w, C, C', lam₀] at W ⊢
      have eq : 4 * (1 / 4 * weight n d m K *
          Real.exp (-(500 * (r : ℝ) ^ 2 + lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)))) =
          weight n d m K * Real.exp (-(500 * (r : ℝ) ^ 2)) *
            Real.exp (-(lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2))) := by
        simp only [mul_assoc]
        rw [← Real.exp_add]
        have ex : -(500 * (r : ℝ) ^ 2 + lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)) =
            -(500 * (r : ℝ) ^ 2) + -(lam r n m / 2 + (4 * (r : ℝ) + 500 * r ^ 2)) := by ring
        rw [ex]
        ring
      rw [eq]
      simpa only [mul_assoc] using W
    have hcharge := mul_le_mul W' localDef' (by positivity : 0 ≤ |(j : ℝ) - Z| / (4 * P))
      (weight_nonneg _ _ _ _)
    dsimp only [g]
    calc
      _ = P * ((4 * γ * w) * (|(j : ℝ) - Z| / (4 * P))) := by
        field_simp [P0.ne'] <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ P0.le
        exact hcharge
  have bound := Curved.weighted_residual_of_layer_charge T Z ρ P γ w γ0 w0 g charge
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => g0 j))
    (mul_nonneg (by norm_num) (div_nonneg P0.le γ0.le))))

end Last
