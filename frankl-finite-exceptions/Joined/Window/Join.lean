module

public import Joined.Window.FranklBridge

@[expose] public section

open Finset

namespace Window

theorem fixed_r_conclusion (hCorner : Stmt_Corner) (hCube : Stmt_Cube50)
    (r : ℕ) (hr : 3 ≤ r) :
    ∃ T : ℕ, ∀ t k n : ℕ, T ≤ t → 1 ≤ t → t ≤ k →
      r * k ≤ (r - 1) * n → FranklConclusion r t k n := by
  obtain ⟨C, hC, hc⟩ := hCorner r hr
  obtain ⟨T, hc'⟩ := hCube r hr C hC
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨max T N, fun t k n ht ht₀ htk hk => ?_⟩
  rcases le_or_gt (C * n * Real.log t) (fixedRScale r t k n) with h | h
  · exact hc (hN.le.trans (by exact_mod_cast (le_max_right T N).trans ht)) htk hk h
  · exact hc' ((le_max_left T N).trans ht) ht₀ htk hk h

theorem large_r_conclusion (hW : Stmt_W) (hA : Stmt_TheoremA)
    (hStar : Stmt_StarProduct) (hShift : Stmt_ConjectureOfShifted) :
    ∃ R : ℕ, ∀ r t k n : ℕ, 3 ≤ r → 1 ≤ t → R ≤ r → t ≤ k →
      r * k ≤ (r - 1) * n → FranklConclusion r t k n := by
  obtain ⟨R, η, hη, hW⟩ := hW
  let σ := η / (1 + η)
  have hPos : 0 < 1 + η := by linarith
  have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hη hPos, (div_lt_iff₀ hPos).2 (by linarith)⟩
  obtain ⟨C, hA⟩ := hA σ hσ
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨max R N, fun r t k n hr ht hR htk hk => ?_⟩
  by_cases hrs : 100 * t ≤ r
  · exact star_conclusion hStar ht hrs htk hk
  have hback : r ≤ 100 * t := by omega
  let a : Parameters := ⟨r, t, n, n - k⟩
  have hkn := k_le_n (by omega : 0 < r) hk
  have huN := excess_nonnegative (by omega : 0 < r) hk
  have hu : 0 ≤ a.u := by
    change 0 ≤ (r : ℤ) * (n - k : ℕ) - n
    exact sub_nonneg.mpr (by exact_mod_cast huN)
  have hC : C ≤ (r : ℝ) := hN.le.trans (by exact_mod_cast (le_max_right R N).trans hR)
  by_cases hθ : a.θ ≤ η
  · apply hShift hr ht htk hk
    intro hRange G hG hShifted hSize
    have hv : a.Valid := by
      change 3 ≤ r ∧ 1 ≤ t ∧ t + (n - k) ≤ n
      omega
    have hn : 2 * a.d + a.r - 3 < a.N₀ := by
      change 2 * (n - k) + r - 3 < n - t
      omega
    have hbg := hW a (complements G) hv ((le_max_left R N).trans hR) hback hu hn hθ
      (shifted_complements hShifted) (admissible_complements rfl hG)
      (block_bound_of_best hkn rfl (by change 0 < r; omega) hSize)
    exact frankl_of_complement_block hkn rfl hbg
  · apply hA hC hback htk hk
    by_cases hnt : n = t
    · rw [hnt, Nat.sub_self, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ.2.le) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hntN : 0 < n - t := by omega
    have hntR : (0 : ℝ) < (n - t : ℕ) := by exact_mod_cast hntN
    have hθ' : η < ((t : ℝ) + ((r : ℝ) * (n - k : ℕ) - n)) / (n - t : ℕ) := by
      change ¬ ((t : ℝ) + ((r : ℤ) * (n - k : ℕ) - n : ℤ)) / (n - t : ℕ) ≤ η at hθ
      push_cast at hθ
      exact lt_of_not_ge hθ
    have hsimp : (1 - σ) = 1 / (1 + η) := by
      dsimp [σ]
      field_simp
      ring
    rw [hsimp]
    have hraw := (lt_div_iff₀ hntR).mp hθ'
    have hN₀ : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := Nat.cast_sub (htk.trans hkn)
    have hRHS : 1 / (1 + η) * (r : ℝ) * (n - k : ℕ) =
        ((r : ℝ) * (n - k : ℕ)) / (1 + η) := by ring
    rw [hRHS]
    apply (le_div_iff₀ hPos).mpr
    calc
      _ = (n : ℝ) - t + η * (n - t : ℕ) := by rw [hN₀]; ring
      _ ≤ _ := by linarith

theorem conditional_consequence (hW : Stmt_W) (hA : Stmt_TheoremA)
    (hFixed : Stmt_Corner ∧ Stmt_Cube50) (hStar : Stmt_StarProduct)
    (hShift : Stmt_ConjectureOfShifted) : Stmt_ConditionalConsequence := by
  classical
  obtain ⟨R, hlarge⟩ := large_r_conclusion hW hA hStar hShift
  have hf (r : ℕ) : ∃ T : ℕ, 3 ≤ r → ∀ t k n : ℕ, T ≤ t → 1 ≤ t →
      t ≤ k → r * k ≤ (r - 1) * n → FranklConclusion r t k n := by
    by_cases hr : 3 ≤ r
    · obtain ⟨T, hT⟩ := fixed_r_conclusion hFixed.1 hFixed.2 r hr
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose T hT using hf
  let B := (range R).sup T
  refine ((range R ×ˢ range B : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨r, t⟩ ⟨hr, ht, hbad⟩
  have hr' : r < R := lt_of_not_ge fun h => hbad fun n k => hlarge r t k n hr ht h
  have hrMem : r ∈ range R := mem_range.mpr hr'
  have htb : t < T r := lt_of_not_ge fun h => hbad fun n k => hT r hr t k n h ht
  exact mem_product.mpr ⟨hrMem, mem_range.mpr (htb.trans_le (Finset.le_sup hrMem))⟩

end Window
