module

public import Joined.Recover.StarBadCut

@[expose] public section

open Finset LastStretch

namespace Window.Recover

theorem avg_passRow {V : Finset ℕ} {k : ℕ} (G : Finset ℕ → Prop) [DecidablePred G] :
    avg V k (passRow G) =
      ((V.powersetCard k).filter G).card / (V.card.choose k : ℝ) := by
  classical
  unfold avg passRow
  congr 1
  calc
    _ = ∑ A ∈ (V.powersetCard k).filter G, (1 : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl (fun A _ => by by_cases h : G A <;> simp [h])
    _ = _ := by simp

/-- Select a mark count of zero or one with substantial joint mass, as in §8. -/
theorem star_marked_choice {V H : Finset ℕ} {k y : ℕ} {G : Finset ℕ → Prop}
    (hk : 2 ≤ k) (hkV : k ≤ V.card) (hy : y ∈ V) (hH : H ⊆ V)
    (γ κ : ℝ) (hγ : 0 < γ) (hγκ : γ < κ)
    (hmean : avg V k (passRow G) = γ)
    (hmark : ∀ x ∈ H, κ ≤ avg (V.erase x) (k-1) (fun A => passRow G (insert x A)))
    (hlink : avg (V.erase y) (k-1) (fun A => passRow G (insert y A)) ≤ γ)
    (hsmall : (γ/(κ-γ)^2)^2/2 ≤ γ/4) (hrate : (k : ℝ)/V.card ≤ 1/12) :
    ∃ z ≤ 1, γ/3 ≤ avg V k
      (passRow (fun A => G A ∧ y ∉ A ∧ (A ∩ H).card = z)) := by
  classical
  let μ : ℝ := (k : ℝ)*H.card/V.card
  have hk' : k-1+1=k := by omega
  have hkR : ((k-1 : ℕ) : ℝ)+1=k := by exact_mod_cast hk'
  have hμ : μ ≤ γ/(κ-γ)^2 := by
    have hm := star_marked_labels V H (k-1) hH (by rwa [hk']) (passRow G)
      (fun A => by by_cases h : G A <;> simp [passRow,h])
      (fun A => by by_cases h : G A <;> simp [passRow,h]) γ κ hγκ
      (by rw [hk',hmean]) hmark
    simpa only [μ,hkR] using hm
  have hmany : avg V k (passRow (fun A => 2 ≤ (A ∩ H).card)) ≤ γ/4 := by
    rw [avg_passRow, div_le_iff₀ (choose_pos' hkV)]
    have hp := First45.prob_many hH hkV hk
    change _ ≤ (V.card.choose k : ℝ) * (μ^2 / ((2 : ℕ).factorial : ℝ)) at hp
    norm_num at hp
    have hb : μ^2/2 ≤ γ/4 := by
      have hs := pow_le_pow_left₀ (show 0 ≤ μ by dsimp [μ]; positivity) hμ 2
      linarith
    refine hp.trans ?_
    rw [mul_comm (γ/4)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hcont : avg V k (passRow (fun A => G A ∧ y ∈ A)) ≤ γ/12 := by
    have hs := avg_split (a := k-1) hy (by rwa [hk'])
      (passRow (fun A => G A ∧ y ∈ A))
    rw [hk',hkR] at hs
    have hz : avg (V.erase y) k (passRow (fun A => G A ∧ y ∈ A)) = 0 := by
      unfold avg
      rw [sum_eq_zero, zero_div]
      intro A hA
      have hyA : y ∉ A := fun h => notMem_erase _ _ ((mem_powersetCard.mp hA).1 h)
      simp [passRow,hyA]
    have hl : (fun A => passRow (fun B => G B ∧ y ∈ B) (insert y A)) =
        (fun A => passRow G (insert y A)) := by ext A; simp [passRow]
    rw [hl,hz,mul_zero,add_zero] at hs
    rw [hs]
    calc
      _ ≤ (k : ℝ)/V.card * γ := mul_le_mul_of_nonneg_left hlink (by positivity)
      _ ≤ γ/12 := by linarith [mul_le_mul_of_nonneg_right hrate hγ.le]
  let pass (z : ℕ) := passRow (fun A => G A ∧ y ∉ A ∧ (A ∩ H).card = z)
  have ha : avg V k (passRow G) ≤ avg V k (pass 0) + avg V k (pass 1) +
      avg V k (passRow (fun A => 2 ≤ (A ∩ H).card)) +
      avg V k (passRow (fun A => G A ∧ y ∈ A)) := by
    rw [← avg_add, ← avg_add, ← avg_add]
    apply avg_mono
    intro A _ _
    by_cases hg : G A
    · by_cases hyA : y ∈ A
      · simp [pass,passRow,hg,hyA]
        split_ifs <;> norm_num
      · by_cases h : (A ∩ H).card = 0
        · simp [pass,passRow,hg,hyA,h]
        · by_cases h' : (A ∩ H).card = 1
          · simp [pass,passRow,hg,hyA,h']
          · simp [pass,passRow,hg,hyA,h,h',show 2 ≤ (A ∩ H).card by omega]
    · simp [pass,passRow,hg]
      split_ifs <;> norm_num
  rw [hmean] at ha
  by_contra! h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  change avg V k (pass 0) < γ/3 at h0
  change avg V k (pass 1) < γ/3 at h1
  linarith

end Window.Recover
