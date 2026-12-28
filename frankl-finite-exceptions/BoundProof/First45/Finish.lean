module

public import BoundProof.First45.Located
public import BoundProof.First45.Bridge

@[expose] public section

open Finset
namespace First45
variable {τ T₁ α δ₀ a B δ w' : ℝ} {r₀ C Z I Y r t n N d J K : ℕ} {D : Finset (Finset ℕ)}

theorem finish (HT : ∀ r t n K g P₀ : ℕ,
    ∀ D : Finset (Finset ℕ), r₀ ≤ r → r ≤ 100*t → 1 ≤ g → P₀ + (t + r*K) = n →
    (r:ℝ) * K ≤ (1 - 2*α) * (t + r*K) → (1 + 2*α) * P₀ ≤ r * g → (g:ℝ) ≤ 3/5 * P₀ → Fam r t n (K+g) D →
    mis n P₀ K g D ≤ δ₀ →
    D.card ≤ (model n (K+g) P₀ K).card ∧ (D.card = (model n (K+g) P₀ K).card → D = model n (K+g) P₀ K))
    (h1 : 1 < τ) (α0 : 0 < α) (hα : 2*α ≤ τ - 1) (hαZ : 2*α*(Z+2) ≤ 1) (hB : 1 ≤ B)
    (Rg : Reg τ T₁ C r t n N d) (hr₀ : r₀ ≤ C) (hC1 : 1 ≤ C) (hCY : Y + 3 ≤ C) (hCB : 2*(2*B+1) ≤ C) (hIY : 2*(Y+3) ≤ I)
    (R : Rt a B I δ I r t N d J) (hδ : 0 ≤ δ) (hIδ : ((I:ℝ)+2)*δ ≤ 1) (F : Fam r t n d D)
    (hD : ∀ j, r*j ≤ N → (model n d (N-r*j) j).card ≤ D.card) (hJZ : r*J ≤ Z*t)
    (hK1 : (K:ℝ) ≤ J + Y + 3) (hK2 : (J:ℝ) - Y - 1 ≤ K) (hw : 3*w' ≤ δ₀) (hw0 : 0 ≤ w')
    (hm : ((D \ model n d (N-r*K) K).card : ℝ) ≤ w' * Wt r t N d J) : r*K ≤ N ∧ D = model n d (N-r*K) K := by
  classical
  have R0 := R.toRt0
  have hr := R0.r1
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hCr : (C:ℝ) ≤ r := by exact_mod_cast Rg.hr
  have hIYR : 2*((Y:ℝ)+3) ≤ I := by exact_mod_cast hIY
  have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have hKJ : |(K:ℝ) - J| ≤ Y+3 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨n1, n2, n3, n4⟩ := nbr R0 hB (by linarith) hIYR hKJ
  obtain ⟨-, -, c3, c4⟩ := R0.cmp le_rfl (hKJ.trans (by linarith))
  -- the rank `K` is not much smaller than the rank `J`
  have hWJ : 0 < Wt r t N d J := by
    have := nbr R0 hB (by linarith) hIYR (j := J) (by rw [sub_self, abs_zero]; positivity)
    exact Wt_pos hr this.2.2.1
  have hWK : Wt r t N d J ≤ 3 * Wt r t N d K := by
    have e1 : |kp r t N d J * ((K:ℝ)-J)| ≤ δ*I := by
      rw [abs_mul]; exact mul_le_mul R.kap (hKJ.trans (by linarith)) (abs_nonneg _) hδ
    have e2 := (abs_le.mp c4).1
    have e3 := (abs_le.mp e1).2
    have e4 : Real.log (Wt r t N d J) ≤ 1 + Real.log (Wt r t N d K) := by linarith
    rw [← Real.exp_log hWJ, ← Real.exp_log c3]
    refine (Real.exp_le_exp.mpr e4).trans ?_
    rw [Real.exp_add]
    gcongr
    exact Real.exp_one_lt_three.le
  refine ⟨n1.le, ?_⟩
  have hN := Rg.hN
  have hKd : K + 1 ≤ d := by
    have h2 : (K:ℝ) + 1 ≤ d := by
      have h3 : (J:ℝ) + I + 1 ≤ d := by exact_mod_cast R0.Jd
      linarith
    exact_mod_cast h2
  obtain ⟨g, rfl⟩ : ∃ g, d = K + g := Nat.exists_eq_add_of_le (by omega)
  have hg1 : 1 ≤ g := by omega
  rw [Nat.add_sub_cancel_left] at n3
  have hPR : ((N-r*K:ℕ):ℝ) = N - r*K := by rw [Nat.cast_sub n1.le]; push_cast; ring
  have hKK : K ≤ n - (N-r*K) := by have := Nat.le_mul_of_pos_left K hr; omega
  have ht : r ≤ t := by have h2 := Rg.ht; have := Nat.mul_le_mul_right r hC1; omega
  have hgR : ((K+g:ℕ):ℝ) - K = g := by push_cast; ring
  rw [hgR] at n4
  have hcard : ((rk n (K+g) (N-r*K) K).card : ℝ) = Wt r t N (K+g) K := Rg.card_rank n1.le (by omega)
  have hDK := hD K n1.le
  have hmis : mis n (N-r*K) K g D ≤ δ₀ := by
    have h2 := mis_eq (n := n) (P := N-r*K) (by omega) hKK n3 D
    rw [hcard] at h2
    have h3 : (rk n (K+g) (N-r*K) K \ D).card ≤ (D \ model n (K+g) (N-r*K) K).card := by
      have h4 : rk n (K+g) (N-r*K) K \ D ⊆ model n (K+g) (N-r*K) K \ D := sdiff_subset_sdiff (fun X hX => by
        obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
        exact mem_model.mpr ⟨x1, x2, x3.le⟩) subset_rfl
      have h5 := card_sdiff_add_card_inter (model n (K+g) (N-r*K) K) D
      have h6 := card_sdiff_add_card_inter D (model n (K+g) (N-r*K) K)
      rw [inter_comm] at h6
      have := card_le_card h4
      omega
    have h3 : ((rk n (K+g) (N-r*K) K \ D).card:ℝ) ≤ (D \ model n (K+g) (N-r*K) K).card := by exact_mod_cast h3
    have h4 : mis n (N-r*K) K g D * Wt r t N (K+g) K ≤ δ₀ * Wt r t N (K+g) K := by
      rw [h2]
      refine h3.trans (hm.trans ?_)
      calc _ ≤ w' * (3 * Wt r t N (K+g) K) := mul_le_mul_of_nonneg_left hWK hw0
        _ = (3*w') * Wt r t N (K+g) K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hw c3.le
    exact le_of_mul_le_mul_right h4 c3
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hKZ : (r:ℝ)*K ≤ (Z+1)*t := by
    have e1 : (r:ℝ)*J ≤ Z*t := by exact_mod_cast hJZ
    have e2 : (r:ℝ)*(Y+3) ≤ t := by
      have : r*(Y+3) ≤ t := (Nat.mul_le_mul_left r hCY).trans (by have := Rg.ht; rwa [mul_comm])
      exact_mod_cast this
    have e3 : (r:ℝ)*K ≤ r*(J+Y+3) := mul_le_mul_of_nonneg_left hK1 r0.le
    linarith
  obtain ⟨x1, x2⟩ := Rg.x_ge h1.le n1
  rw [le_div_iff₀ x1, hgR] at x2
  have := HT r t n K g (N-r*K) D (hr₀.trans Rg.hr) (by omega) hg1 (by omega) (by
      have : 2*α*(t+r*K) ≤ 2*α*(Z+2)*t := by
        rw [mul_assoc (2*α)]; refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
      have : 2*α*(Z+2)*t ≤ t := mul_le_of_le_one_left t0 hαZ
      linarith) (by
      rw [hPR]
      exact (mul_le_mul_of_nonneg_right (by linarith) x1.le).trans x2) (by
      rw [hPR]
      have e1 : (2*(2*B+1))*(g:ℝ) ≤ r*g := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have e2 : (2*B+1)*(2*(g:ℝ)) ≤ (2*B+1)*(N-r*K) := by linarith
      have := le_of_mul_le_mul_left e2 (by linarith)
      linarith) F hmis
  exact this.2 (le_antisymm this.1 hDK)

end First45
