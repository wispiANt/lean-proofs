module

public import Joined.WindowHomogeneous.PathTranslate
public import Joined.WindowMerge.FixedCountForward

@[expose] public section

/-! Lemma 12.4(a) on the row path, for linear statistics that may depend on the count `L`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} {v : Fin N → ℝ} {τ s : ℝ}

/-- `κ_G = dΣv_xg_x/(N-1) = E[GV]/Var V`. -/
noncomputable def slope (d : ℕ) (v g : Fin N → ℝ) : ℝ := d*(∑ x, v x*g x)/((N:ℝ)-1)

variable [NeZero d]

theorem mark_energy (h : PathOk d N v τ s) (hs : 0 ≤ s) (g : Fin N → ℝ) (n : ℕ) (a : ℝ) :
    (arrMean fun p : RowPos d m ≃ Fin N => ∑ b : Marks d n, markWeight (pathRate d s) v p b*
        (arrScore g p-arrScore g (swapped b p)-a)^2) =
      forwardPoolEnergy (I := Fin 0) (O := Fin m) (slotSet d (range n)) v g (pathRate d s) a := by
  have hc : 0 ≤ pathRate d s := by rw [rate_eq]; positivity
  unfold forwardPoolEnergy
  rw [referenceMean_eq]
  congr 1; funext p
  rw [bernoulli_product_integral]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  · unfold markWeight
    refine prod_congr rfl fun i _ => ?_
    have h₁ : swapProb (pathRate d s) v i.val.val p =
        pathRate d s*max (poolSlot v i.val.val p) 0 := by
      unfold swapProb; rw [mul_max_of_nonneg _ _ hc,mul_zero]
    have h₂ := h.prob i.val p
    rw [Set.coe_projIcc,← h₁,min_eq_right (by linarith),max_eq_right h₂.1]
  · congr 2
    unfold arrScore
    rw [swapped_score,sub_sub_cancel]

theorem forward_count_pos [Nonempty (RowPos d m ≃ Fin N)] (h : RowScores d m N v τ)
    (hs₀ : 0 ≤ s) (hs : 80*(|s| *τ) ≤ 1) (g : Fin N → ℝ) (hg : ∑ x, g x = 0) {n : ℕ}
    (hn : (n:ℝ) ≤ d/5) (hnd : n ≤ d) :
    (arrMean fun p : RowPos d m ≃ Fin N => ∑ b : Marks d n, markWeight (pathRate d s) v p b*
        (arrScore g p-arrScore g (swapped b p)-s*(n/rowRate d)*slope d v g)^2) ≤
      128*τ*(1+|s|)^2*(d*(∑ x, (g x)^2)/((N:ℝ)-1)) := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hτ := h.pos
  have hN : 4 ≤ N := by have := h.card; have := h.large; omega
  have hN₁ : (0:ℝ) < (N:ℝ)-1 := by
    have : (4:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [abs_of_nonneg hs₀] at hs ⊢
  have hcard : (slotSet d (range n)).card = n := by
    rw [← card_map ⟨Fin.val,Fin.val_injective⟩,slotSet_map (range_subset_range.mpr hnd),card_range]
  have h₁ := fixed_count_forward_mean_square (I := Fin 0) (O := Fin m) (slotSet d (range n)) v g
    (pathRate d s) τ (by rw [rate_eq]; positivity) hτ.le (by rw [rate_eq]; linarith) h.bd hg
    (by simpa using hN)
  simp only [Fintype.card_fin,hcard,rate_eq] at h₁
  have h₂ : s*(n/rowRate d)*slope d v g = 10*s*n*(2*(∑ i, v i*g i)/((N:ℝ)-1))/2 := by
    unfold rowRate slope; field_simp
  rw [mark_energy (h.path (by rwa [abs_of_nonneg hs₀])) hs₀,h₂,rate_eq]
  refine h₁.trans ?_
  have hq : 0 ≤ (∑ x, (g x)^2)/((N:ℝ)-1) := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hN₁.le
  have h₃ : 4*(10*s)*τ+6*(10*s)^2*τ^2 ≤ 640*τ*(1+s)^2 := by
    have h₄ : 0 ≤ s*τ := mul_nonneg hs₀ hτ.le
    have h₅ : (s*τ)*(s*τ) ≤ s*τ := by nlinarith
    nlinarith [mul_nonneg h₄ hs₀,hτ]
  calc _ ≤ 640*τ*(1+s)^2*(d/5)*((∑ x, (g x)^2)/((N:ℝ)-1)) := by gcongr
    _ = _ := by ring

theorem slope_neg (v g : Fin N → ℝ) : slope d (-v) g = -slope d v g := by
  unfold slope; simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,mul_neg,neg_div]

theorem forward_count [Nonempty (RowPos d m ≃ Fin N)] (h : RowScores d m N v τ)
    (hs : 80*(|s| *τ) ≤ 1) (g : Fin N → ℝ) (hg : ∑ x, g x = 0) {n : ℕ}
    (hn : (n:ℝ) ≤ d/5) (hnd : n ≤ d) :
    (arrMean fun p : RowPos d m ≃ Fin N => ∑ b : Marks d n, markWeight (pathRate d s) v p b*
        (arrScore g p-arrScore g (swapped b p)-s*(n/rowRate d)*slope d v g)^2) ≤
      128*τ*(1+|s|)^2*(d*(∑ x, (g x)^2)/((N:ℝ)-1)) := by
  rcases le_total 0 s with h₀ | h₀
  · exact forward_count_pos h h₀ hs g hg hn hnd
  · have h₁ := forward_count_pos h.neg (s := -s) (by linarith) (by rwa [abs_neg]) g hg hn hnd
    unfold markWeight at h₁ ⊢
    simpa only [pathRate_neg,swapProb_neg,slope_neg,abs_neg,neg_mul,mul_neg,neg_neg] using h₁

/-- 12.4(a): `E(G_L(U₀)-G_L(U_s)-s(L/l)κ)² ≤ 128τ(1+|s|)²·E[dΣg²/(N-1)]`. -/
theorem linear_translate (h : RowScores d m N v τ) (hs : 80*(|s| *τ) ≤ 1)
    (g : ℕ → Fin N → ℝ) (hg : ∀ n, ∑ x, g n x = 0) :
    pathMean d m v s (fun n p p' =>
        (arrScore (g n) p-arrScore (g n) p'-s*(n/rowRate d)*slope d v (g n))^2) ≤
      128*τ*(1+|s|)^2*∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
        (d*(∑ x, (g n x)^2)/((N:ℝ)-1)) := by
  have := h.nonempty
  unfold pathMean
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_left_comm (128*τ*(1+|s|)^2)]
  refine mul_le_mul_of_nonneg_left (forward_count h hs _ (hg n) ?_ (count_le n))
    (reset_count_mass_nonneg _ rowRate_pos.le n)
  have h₁ : (n.val:ℝ) ≤ ⌊rowRate d+rowRate d⌋₊ := by
    exact_mod_cast Nat.le_of_lt_succ n.isLt
  have h₂ := Nat.floor_le (add_nonneg (rowRate_pos (d := d)).le (rowRate_pos (d := d)).le)
  unfold rowRate at h₁ h₂ ⊢
  linarith

end WindowHomogeneous
