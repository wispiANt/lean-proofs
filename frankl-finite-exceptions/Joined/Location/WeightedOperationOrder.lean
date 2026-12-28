module

public import Joined.Location.PrecisionPlacement
public import Joined.Location.WeightedContraction
public import Joined.Location.WeightedSuffixExpansion

@[expose] public section

namespace Window.Location

open Finset

theorem weighted_contraction_shifted {M d : ℕ} (w : Fin (M+1) → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hMass : ∑ z,w z = 1)
    (f : Test (M+1)) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (weightedContraction w f) := by
  constructor
  · intro X hX
    unfold weightedContraction
    exact ⟨sum_nonneg fun z _ => mul_nonneg (hw z) ((insertion_shifted_test f hf z).1 X hX).1,
      (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((insertion_shifted_test f hf z).1 X hX).2
        (hw z)).trans_eq (by simpa only [mul_one] using hMass)⟩
  · intro X hX x hx y hy hxy
    unfold weightedContraction
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      ((insertion_shifted_test f hf z).2 X hX x hx y hy hxy) (hw z)

theorem weighted_contraction_dominates_uniform {M d : ℕ} (w : Fin (M+1) → ℝ)
    (hW : Antitone w) (hMass : ∑ z,w z = 1)
    (f : Test (M+1)) (hf : ShiftedTest (d := d) f) (X : Row M) (hX : X ∈ slice M d) :
    prefixContraction univ f X ≤ weightedContraction w f X := by
  let g (i : Fin (M+1)) := f (X.map i.succAboveEmb)
  have hG : Antitone g := insertion_position_gain f hf X hX
  have hh := (hW.monovary hG).sum_mul_sum_le_card_mul_sum
  rw [hMass,one_mul,Fintype.card_fin] at hh
  change (∑ z,g z)/((univ : Row (M+1)).card:ℝ) ≤ ∑ z,w z*g z
  simp only [card_univ,Fintype.card_fin]
  exact (div_le_iff₀ (by positivity)).2 (hh.trans_eq (by ring))

theorem weighted_contraction_step_le {M d : ℕ} (w : Fin (M+1) → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hMass : ∑ z,w z = 1)
    (f : Test (M+1)) (X : Row M) (hX : X.card = d) (C : ℝ)
    (hC : ∀ (Y : Row (M+1)) (hY : Y.card = d),
      (∀ k, (Y.orderEmbOfFin hY k).val ≤ (X.orderEmbOfFin hX k).val+1) → f Y ≤ C) :
    weightedContraction w f X ≤ C := by
  unfold weightedContraction
  calc
    _ ≤ ∑ z,w z*C := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hw z)
      let Y := X.map z.succAboveEmb
      have hY : Y.card = d := (card_map _).trans hX
      apply hC Y hY
      let e := Fin.succAboveOrderEmb z
      have hE : (fun k => e (X.orderEmbOfFin hX k)) = Y.orderEmbOfFin hY := by
        apply orderEmbOfFin_unique hY _ (e.strictMono.comp (X.orderEmbOfFin hX).strictMono)
        intro k
        exact mem_map.mpr ⟨_,orderEmbOfFin_mem _ _ _,rfl⟩
      rw [← hE]
      intro k
      simpa only [Nat.add_sub_cancel_left] using ordered_embedding_shift_le e (Nat.le_succ M)
        (X.orderEmbOfFin hX k)
    _ = _ := by rw [← sum_mul,hMass,one_mul]

theorem weighted_suffix_expansion_shifted {M d : ℕ} (mass : ℕ → ℝ)
    (hMass : ∑ k ∈ range M,mass k = 1) (hN : ∀ k ∈ range M, 0 ≤ mass k)
    (f : Test M) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (weightedSuffixExpansion mass f) := by
  have h (k : ℕ) := suffix_expansion_shifted (M-(k+1)) (by omega) f hf
  constructor
  · intro X hX
    unfold weightedSuffixExpansion
    exact ⟨sum_nonneg fun k hk => mul_nonneg (hN k hk) ((h k).1 X hX).1,
      (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ((h k).1 X hX).2 (hN k hk)).trans_eq
        (by simpa only [mul_one] using hMass)⟩
  · intro X hX x hx y hy hxy
    unfold weightedSuffixExpansion
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ((h k).2 X hX x hx y hy hxy) (hN k hk)

theorem weighted_suffix_expansion_dominates_uniform {M d : ℕ} (mass : ℕ → ℝ)
    (hMass : ∑ k ∈ range M,mass k = 1) (hN : ∀ k ∈ range M, 0 ≤ mass k)
    (f : Test M) (hf : ShiftedTest (d := d) f) (X : Row (M+1)) (hX : X.card = d) :
    suffixExpansion 0 f X ≤ weightedSuffixExpansion mass f X := by
  unfold weightedSuffixExpansion
  calc
    _ = ∑ k ∈ range M,mass k*suffixExpansion 0 f X := by rw [← sum_mul,hMass,one_mul]
    _ ≤ _ := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (suffix_expansion_domination f hf X hX (Nat.zero_le _)) (hN k hk)

theorem weighted_suffix_expansion_mono {M d : ℕ} (mass : ℕ → ℝ)
    (hN : ∀ k ∈ range M, 0 ≤ mass k) (f g : Test M)
    (hfg : ∀ X ∈ slice M d, f X ≤ g X) (X : Row (M+1)) (hX : X.card = d) :
    weightedSuffixExpansion mass f X ≤ weightedSuffixExpansion mass g X := by
  unfold weightedSuffixExpansion
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (hN k hk)
  by_cases hC : 0 < Xᶜ.card
  · rw [suffixExpansion,dite_eq_left hC,suffixExpansion,dite_eq_left hC]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun j _ => hfg _ (mem_slice.mpr (deleteAt_order_card _ _ (zeroFromRight_mem X j hC) hX))
  · simp [suffixExpansion,hC]

theorem weighted_suffix_expansion_step_le {M d : ℕ} (hd : d ≤ M)
    (mass : ℕ → ℝ) (hMass : ∑ k ∈ range M,mass k = 1) (hN : ∀ k ∈ range M, 0 ≤ mass k)
    (f : Test M) (X : Row (M+1)) (hX : X.card = d) (C : ℝ)
    (hC : ∀ (Y : Row M) (hY : Y.card = d),
      (∀ k, (Y.orderEmbOfFin hY k).val ≤ (X.orderEmbOfFin hX k).val+0) → f Y ≤ C) :
    weightedSuffixExpansion mass f X ≤ C := by
  have hX₀ : 0 < Xᶜ.card := by rw [card_compl,Fintype.card_fin,hX]; omega
  have hF (z : Fin (M+1)) (hz : z ∉ X) : f (deleteAt z X) ≤ C := by
    apply hC _ (deleteAt_order_card z X hz hX)
    intro k
    rw [deleteAt_position z X hz hX k,add_zero]
    exact Nat.sub_le _ _
  unfold weightedSuffixExpansion
  calc
    _ ≤ ∑ k ∈ range M,mass k*C := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (hN k hk)
      rw [suffixExpansion,dite_eq_left hX₀]
      let q := max 1 (Xᶜ.card-prefixCount (M-(k+1)) Xᶜ)
      have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by unfold q; omega)
      apply (div_le_iff₀ hq).2
      rw [mul_comm,← nsmul_eq_mul,← card_range q,← sum_const]
      exact sum_le_sum fun j _ => hF _ (zeroFromRight_mem X j hX₀)
    _ = _ := by rw [← sum_mul,hMass,one_mul]

end Window.Location
