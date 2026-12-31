module
public import OneSymbol.Ideal

@[expose] public noncomputable section
namespace OneSymbol
open Finset

variable {n k : ℕ} {K : Type} [Field K] {F : Finset (Fin n → Fin k)}

theorem signed_top (h : Agrees F) (v : Tests n k K) (a b : F → K) :
    ∑ T : Finset (Fin n), moment a T v * moment b Tᶜ v * (-1 : K)^Tᶜ.card = 0 := by
  have pair (x y : F) :
      ∑ T : Finset (Fin n), (∏ i ∈ T, v i (x.val i)) * a x *
        ((∏ i ∈ Tᶜ, v i (y.val i)) * b y) * (-1 : K)^Tᶜ.card = 0 := by
    obtain ⟨i,hi⟩ := h _ x.property _ y.property
    have hz : (∏ j, (v j (x.val j) + -v j (y.val j))) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    rw [prod_add, powerset_univ] at hz
    refine Eq.trans ?_ (show (∑ T : Finset (Fin n), (∏ i ∈ T, v i (x.val i)) *
      ∏ i ∈ univ \ T, -v i (y.val i)) * (a x * b y) = 0 by rw [hz, zero_mul])
    rw [sum_mul]
    apply sum_congr rfl
    intro T _
    rw [prod_neg]
    change _ = (_ * ((-1 : K)^Tᶜ.card * (∏ i ∈ Tᶜ, v i (y.val i)))) * _
    ring
  unfold moment
  simp_rw [sum_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [sum_comm]
  exact sum_eq_zero fun y _ => pair x y

theorem layers_top (h : Agrees F) {v : Tests n k K}
    (f : Coeff K n) (hf : f ∈ layers F v) (g : Coeff K n) (hg : g ∈ layers F v) :
    mulCoeff f g univ = 0 := by
  have hm : ∀ T ∈ (univ : Finset (Finset (Fin n))), T.card ∈ range (n+1) := by
    intro T _
    have : T.card ≤ n := by simpa using T.card_le_univ
    exact mem_range.mpr (by omega)
  unfold mulCoeff
  simp only [subset_univ, ite_true]
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_eq_zero
  intro d _
  obtain ⟨a,ha,ea⟩ := hf d
  obtain ⟨b,hb,eb⟩ := hg (n-d)
  apply mul_right_cancel₀ (show (-1 : K)^(n-d) ≠ 0 by simp)
  rw [zero_mul, sum_mul, sum_filter]
  refine Eq.trans ?_ (signed_top h v a b)
  apply sum_congr rfl
  intro T _
  have hc : Tᶜ.card = n - T.card := by rw [card_compl, Fintype.card_fin]
  by_cases he : T.card = d
  · have e := eb Tᶜ (by omega)
    rw [compl_compl] at e
    rw [ite_eq_left he, ← ea T he, ← e, hc, he]
    rfl
  · rw [ite_eq_right he]
    rcases lt_or_gt_of_ne he with hl | hl
    · rw [ha T hl, zero_mul, zero_mul]
    · have ht : T.card ≤ n := by simpa using T.card_le_univ
      rw [hb Tᶜ (by omega), mul_zero, zero_mul]

theorem layers_square_zero (h : Agrees F) {v : Tests n k K}
    {f g : Coeff K n} (hf : f ∈ layers F v) (hg : g ∈ layers F v) :
    mulCoeff f g = 0 :=
  square_zero _ (fun A _ he => shift_closed he A) (layers_top h) hf hg

end OneSymbol
