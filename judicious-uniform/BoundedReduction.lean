module

public import ManyRows

@[expose] public section

open Set TwoColours Finset
noncomputable section
namespace AllColours.Bounded.Data
variable {r k i : ℕ} {a b d w δ E L : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

structure Many (δ E L : ℝ) : Prop where
  domain : δ ∈ Ico (0:ℝ) 1
  ep : 0 ≤ E
  lp : 0 ≤ L
  active : ∀ v ∈ Ioo (0:ℝ) 1, P.z ≤ v → v < a+w → eta P.clock v ≤ δ
  early : ∀ p ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 p, P.z ≤ v → v < a+w → P.high R p v ≤ E
  late : ∀ p ∈ Ioo (0:ℝ) 1, P.z ≤ p → p < a+w → P.low R p ≤ L
  total : (1+Real.sqrt ((↑(r-1-2:ℕ):ℝ)*δ/(1-δ)))*(E+L) ≤ 1

lemma many_row (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p) (M : P.Many R δ E L)
    (hk : 2 ≤ k) (hi : k+i ≤ r-1) :
    P.Row R k i (Binomial.envelope (r-1-k) i δ * (E+L)) := by
  let m := Binomial.envelope (r-1-k) i δ
  have hm : 0 ≤ m := env_nn _ _ M.domain.1
  have he := mul_nonneg hm M.ep
  have hl := mul_nonneg hm M.lp
  refine .direct (m*E) (m*L) he (by rw [mul_add]) ?_ ?_
  · intro p hp v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge v P.z with h|h
    · rwa [P.early_left R h]
    rcases lt_or_ge v (a+w) with g|g
    · exact (P.early_many R hk hi M.domain.2 hv' hp hv.2.le (nn _ hp) (M.active v hv' h g)).trans
        (mul_le_mul_of_nonneg_left (M.early p hp v hv h g) hm)
    rwa [P.early_right R g hv.2.le (by omega : 2 ≤ k+i)]
  · intro p hp
    rcases lt_or_ge p P.z with h|h
    · rwa [P.late_left R h]
    rcases lt_or_ge p (a+w) with g|g
    · exact (P.late_many R hk M.domain.2 hp (nn _ hp) (M.active p hp h g) i).trans
        (mul_le_mul_of_nonneg_left (M.late p hp h g) hm)
    rwa [P.late_right R g (by omega : 1 ≤ k)]

lemma many_total (M : P.Many R δ E L) (hk : 2 ≤ k) :
    ∑ i ∈ range (r-1-k+1), Binomial.envelope (r-1-k) i δ * (E+L) ≤ 1 := by
  rw [← sum_mul]
  apply le_trans _ M.total
  apply mul_le_mul_of_nonneg_right _ (add_nonneg M.ep M.lp)
  apply (Binomial.sum_envelope _ M.domain.1 M.domain.2).trans
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) M.domain.1) (sub_nonneg.mpr M.domain.2.le)

theorem reduce (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < P.clock.h p →
      Ceiling (r-1) (p/(1-p)) (1-P.clock.τ p) (R p / P.clock.τ p))
    (M : P.Many R δ E L) (cap : ℕ → ℝ)
    (single : ∀ i < r-1, P.Row R 1 i (cap i))
    (total : ∑ i ∈ range (r-1), cap i ≤ 1) : UnequalScalar r a b := by
  refine P.of_rows R nn price (fun k i => if k = 1 then cap i else
    Binomial.envelope (r-1-k) i δ * (E+L)) ?_ ?_
  · intro k hk _ i hi
    split
    · subst k; exact single i (by omega)
    · exact P.many_row R nn M (by omega) (by omega)
  · intro k hk ht
    by_cases h : k = 1
    · subst k
      simpa only [ite_true,Nat.sub_add_cancel ht] using total
    simpa only [ite_eq_right h] using P.many_total R M (by omega : 2 ≤ k)

theorem entropy (M : P.Many (Large.price P.clock) δ E L) (cap : ℕ → ℝ)
    (single : ∀ i < r-1, P.Row (Large.price P.clock) 1 i (cap i))
    (total : ∑ i ∈ range (r-1), cap i ≤ 1) : UnequalScalar r a b :=
  P.reduce _ (fun _ hp => Large.price_nn _ hp)
    (fun _ hp => Large.price_ceiling (by have := P.rank; omega) hp) M cap single total

end AllColours.Bounded.Data
