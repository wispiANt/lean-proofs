module

public import Joined.Location.ExchangeConditioning
public import Joined.Location.SteinBranches

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

noncomputable section

def sumScore (c : α → ℝ) (X : Finset α) : ℝ := ∑ x ∈ X, c x

def swapRow (T : Finset α × α × α) : Finset α :=
  insert T.2.2 (T.1.erase T.2.1)

def trapezoidResidual (a b : ℝ) : ℝ :=
  (a-b)*(posS a-posS b-(a-b)*(posS' a+posS' b)/2)

def derivativeResidual (a b : ℝ) : ℝ :=
  posS' a-posS' b-(a-b)*posSteinSecond a

def centeredSquared (M : Finset α) (c : α → ℝ) (x : α) : ℝ :=
  c x^2 - (∑ y ∈ M, c y^2)/M.card

private theorem trip_trapezoid_expectation (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0) :
    let S := sumScore c
    let W := tripW M k
    (∑ T ∈ trip M k, W * trapezoidResidual (S T.1) (S (swapRow T))) =
      2 * slam M k * smean M k (fun X => S X * posS (S X) - sV M k c X * posS' (S X)) := by
  intro S W
  have hquad := (exPair hk₀ hk hc 1).quad posS'
  simp only [div_one, one_pow] at hquad
  change (∑ T ∈ trip M k, W*((S T.1-S (swapRow T))^2*posS' (S T.1))) =
    2*slam M k*∑ T ∈ trip M k, W*(sV M k c T.1*posS' (S T.1)) at hquad
  rw [sum_trip_fst hk₀ hk (fun X => sV M k c X * posS' (S X))] at hquad
  have hsym := sum_trip_symm (M := M) (k := k) (fun X Y => W * ((S X-S Y)^2*posS' (S Y)))
  change (∑ T ∈ trip M k, W * ((S T.1-S (swapRow T))^2*posS' (S (swapRow T)))) =
    (∑ T ∈ trip M k, W * ((S (swapRow T)-S T.1)^2*posS' (S T.1))) at hsym
  have sqswap (T : Finset α × α × α) : (S (swapRow T)-S T.1)^2 = (S T.1-S (swapRow T))^2 := by ring
  simp_rw [sqswap] at hsym
  have hpair := (exPair hk₀ hk hc 1).stein_id posS
  simp only [div_one] at hpair
  change (∑ T ∈ trip M k, W*((S T.1-S (swapRow T))*(posS (S T.1)-posS (S (swapRow T))))) =
    2*slam M k*∑ T ∈ trip M k, W*(S T.1*posS (S T.1)) at hpair
  rw [sum_trip_fst hk₀ hk (fun X => S X * posS (S X))] at hpair
  calc
    _ = (∑ T ∈ trip M k, W*((S T.1-S (swapRow T))*(posS (S T.1)-posS (S (swapRow T))))) -
        ((∑ T ∈ trip M k, W*((S T.1-S (swapRow T))^2*posS' (S T.1))) +
          (∑ T ∈ trip M k, W*((S T.1-S (swapRow T))^2*posS' (S (swapRow T)))))/2 := by
      rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by unfold trapezoidResidual; ring
    _ = _ := by
      rw [hsym, hquad, hpair, smean_sub]
      ring

omit [DecidableEq α] in
private theorem quad_variance_identity (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (c : α → ℝ) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1) {X : Finset α} (hX : X.card = k) :
    sV M k c X - 1 = (1-2*((k:ℝ)/M.card))/2 * sumScore (centeredSquared M c) X +
      ((sumScore c X)^2-1)/M.card := by
  have hN : (1:ℝ) < M.card := by exact_mod_cast (show 1 < M.card by omega)
  have hm : (M.card : ℝ) ≠ 0 := by linarith
  have hm' : (M.card : ℝ)-1 ≠ 0 := by linarith
  have hvar' : (k:ℝ) * ((M.card:ℝ)-k) * (∑ x ∈ M, c x^2) = M.card*(M.card-1) := by
    unfold vfac at hvar
    field_simp at hvar
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hvar
  unfold sV sumScore centeredSquared
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hX]
  field_simp [hm]
  linear_combination 2*hvar'

/-- The exact normalized positive-part error splits into the trapezoid
residual, a centered squared-score term, and a variance correction. -/
theorem normalized_positive_part_error (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1) :
    let S := sumScore c
    let T := sumScore (centeredSquared M c)
    let A := smean M k (fun X => max (S X) 0)
    A - phi 0 =
      -(∑ J ∈ trip M k, tripW M k * trapezoidResidual (S J.1) (S (swapRow J)))/(2*slam M k) -
      (1-2*((k:ℝ)/M.card))/2 * smean M k (fun X => T X * posS' (S X)) -
      smean M k (fun X => ((S X)^2-1)*posS' (S X))/M.card := by
  intro S T A
  have hM : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hNK : (k:ℝ) < M.card := by exact_mod_cast hk
  have hslam : 0 < slam M k := by unfold slam; positivity
  have htrap := trip_trapezoid_expectation M k hk₀ hk c hc
  have hP := smean_congr (M := M) (k := k)
    (f := fun X => posS' (S X)-S X*posS (S X)) (g := fun X => max (S X) 0-phi 0)
    fun X _ _ => posS_eq (S X)
  rw [smean_sub, smean_sub, smean_const hk.le] at hP
  change _ = A - phi 0 at hP
  have hvar' := smean_congr (M := M) (k := k)
    (f := fun X => (sV M k c X - 1)*posS' (S X))
    (g := fun X => (1-2*((k:ℝ)/M.card))/2 * (T X*posS' (S X)) +
      (((S X)^2-1)*posS' (S X))/M.card)
    (fun X _ hX => by rw [quad_variance_identity M k hk₀ hk c hvar hX]; dsimp only [T,S]; ring)
  have hl (X : Finset α) : (sV M k c X - 1) * posS' (S X) =
      sV M k c X * posS' (S X) - posS' (S X) := by ring
  simp_rw [hl] at hvar'
  rw [smean_sub,smean_add,smean_mul_left,
    show (smean M k fun X => ((S X)^2-1)*posS' (S X)/M.card) =
      smean M k (fun X => ((S X)^2-1)*posS' (S X))/M.card by
        simp_rw [div_eq_mul_inv, mul_comm _ ((M.card:ℝ)⁻¹), smean_mul_left]] at hvar'
  dsimp only at htrap
  rw [smean_sub] at htrap
  have ht : -(∑ J ∈ trip M k, tripW M k * trapezoidResidual (S J.1) (S (swapRow J))) /
      (2*slam M k) =
      smean M k (fun X => sV M k c X * posS' (S X)) -
        smean M k (fun X => S X * posS (S X)) := by
    apply (div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) hslam).ne').2
    linarith only [htrap]
  rw [ht]
  linarith only [hP,hvar']


private theorem mean_div_const (M : Finset α) (k : ℕ) (f : Finset α → ℝ) (a : ℝ) :
    smean M k (fun X => f X / a) = smean M k f / a := by
  simp_rw [div_eq_mul_inv, mul_comm _ a⁻¹, smean_mul_left]

omit [DecidableEq α] in
private theorem centered_squared_centered (M : Finset α) (hM : M.Nonempty) (c : α → ℝ) :
    ∑ x ∈ M, centeredSquared M c x = 0 := by
  have h0 : (M.card:ℝ) ≠ 0 := by exact_mod_cast hM.card_ne_zero
  unfold centeredSquared
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

private theorem exchange_pair_score_difference (M : Finset α) (k : ℕ) (c : α → ℝ)
    {J : Finset α × α × α} (hJ : J ∈ trip M k) :
    sumScore c J.1 - sumScore c (swapRow J) = c J.2.1-c J.2.2 := by
  have h := mem_trip.mp hJ
  unfold sumScore swapRow
  rw [sum_exch h.2.1 h.2.2.2]
  ring

/-- The variance error's leading term is a signed conditional average
of the odd second derivative. The other term has a pointwise first-order
remainder with an explicit crossing indicator. -/
theorem squared_score_stein_identity (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (c : α → ℝ) :
    let S := sumScore c
    let T := sumScore (centeredSquared M c)
    let δ := fun J : Finset α × α × α => c J.2.1-c J.2.2
    let δ₂ := fun J : Finset α × α × α => (c J.2.1)^2-(c J.2.2)^2
    2*slam M k * smean M k (fun X => T X*posS' (S X)) =
      (∑ J ∈ trip M k, tripW M k*(δ₂ J * δ J * posSteinSecond (S J.1))) +
      (∑ J ∈ trip M k, tripW M k*(δ₂ J * derivativeResidual (S J.1) (S (swapRow J)))) := by
  intro S T δ δ₂
  have hcn : ∑ x ∈ M, centeredSquared M c x = 0 :=
    centered_squared_centered M (card_pos.mp (by omega)) c
  have h := slice_exchange_pairing M k hk₀ hk (centeredSquared M c) hcn
    (fun X => posS' (S X))
  change 2 * slam M k * smean M k (fun X => T X*posS' (S X)) = _ at h
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hd : S J.1-S (swapRow J) = δ J := exchange_pair_score_difference M k c hJ
  simp only [derivativeResidual,hd,δ₂,centeredSquared]
  dsimp only [swapRow]
  ring

/-- Pointwise bounds for the normalized slice errors. The terms depending
on the row enter only through the crossing event or the odd derivative. -/
theorem stein_exchange_pointwise (M : Finset α) (k : ℕ) (c : α → ℝ)
    {J : Finset α × α × α} (hJ : J ∈ trip M k) :
    let a := sumScore c J.1
    let b := sumScore c (swapRow J)
    let D := c J.2.1-c J.2.2
    |trapezoidResidual a b| ≤ (3/2)*steinCurvature*|D|^4 + |D|^3*(if |a| ≤ |D| then 1 else 0) ∧
      |derivativeResidual a b| ≤ 2*steinCurvature*|D|^2 + |D| *(if |a| ≤ |D| then 1 else 0) := by
  intro a b D
  have hd : a-b = D := exchange_pair_score_difference M k c hJ
  have hdr : |b-a| = |D| := by rw [abs_sub_comm,hd]
  have hT := posS_trapezoid_remainder a b
  rw [hdr] at hT
  have hP := posS'_remainder a b
  rw [hdr] at hP
  constructor
  · unfold trapezoidResidual
    rw [abs_mul,hd]
    have heq : posS a-posS b-D*(posS' a+posS' b)/2 =
        -(posS b-posS a-(b-a)*(posS' a+posS' b)/2) := by rw [← hd]; ring
    rw [heq,abs_neg]
    exact (mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans_eq (by ring)
  · unfold derivativeResidual
    have heq : posS' a-posS' b-(a-b)*posSteinSecond a =
        -(posS' b-posS' a-(b-a)*posSteinSecond a) := by ring
    rw [heq,abs_neg]
    exact hP

/-- Absolute error from the last variance correction in the normalized
positive-part equation. -/
theorem stein_variance_correction_bound (M : Finset α) (k : ℕ)
    (hk : k < M.card) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1) :
    |smean M k (fun X => ((sumScore c X)^2-1)*posS' (sumScore c X))| ≤ 1 := by
  have hsq : smean M k (fun X => (sumScore c X)^2) = 1 :=
    (smean_sq' hk.le hc).trans hvar
  have hf : smean M k (fun X => (2/5 : ℝ)*((sumScore c X)^2+1)) = 4/5 := by
    rw [smean_mul_left,smean_add,hsq,smean_const hk.le]
    norm_num
  have h := abs_expect_le (M.powersetCard k)
    (fun X => ((sumScore c X)^2-1)*posS' (sumScore c X))
  change |smean M k _| ≤ smean M k _ at h
  refine h.trans ((smean_mono (M := M) (k := k) (g := fun X => (2/5 : ℝ)*
    ((sumScore c X)^2+1)) (fun X _ _ => ?_)).trans (hf.trans_le (by norm_num)))
  rw [abs_mul]
  have hL : |(sumScore c X)^2-1| ≤ (sumScore c X)^2+1 := by
    have h := abs_sub ((sumScore c X)^2) (1:ℝ)
    rwa [abs_of_nonneg (sq_nonneg (sumScore c X)), abs_one] at h
  have hR := abs_posS'_le (sumScore c X)
  rw [mul_comm (2/5 : ℝ)]
  exact mul_le_mul hL (by norm_num at hR ⊢; exact hR) (abs_nonneg _) (by positivity)


private theorem exchange_mean_abs_bound (M : Finset α) (k : ℕ)
    (hw : 0 ≤ tripW M k) (F E : (Finset α × α × α) → ℝ) (h : ∀ J ∈ trip M k, |F J| ≤ E J) :
    |∑ J ∈ trip M k, tripW M k*F J| ≤ ∑ J ∈ trip M k, tripW M k*E J := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h J hJ) hw

/-- Finite positive-part error with the row dependence isolated in the
conditional crossing probability and the conditional odd mean. The two
exchange moments here involve only the exchanged labels. -/
theorem slice_posPart_conditional_error (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hvar : vfac M k * ∑ x ∈ M, c x^2 = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hcross : ∀ x ∈ M, ∀ y ∈ M.erase x,
      smean ((M.erase x).erase y) (k-1) (fun Z =>
        if |sumScore c (insert x Z)| ≤ |c x-c y| then (1:ℝ) else 0) ≤ ε)
    (hodd : ∀ x ∈ M, ∀ y ∈ M.erase x,
      |smean ((M.erase x).erase y) (k-1) (fun Z => posSteinSecond (sumScore c (insert x Z)))| ≤ ε) :
    let B₃ := ∑ J ∈ trip M k, tripW M k * (|c J.2.1|+|c J.2.2|)^3
    let B₄ := ∑ J ∈ trip M k, tripW M k * (|c J.2.1|+|c J.2.2|)^4
    |smean M k (fun X => max (sumScore c X) 0) - phi 0| ≤
      (3*steinCurvature*B₄+3*ε*B₃)/(2*slam M k)+1/(M.card : ℝ) := by
  intro B₃ B₄
  let S := sumScore c
  let δ (J : Finset α × α × α) := c J.2.1-c J.2.2
  let δ₂ (J : Finset α × α × α) := (c J.2.1)^2-(c J.2.2)^2
  let A (J : Finset α × α × α) := |c J.2.1|+|c J.2.2|
  let W := tripW M k
  let crossing (X : Finset α) (x y : α) := if |S X| ≤ |c x-c y| then (1:ℝ) else 0
  let R := ∑ J ∈ trip M k, W*trapezoidResidual (S J.1) (S (swapRow J))
  let R₂ := ∑ J ∈ trip M k, W*(δ₂ J*derivativeResidual (S J.1) (S (swapRow J)))
  let Q := ∑ J ∈ trip M k, W*(δ₂ J * δ J * posSteinSecond (S J.1))
  have hA (J) : 0 ≤ A J := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hδ (J) : |δ J| ≤ A J := abs_sub _ _
  have hδ₂ (J) : |δ₂ J| ≤ A J * |δ J| := by
    change |(c J.2.1)^2-(c J.2.2)^2| ≤ _
    rw [show c J.2.1^2-c J.2.2^2 = (c J.2.1+c J.2.2)*δ J by dsimp [δ]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  have hW : 0 ≤ W := by
    have hNK : (k:ℝ) < M.card := by exact_mod_cast hk
    unfold W tripW
    positivity
  have hcross' (w : α → α → ℝ) (hw : ∀ x y, 0 ≤ w x y) :
      ∑ J ∈ trip M k, W*(w J.2.1 J.2.2*crossing J.1 J.2.1 J.2.2) ≤
        ε*∑ J ∈ trip M k, W*w J.2.1 J.2.2 := by
    have h := exchange_conditional_error M k hk₀ crossing w ε (fun x hx y hy =>
      (abs_of_nonneg (smean_nonneg fun _ _ _ => by unfold crossing; split_ifs <;> norm_num)).le.trans
        (hcross x hx y hy))
    simp_rw [abs_of_nonneg (hw _ _)] at h
    calc
      _ = W*(∑ J ∈ trip M k, w J.2.1 J.2.2*crossing J.1 J.2.1 J.2.2) := by rw [mul_sum]
      _ ≤ W*(ε*∑ J ∈ trip M k, w J.2.1 J.2.2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hW
      _ = _ := by rw [mul_left_comm W ε, mul_sum]
  have hR : |R| ≤ (3/2)*steinCurvature*B₄+ε*B₃ := by
    refine (exchange_mean_abs_bound M k hW _ (fun J =>
        (3/2)*steinCurvature*(A J)^4+(A J)^3*crossing J.1 J.2.1 J.2.2) (fun J hJ => ?_)).trans ?_
    · refine (stein_exchange_pointwise M k c hJ).1.trans ?_
      change (3/2)*steinCurvature*|δ J|^4+|δ J|^3*crossing J.1 J.2.1 J.2.2 ≤ _
      have hc₀ : 0 ≤ crossing J.1 J.2.1 J.2.2 := by unfold crossing; split_ifs <;> norm_num
      have hc' := steinCurvature_nonneg
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hδ J) 4)
        (by positivity)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hδ J) 3) hc₀)
    · change (∑ J ∈ trip M k, W*((3/2)*steinCurvature*(A J)^4+
          (A J)^3*crossing J.1 J.2.1 J.2.2)) ≤ _
      simp_rw [mul_add, sum_add_distrib, mul_left_comm W ((3/2)*steinCurvature), ← mul_sum]
      have h4 : W*(∑ J ∈ trip M k, (A J)^4) = B₄ := by rw [mul_sum]
      have h3 := hcross' (fun x y => (|c x|+|c y|)^3) (fun _ _ => by positivity)
      change _ ≤ ε*B₃ at h3
      rw [← mul_sum] at h3
      rw [h4]
      exact add_le_add_right h3 _
  have hQ : |Q| ≤ ε*B₃ := by
    have h := exchange_conditional_error M k hk₀ (fun X _ _ => posSteinSecond (S X))
      (fun x y => (c x^2-c y^2)*(c x-c y)) ε hodd
    have he : Q = W * ∑ J ∈ trip M k, δ₂ J*δ J*posSteinSecond (S J.1) := by rw [mul_sum]
    rw [he,abs_mul,abs_of_nonneg hW]
    refine (mul_le_mul_of_nonneg_left h hW).trans ?_
    rw [mul_left_comm W ε, mul_sum]
    apply mul_le_mul_of_nonneg_left _ hε
    change ∑ J ∈ trip M k, W*|δ₂ J*δ J| ≤ ∑ J ∈ trip M k, W*(A J)^3
    apply sum_le_sum
    intro J _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hδ₂ J) (abs_nonneg _)).trans ?_) hW
    calc
      _ = A J*|δ J|^2 := by ring
      _ ≤ A J*(A J)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hδ J) 2) (hA J)
      _ = _ := by ring
  have hR₂ : |R₂| ≤ 2*steinCurvature*B₄+ε*B₃ := by
    refine (exchange_mean_abs_bound M k hW _ (fun J =>
        2*steinCurvature*(A J)^4+(A J)^3*crossing J.1 J.2.1 J.2.2) (fun J hJ => ?_)).trans ?_
    · rw [abs_mul]
      have hc₀ : 0 ≤ crossing J.1 J.2.1 J.2.2 := by unfold crossing; split_ifs <;> norm_num
      have hκ := steinCurvature_nonneg
      have h := (stein_exchange_pointwise M k c hJ).2
      change _ ≤ 2*steinCurvature*|δ J|^2+|δ J| * crossing J.1 J.2.1 J.2.2 at h
      refine (mul_le_mul (hδ₂ J) h (abs_nonneg _) (mul_nonneg (hA J) (abs_nonneg _))).trans ?_
      calc
        _ = (2*steinCurvature*A J)*|δ J|^3 + A J*|δ J|^2*crossing J.1 J.2.1 J.2.2 := by ring
        _ ≤ (2*steinCurvature*A J)*(A J)^3 + A J*(A J)^2*crossing J.1 J.2.1 J.2.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hδ J) 3)
            (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hδ J) 2) (hA J)) hc₀)
        _ = _ := by ring
    · change (∑ J ∈ trip M k, W*(2*steinCurvature*(A J)^4+
          (A J)^3*crossing J.1 J.2.1 J.2.2)) ≤ _
      simp_rw [mul_add,sum_add_distrib,mul_left_comm W (2*steinCurvature),← mul_sum]
      have h4 : W*(∑ J ∈ trip M k, (A J)^4) = B₄ := by rw [mul_sum]
      have h3 := hcross' (fun x y => (|c x|+|c y|)^3) (fun _ _ => by positivity)
      change _ ≤ ε*B₃ at h3
      rw [← mul_sum] at h3
      rw [h4]
      exact add_le_add_right h3 _
  have hM : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hNK : (k:ℝ) < M.card := by exact_mod_cast hk
  have hslam : 0 < 2*slam M k := mul_pos (by norm_num) (by unfold slam; positivity)
  have hT := normalized_positive_part_error M k hk₀ hk c hc hvar
  have hT₂ := squared_score_stein_identity M k hk₀ hk c
  let ξ := smean M k (fun X => sumScore (centeredSquared M c) X * posS' (S X))
  change 2*slam M k * ξ = Q+R₂ at hT₂
  have hξ : |ξ| ≤ (2*steinCurvature*B₄+2*ε*B₃)/(2*slam M k) := by
    rw [le_div_iff₀ hslam, mul_comm]
    have hh := abs_add_le Q R₂
    rw [← hT₂,abs_mul,abs_of_pos hslam] at hh
    linarith only [hh,hQ,hR₂]
  let p := (k:ℝ)/M.card
  have hp : 0 ≤ p := div_nonneg hK.le hM.le
  have hp' : p ≤ 1 := (div_le_one hM).mpr hNK.le
  have hα : |(1-2*p)/2| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hp'],by linarith only [hp]⟩) (by norm_num)
  change _ = -R/(2*slam M k) - (1-2*p)/2*ξ -
    smean M k (fun X => ((S X)^2-1)*posS' (S X))/M.card at hT
  rw [hT]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_sub _ _) _).trans ?_
  rw [abs_div,abs_neg,abs_of_pos hslam,abs_mul,abs_div (smean M k _) (M.card : ℝ),abs_of_pos hM]
  have hsmall := stein_variance_correction_bound M k hk c hc hvar
  have hB₃ : 0 ≤ B₃ := sum_nonneg fun J _ => mul_nonneg hW (pow_nonneg (hA J) _)
  have hB₄ : 0 ≤ B₄ := sum_nonneg fun J _ => mul_nonneg hW (pow_nonneg (hA J) _)
  have hκ := steinCurvature_nonneg
  calc
    _ ≤ ((3/2)*steinCurvature*B₄+ε*B₃)/(2*slam M k) +
        (1/2)*((2*steinCurvature*B₄+2*ε*B₃)/(2*slam M k))+1/(M.card : ℝ) :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right hR hslam.le)
        (mul_le_mul hα hξ (abs_nonneg _) (by norm_num))) (div_le_div_of_nonneg_right hsmall hM.le)
    _ ≤ _ := by
      apply add_le_add_left
      rw [← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ hslam.le
      linarith only [mul_nonneg hκ hB₄,mul_nonneg hε hB₃]


/-- The normalized exchange moments are bounded by the coefficient
moments, with constants independent of the population and sampling rate. -/
theorem slice_exchange_moment_bound (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (c : α → ℝ) (j : ℕ) :
    (∑ J ∈ trip M k, tripW M k * (|c J.2.1|+|c J.2.2|)^j)/(2*slam M k) ≤
      (2:ℝ)^(j-1)*vfac M k*(∑ x ∈ M, |c x|^j) := by
  have hN : (1:ℝ) < M.card := by exact_mod_cast (show 1 < M.card by omega)
  have hK : (0:ℝ)<k := by exact_mod_cast hk₀
  have hKN : (k:ℝ)<M.card := by exact_mod_cast hk
  have hW : 0 ≤ tripW M k := by unfold tripW; positivity
  have hslam : 0 < slam M k := by unfold slam; positivity
  have hC : 0 ≤ ∑ x ∈ M, |c x|^j := sum_nonneg fun _ _ => by positivity
  let A : ℝ := (2:ℝ)^(j-1)
  have h0 : 0 ≤ A := by positivity
  calc
    _ ≤ (∑ J ∈ trip M k, tripW M k*(A*(|c J.2.1|^j+|c J.2.2|^j)))/(2*slam M k) :=
      div_le_div_of_nonneg_right (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
        (add_pow_le (abs_nonneg _) (abs_nonneg _) j) hW) (by positivity)
    _ = A*(2/(M.card : ℝ)*(∑ x ∈ M, |c x|^j))/(2*slam M k) := by
      simp_rw [mul_left_comm (tripW M k) A, ← mul_sum]
      rw [mul_sum, exchange_label_pair_mean M k hk₀ hk (fun x => |c x|^j)]
    _ = A*((M.card:ℝ)-k)*(k:ℝ)/((M.card:ℝ)^2)*(∑ x ∈ M, |c x|^j) := by
      rw [slam]
      field_simp
    _ ≤ A*vfac M k*(∑ x ∈ M, |c x|^j) := by
      rw [vfac]
      have he : A*((M.card:ℝ)-k)*(k:ℝ)/((M.card:ℝ)^2) =
          A*((k:ℝ)*((M.card:ℝ)-k))/((M.card:ℝ)^2) := by ring
      rw [he, mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ h0
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith only [show 0 ≤ (M.card:ℝ) by positivity]

end
end Location
