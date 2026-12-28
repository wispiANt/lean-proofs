module

public import Joined.StoppedDyadicMaximal

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- On paths where the conditional drift and variance bounds remain
active, a stopped traversal has relative error bounded by the drift
and fourth-root variance thresholds, outside the dyadic exceptional
probability. -/
theorem finite_predictable_stopped_traversal {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x ≤ 1)
    (τ t : Ω → ℕ) (hTime : ∀ x, τ x ≤ t x ∧ t x ≤ N)
    (η : ℝ) (hη : 0 < η)
    (h : ℕ → Ω → H) (good : ℕ → H → Prop) (F d : ℕ → Ω → ℝ) (μ : ℕ → H → ℝ)
    (hStop : ∀ i < N, ∀ x y, h i x = h i y → τ x ≤ i → τ x = τ y)
    (hHistory : ∀ i ≤ N, ∀ x y, h i x = h i y → ∀ j < i,
      h j x = h j y ∧ d j x = d j y)
    (hStep : ∀ i < N, ∀ x, F (i+1) x-F i x = d i x+μ i (h i x))
    (hDrift : ∀ i < N, ∀ y, good i y → |μ i y| ≤ η)
    (hMean : ∀ i < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*d i x) = 0)
    (hSecond : ∀ i < N, ∀ y, good i y →
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(d i x)^2) ≤
        η*∑ x ∈ univ.filter (fun x => h i x = y), w x) :
    (∑ x, if (∀ i ∈ Ico (τ x) (t x), good i (h i x)) ∧
      (η+η^(1/4 : ℝ))*((t x-τ x : ℕ) : ℝ) < |F (t x) x-F (τ x) x|
      then w x else 0) ≤ 4*Real.sqrt η := by
  classical
  let active (j i : ℕ) (y : H) :=
    good i y ∧ ∃ x, h i x = y ∧ (τ x ≤ i ∧ i < τ x+2^(j+1))
  have hGate (j i : ℕ) (hi : i < N) (x : Ω) :
      active j i (h i x) ↔ good i (h i x) ∧ τ x ≤ i ∧ i < τ x+2^(j+1) := by
    constructor
    · rintro ⟨hg,z,hz,hT,hE⟩
      have ht' := hStop i hi z x hz hT
      exact ⟨hg,ht' ▸ hT,ht' ▸ hE⟩
    · rintro ⟨hg,hT,hE⟩
      exact ⟨hg,x,rfl,hT,hE⟩
  letI (j i : ℕ) (y : H) : Decidable (active j i y) := Classical.propDecidable _
  let E (x : Ω) := ∃ j < N, ∃ i ≤ N, (2 : ℝ)^j*η^(1/4 : ℝ) ≤
    |∑ k ∈ range i, if active j k (h k x) then d k x else 0|
  have H := finite_stopped_dyadic_maximal N N w hw hw₁ τ η hη h active d
    (fun j _ i hi x hx => ((hGate j i hi x).mp hx).2) hHistory hMean
    (fun _ _ i hi y hy => hSecond i hi y hy.1)
  have hGood (x : Ω) (hg : ∀ i ∈ Ico (τ x) (t x), good i (h i x)) (hE : ¬E x) :
      |F (t x) x-F (τ x) x| ≤ (η+η^(1/4 : ℝ))*((t x-τ x : ℕ) : ℝ) := by
    let ℓ := t x-τ x
    by_cases ht' : t x = τ x
    · simp [ht']
    let j := ℓ.log2
    have hℓ : 0 < ℓ := by have := (hTime x).1; omega
    have hj : j < N := (Nat.log2_lt hℓ.ne').mpr
      ((show ℓ ≤ N by have := hTime x; omega).trans_lt Nat.lt_two_pow_self)
    have hUpper : ℓ < 2^(j+1) := Nat.lt_log2_self
    have hLower : 2^j ≤ ℓ := Nat.log2_self_le hℓ.ne'
    have hAct (k : ℕ) (hk : k ∈ range (t x)) : active j k (h k x) ↔ k ∈ Ico (τ x) (t x) := by
      have hk' := mem_range.mp hk
      rw [hGate j k (hk'.trans_le (hTime x).2) x]
      constructor
      · rintro ⟨_,hτk,_⟩
        exact mem_Ico.mpr ⟨hτk,hk'⟩
      · intro he
        exact ⟨hg k he,(mem_Ico.mp he).1,by omega⟩
    have hSum :
        (∑ k ∈ range (t x), if active j k (h k x) then d k x else 0) =
          ∑ k ∈ Ico (τ x) (t x), d k x := by
      rw [← sum_filter (s := range (t x)) (p := fun k => active j k (h k x)) (f := fun k => d k x)]
      congr 1
      ext k
      simp only [mem_filter]
      exact ⟨fun hk => (hAct k hk.1).mp hk.2,
        fun hk => ⟨mem_range.mpr (mem_Ico.mp hk).2,(hAct k (mem_range.mpr (mem_Ico.mp hk).2)).mpr hk⟩⟩
    have hTail : |∑ k ∈ Ico (τ x) (t x), d k x| ≤ (ℓ : ℝ)*η^(1/4 : ℝ) := by
      have H₀ := lt_of_not_ge (fun ht => hE ⟨j,hj,t x,(hTime x).2,ht⟩)
      rw [hSum] at H₀
      exact H₀.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLower) (Real.rpow_nonneg hη.le _))
    have hμ : |∑ k ∈ Ico (τ x) (t x), μ k (h k x)| ≤ (ℓ : ℝ)*η := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ Ico (τ x) (t x), η := sum_le_sum fun k hk =>
          hDrift k ((mem_Ico.mp hk).2.trans_le (hTime x).2) (h k x) (hg k hk)
        _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    rw [← sum_Ico_sub (fun i => F i x) (hTime x).1,
      sum_congr rfl (fun i hi => hStep i ((mem_Ico.mp hi).2.trans_le (hTime x).2) x),sum_add_distrib]
    exact (abs_add_le _ _).trans ((add_le_add hTail hμ).trans_eq (by unfold ℓ; ring))
  refine (sum_le_sum (fun x _ => ?_)).trans H
  split_ifs with hP hE hE
  · exact le_rfl
  · have hE' : ¬ E x := by simpa only [E] using hE
    exact False.elim (not_lt_of_ge (hGood x hP.1 hE') hP.2)
  · exact hw x
  · exact le_rfl

end WindowRanks
