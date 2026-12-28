module

public import Joined.MergerSurvivalFactors

@[expose] public section

open Finset WindowRanks
open scoped BigOperators

namespace WindowTree

private theorem merger_survival_variance_nonneg {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (i : ℤ) : 0 ≤ cutoffSurvivalVariance w X i := by
  let t := ∑ x, if i ≤ X x then w x else 0
  have h₀ : 0 ≤ t := sum_nonneg fun x _ => by split_ifs <;> simp [hw x]
  have h₁ : t ≤ 1 := by
    rw [← hw₁]
    apply sum_le_sum
    intro x _
    split_ifs <;> simp [hw x]
  exact mul_nonneg h₀ (sub_nonneg.mpr h₁)

set_option maxHeartbeats 700000 in
/-- The two weighted survival factors give one power of the common
clip width. The estimate retains the actual centered moments in both
coordinates, including at scales smaller than one rank. -/
theorem merger_mixed_survival_factor {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (w : Ω → ℝ) (w' : Ω' → ℝ) (X : Ω → ℤ) (Y : Ω' → ℤ)
    (lo hi lo' hi' : ℤ) (μ ν u p q R : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ hi) (hlo' : (lo' : ℝ) ≤ ν) (hhi' : ν ≤ hi')
    (hR₁ : 2+(hi : ℝ)-lo ≤ R) (hR₂ : 2+(hi' : ℝ)-lo' ≤ R)
    (hu : 1 ≤ u) (hup : u < p) (hpq : p.HolderConjugate q)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x)
    (hn : ∑ x, w x = 1) (hn' : ∑ x, w' x = 1) :
    let A := cutoffSurvivalVariance w X
    let B := cutoffSurvivalVariance w' Y
    let v := (u-1)*(q/p)
    let M := ∑ x, w x*|(X x : ℝ)-μ|^u
    let N := ∑ x, w' x*|(Y x : ℝ)-ν|^u
    (∑ i ∈ Icc lo hi, (1+|(i : ℝ)-μ|)^(u-1)*(A i)^(1/q : ℝ)) *
        (∑ j ∈ Icc lo' hi', (B j)^(1/p : ℝ)) ≤
      (2*3^(u-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N) := by
  intro A B v M N
  have hR : 0 < R := by linarith
  have hv : v < 1 := by
    have he : (p-1)*(q/p)=1 := by
      rw [← mul_div_assoc,hpq.sub_one_mul_conj,div_self hpq.pos.ne']
    exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hup 1)
      (div_pos hpq.symm.pos hpq.pos)).trans_eq he
  have h1v : 0 < 1-v := by linarith
  have hM : 0 ≤ M := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN : 0 ≤ N := sum_nonneg fun x _ => mul_nonneg (hw' x) (Real.rpow_nonneg (abs_nonneg _) _)
  let c : ℝ := 2*3^(u-1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hα : 0 < 1/q := by have := hpq.symm.pos; positivity
  have hβ : 0 < 1/p := by have := hpq.pos; positivity
  have hinv : 1/q+1/p=1 := by simpa only [one_div] using hpq.symm.inv_add_inv_eq_one
  have hexp : u*(1/p)+(1-v)*(1/q)=1 := by
    have he : v*(1/q) = (u-1)*(1/p) := by
      dsimp [v]
      field_simp [hpq.pos.ne',hpq.symm.pos.ne']
    nlinarith only [he,hinv]
  have hf := (merger_rank_survival_factors w X lo hi μ u p q hlo hhi hu hup hpq hw hn).1
  have hg := (merger_rank_survival_factors w' Y lo' hi' ν u p q hlo' hhi' hu hup hpq hw' hn').2
  have hf' : (∑ i ∈ Icc lo hi, (1+|(i : ℝ)-μ|)^(u-1)*(A i)^(1/q : ℝ)) ≤
      (c*M)^(1/q : ℝ)*R^(u*(1/p)) := by
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (mul_nonneg hc hM) _))
    rw [Real.rpow_mul hR.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hβ.le
  have hg' : (∑ i ∈ Icc lo' hi', (B i)^(1/p : ℝ)) ≤
      (c*N)^(1/p : ℝ)*(2/(1-v))^(1/q : ℝ)*R^((1-v)*(1/q)) := by
    change _ ≤ (c*N)^(1/p : ℝ)*_ *_
    refine hg.trans ?_
    rw [show 2* (2+(hi' : ℝ)-lo')^(1-v)/(1-v) =
        (2/(1-v))*(2+(hi' : ℝ)-lo')^(1-v) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith)]
    change (c*N)^(1/p : ℝ)*((2/(1-v))^(1/q : ℝ)*(2+(hi' : ℝ)-lo')^((1-v)*(1/q))) ≤ _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by linarith) hR₂ (mul_nonneg h1v.le hα.le)
  have hyoung : M^(1/q : ℝ)*N^(1/p : ℝ) ≤ M+N := by
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hM (1/q))
      (Real.rpow_nonneg hN (1/p)) hpq.symm
    rw [← Real.rpow_mul hM,← Real.rpow_mul hN,one_div_mul_cancel hpq.pos.ne',
      one_div_mul_cancel hpq.symm.pos.ne',Real.rpow_one,Real.rpow_one] at hy
    refine hy.trans (add_le_add ?_ ?_)
    · exact (div_le_iff₀ hpq.symm.pos).mpr
        (le_mul_of_one_le_right hM hpq.symm.lt.le)
    · exact (div_le_iff₀ hpq.pos).mpr
        (le_mul_of_one_le_right hN hpq.lt.le)
  have hsum₀ : 0 ≤ ∑ i ∈ Icc lo' hi', (B i)^(1/p : ℝ) :=
    sum_nonneg fun i _ => Real.rpow_nonneg (merger_survival_variance_nonneg w' Y hw' hn' i) _
  calc
    _ ≤ ((c*M)^(1/q : ℝ)*R^(u*(1/p))) *
        ((c*N)^(1/p : ℝ)*(2/(1-v))^(1/q : ℝ)*R^((1-v)*(1/q))) :=
      mul_le_mul hf' hg' hsum₀ (by positivity)
    _ = (c^(1/q : ℝ)*c^(1/p : ℝ))*(2/(1-v))^(1/q : ℝ) *
        (R^(u*(1/p))*R^((1-v)*(1/q))) * (M^(1/q : ℝ)*N^(1/p : ℝ)) := by
      rw [Real.mul_rpow hc hM,Real.mul_rpow hc hN]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add' hc,hinv,Real.rpow_one,
        ← Real.rpow_add hR,hexp,Real.rpow_one]
      · exact mul_le_mul_of_nonneg_left hyoung (by positivity)
      all_goals linarith


set_option maxHeartbeats 700000 in
/-- Sum a power-test correction when the two directional overlap
bounds are available. The common clip width appears linearly. -/
theorem merger_weighted_rank_error {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (w : Ω → ℝ) (w' : Ω' → ℝ) (X : Ω → ℤ) (Y : Ω' → ℤ)
    (lo hi lo' hi' : ℤ) (μ ν u p q R D E : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ hi) (hlo' : (lo' : ℝ) ≤ ν) (hhi' : ν ≤ hi')
    (hR₁ : 2+(hi : ℝ)-lo ≤ R) (hR₂ : 2+(hi' : ℝ)-lo' ≤ R)
    (hu : 1 ≤ u) (hup : u < p) (hpq : p.HolderConjugate q)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x)
    (hn : ∑ x, w x = 1) (hn' : ∑ x, w' x = 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (φ Δ : ℤ → ℤ → ℝ) :
    let S := Icc lo hi
    let T := Icc lo' hi'
    let A := cutoffSurvivalVariance w X
    let B := cutoffSurvivalVariance w' Y
    let F (i : ℤ) := (1+|(i : ℝ)-μ|)^(u-1)
    let G (j : ℤ) := (1+|(j : ℝ)-ν|)^(u-1)
    let v := (u-1)*(q/p)
    let M := ∑ x, w x*|(X x : ℝ)-μ|^u
    let N := ∑ x, w' x*|(Y x : ℝ)-ν|^u
    (∀ i ∈ S, ∀ j ∈ T, |φ i j| ≤ E*(F i+G j)) →
    (∀ i ∈ S, ∀ j ∈ T,
      |Δ i j| ≤ D*(A i)^(1/q : ℝ)*(B j)^(1/p : ℝ) ∧
      |Δ i j| ≤ D*(B j)^(1/q : ℝ)*(A i)^(1/p : ℝ)) →
    |∑ i ∈ S, ∑ j ∈ T, φ i j*Δ i j| ≤
      2*E*D*((2*3^(u-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N)) := by
  intro S T A B F G v M N hφ hΔ
  let c := (2*3^(u-1))*(2/(1-v))^(1/q : ℝ)*R*(M+N)
  have hf (i : ℤ) : 0 ≤ F i := by dsimp only [F]; positivity
  have hg (j : ℤ) : 0 ≤ G j := by dsimp only [G]; positivity
  have h₁ : (∑ i ∈ S, F i*(A i)^(1/q : ℝ))*(∑ j ∈ T, (B j)^(1/p : ℝ)) ≤ c :=
    merger_mixed_survival_factor w w' X Y lo hi lo' hi' μ ν u p q R
      hlo hhi hlo' hhi' hR₁ hR₂ hu hup hpq hw hw' hn hn'
  have h₂ : (∑ j ∈ T, G j*(B j)^(1/q : ℝ))*(∑ i ∈ S, (A i)^(1/p : ℝ)) ≤ c := by
    have he := merger_mixed_survival_factor w' w Y X lo' hi' lo hi ν μ u p q R
      hlo' hhi' hlo hhi hR₂ hR₁ hu hup hpq hw' hw hn' hn
    change _ ≤ (2*3^(u-1))*(2/(1-v))^(1/q : ℝ)*R*(N+M) at he
    simpa only [c,add_comm N M] using he
  let F₁ (i : ℤ) := F i*(A i)^(1/q : ℝ)
  let A₁ (i : ℤ) := (A i)^(1/p : ℝ)
  let G₁ (j : ℤ) := G j*(B j)^(1/q : ℝ)
  let B₁ (j : ℤ) := (B j)^(1/p : ℝ)
  have hpoint (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ T) :
      |φ i j*Δ i j| ≤ E*D*(F₁ i*B₁ j+A₁ i*G₁ j) := by
    rw [abs_mul]
    calc
      _ ≤ E*(F i+G j)*|Δ i j| :=
        mul_le_mul_of_nonneg_right (hφ i hi j hj) (abs_nonneg _)
      _ = E*(F i*|Δ i j|+G j*|Δ i j|) := by ring
      _ ≤ E*(F i*(D*(A i)^(1/q : ℝ)*(B j)^(1/p : ℝ))+
            G j*(D*(B j)^(1/q : ℝ)*(A i)^(1/p : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hΔ i hi j hj).1 (hf i))
          (mul_le_mul_of_nonneg_left (hΔ i hi j hj).2 (hg j))) hE
      _ = _ := by dsimp only [F₁,A₁,G₁,B₁]; ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, |φ i j*Δ i j| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, E*D*(F₁ i*B₁ j+A₁ i*G₁ j) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hpoint i hi j hj
    _ = E*D*((∑ i ∈ S, F₁ i)*(∑ j ∈ T, B₁ j)+(∑ j ∈ T, G₁ j)*(∑ i ∈ S, A₁ i)) := by
      simp only [← mul_sum,sum_add_distrib,← sum_mul]
      ring
    _ ≤ _ := by
      calc
        _ ≤ E*D*(c+c) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
        _ = _ := by change _ = 2*E*D*c; ring

end WindowTree
