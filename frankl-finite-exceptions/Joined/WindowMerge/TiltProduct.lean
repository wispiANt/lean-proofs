module

public import Joined.WindowMerge.LogExchangeError
public import Joined.WindowMerge.TiltedDensityExchange

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The expansion counts changed endpoints, allowing both changes to
hit the same pair. It also covers opposite-signed position swaps. -/
theorem tilt_product_expansion {ι : Type*} (T : Finset ι) (x d : ι → ℝ) (u : ℝ)
    (_hu : 0 ≤ u) (hu' : u ≤ 1/2) (hx : ∀ i ∈ T, |x i| ≤ u)
    (hsmall : (∑ i ∈ T, |d i|) ≤ 1/4) :
    let R := (∏ i ∈ T, (1+x i-d i))/(∏ i ∈ T, (1+x i))
    let D := ∑ i ∈ T, |d i|
    |R-1| ≤ 4*D ∧ |R-(1-∑ i ∈ T, d i)| ≤ 2*u*D+4*D^2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi] at hsmall
    let D := ∑ j ∈ T, |d j|
    let R := (∏ j ∈ T, (1+x j-d j))/(∏ j ∈ T, (1+x j))
    let r := oneChangedTiltFactor (x i) (d i)
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hd : 0 ≤ |d i| := abs_nonneg _
    change |d i|+D ≤ 1/4 at hsmall
    have hxi := hx i (Finset.mem_insert_self _ _)
    have hxt j hj := hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨h₁,h₂⟩ := ih hxt (by change D ≤ 1/4; linarith)
    change |R-1| ≤ 4*D at h₁
    change |R-(1-∑ j ∈ T, d j)| ≤ 2*u*D+4*D^2 at h₂
    have hR : |R| ≤ 2 := by
      have ht := abs_add_le (R-1) 1
      rw [sub_add_cancel,abs_one] at ht
      linarith
    have hr : |r-1| ≤ 2*|d i| := one_changed_tilt_factor_deviation _ _ (hxi.trans hu')
    have her : |r-(1-d i)| ≤ 2*u*|d i| :=
      (one_changed_tilt_factor_error _ _ (hxi.trans hu')).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi (by norm_num)) hd)
    have hprod : |(r-1)*R| ≤ 2*|d i| *2 := by
      rw [abs_mul]
      exact mul_le_mul hr hR (abs_nonneg _) (by positivity)
    have hm : |(r-1)*(R-1)| ≤ 2*|d i| *(4*D) := by
      rw [abs_mul]
      exact mul_le_mul hr h₁ (abs_nonneg _) (by positivity)
    simp only [Finset.prod_insert hi,Finset.sum_insert hi, mul_div_mul_comm]
    change |r*R-1| ≤ 4*(|d i|+D) ∧
      |r*R-(1-(d i+∑ j ∈ T, d j))| ≤ 2*u*(|d i|+D)+4*(|d i|+D)^2
    constructor
    · rw [show r*R-1=(r-1)*R+(R-1) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hprod h₁).trans_eq (by ring))
    · rw [show r*R-(1-(d i+∑ j ∈ T, d j)) =
        (r-1)*(R-1)+(r-(1-d i))+(R-(1-∑ j ∈ T, d j)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add hm her)) h₂).trans ?_)
      nlinarith only [sq_nonneg |d i|]


/-- Conditional mark probability by exchanging labels in a single
fiber. Zero-weight outcomes may have arbitrary marked sets. -/
theorem marked_fiber_probability {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (M : Ω → Finset α) (S : Finset α) (i : α) (k : ℕ) (ε : ℝ)
    (hi : i ∈ S) (hn : ∑ p, w p = 1)
    (hs : ∀ p, w p ≠ 0 → M p ⊆ S ∧ (M p).card = k)
    (hswap : ∀ j ∈ S, ∃ e : Ω ≃ Ω, ∀ p, (j ∈ M (e p) ↔ i ∈ M p) ∧
      (1-ε)*w p ≤ w (e p) ∧ w (e p) ≤ (1+ε)*w p) :
    let P := ∑ p, if i ∈ M p then w p else 0
    |P-(k:ℝ)/S.card| ≤ ε*P := by
  intro P
  let A (j : α) := ∑ p, if j ∈ M p then w p else 0
  have ht : (∑ j ∈ S, A j) = k := by
    unfold A
    rw [Finset.sum_comm]
    calc
      _ = ∑ p, (k:ℝ)*w p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hz : w p = 0
        · simp [hz]
        obtain ⟨hsub,hcard⟩ := hs p hz
        rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsub,Finset.sum_const,hcard,nsmul_eq_mul]
      _ = _ := by rw [← Finset.mul_sum,hn,mul_one]
  have hj j (h : j ∈ S) : (1-ε)*P ≤ A j ∧ A j ≤ (1+ε)*P := by
    obtain ⟨e,he⟩ := hswap j h
    unfold A P
    rw [← Equiv.sum_comp e (fun p => if j ∈ M p then w p else 0),Finset.mul_sum,Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro p _
      simp only [(he p).1]
      split
      · exact (he p).2.1
      · simp
    · apply Finset.sum_le_sum
      intro p _
      simp only [(he p).1]
      split
      · exact (he p).2.2
      · simp
  have hcard : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have h₁ := Finset.sum_le_sum fun j h => (hj j h).1
  have h₂ := Finset.sum_le_sum fun j h => (hj j h).2
  rw [ht,Finset.sum_const,nsmul_eq_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith only [h₁,h₂]


/-- Pass from the actual marked mass to its uniform value while
retaining the score difference in the logarithmic error. -/
theorem log_density_exchange_bound (A B q m m₀ u : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hu : u ≤ 1/64) (hq : |q| ≤ u)
    (hm : 0 ≤ m) (hm₀ : m₀ ∈ Set.Icc (0:ℝ) 2)
    (hmark : |m-m₀| ≤ 8*u*m)
    (hratio : |B/A-(1-q*m)| ≤ 10*u*|q| *m) :
    |Real.log B-Real.log A+q*m₀| ≤ 52*u*|q| *m₀ := by
  have hu₀ := (abs_nonneg q).trans hq
  have hm₁ := hm₀.1
  have hm₂ : m ≤ 2*m₀ := by
    linarith only [(abs_le.mp hmark).2,mul_le_mul_of_nonneg_right hu hm,hm]
  have hmark' : |m-m₀| ≤ 16*u*m₀ :=
    hmark.trans ((mul_le_mul_of_nonneg_left hm₂ (by positivity : 0 ≤ 8*u)).trans_eq (by ring))
  have hratio' : |B/A-(1-q*m)| ≤ 20*u*|q| *m₀ :=
    hratio.trans ((mul_le_mul_of_nonneg_left hm₂ (by positivity : 0 ≤ 10*u*|q|)).trans_eq (by ring))
  have ht : |q| *m₀ ≤ 2*u :=
    (mul_le_mul hq hm₀.2 hm₁ hu₀).trans_eq (mul_comm _ _)
  have he : |q*m₀|+(20*u+16*u)*|q| *m₀ ≤ 2*(|q| *m₀) := by
    rw [abs_mul,abs_of_nonneg hm₁]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 20*u+16*u ≤ 1)
      (mul_nonneg (abs_nonneg q) hm₁)]
  have hc := he.trans (by linarith : 2*(|q| *m₀) ≤ 1/2)
  refine (log_exchange_marked_ratio A B q m m₀ (16*u) (20*u) hA hB
    (by positivity) (by positivity) hm₁ hmark' hratio' hc).trans ?_
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  nlinarith only [hsq,mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg q) hm₁)]

end
end WindowMerge
