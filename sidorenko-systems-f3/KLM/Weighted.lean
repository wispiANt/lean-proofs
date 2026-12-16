module

public import KLM.Restriction

@[expose] public section

/-! Truncation followed by the tensor power trick, with rational averages. -/
noncomputable section
namespace KLM
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G]

def energy (h : G → ℚ) := avg fun x => h x ^ 2

lemma unit_energy {h : G → ℚ} (mean : avg h = 1) : 1 ≤ energy h := by
  simpa [mean,energy] using avg_sq h

variable [Module F G]

lemma weak_triples (h : G → ℚ) (hn : ∀ i, 0 ≤ h i) (mean : avg h = 1) :
    1 ≤ (2 * 162^13 * 4^14) * (triples h * energy h ^ 11) := by
  let H := energy h
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one (unit_energy mean)
  let p (x : G) := min ((2*H)⁻¹ * h x) 1
  have rangeP (x) : 0 ≤ p x ∧ p x ≤ 1 :=
    ⟨le_min (mul_nonneg (by positivity) (hn x)) zero_le_one,min_le_right _ _⟩
  have trunc (x) : h x - (2*H)⁻¹ * h x ^ 2 ≤ 2*H * p x ∧ 2*H * p x ≤ h x := by
    have cancel : 2*H * ((2*H)⁻¹ * h x) = h x := by field_simp
    unfold p
    rcases le_total ((2*H)⁻¹ * h x) 1 with h₁ | h₁
    · rw [min_eq_left h₁,cancel]
      exact ⟨sub_le_self _ (by positivity),le_rfl⟩
    rw [min_eq_right h₁,mul_one]
    have high : 2*H ≤ h x := by
      simpa only [cancel,mul_one] using mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*H by positivity)
    have aux : h x ≤ (2*H)⁻¹ * h x ^ 2 := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left high (hn x)]
    constructor <;> linarith
  have low := avg_mono (fun x => (trunc x).1)
  rw [avg_sub,avg_left,avg_left,mean] at low
  change 1 - (2*H)⁻¹ * H ≤ 2*H * avg p at low
  rw [show (2*H)⁻¹ * H = 1/2 by field_simp] at low
  have lower : 1 ≤ 4*H*avg p := by linarith
  have pos : 0 < avg p := pos_of_mul_pos_right (zero_lt_one.trans_le lower) (by positivity)
  have mono : triples (fun x => 2*H*p x) ≤ triples h := by
    apply avg_mono; intro x
    apply avg_mono; intro y
    have nn (i) := mul_nonneg (show 0 ≤ 2*H by positivity) (rangeP i).1
    exact mul_le_mul (mul_le_mul (trunc x).2 (trunc y).2 (nn _) (hn _))
      (trunc _).2 (nn _) (mul_nonneg (hn _) (hn _))
  rw [triples_scale] at mono
  calc
    _ ≤ (4*H*avg p)^14 := one_le_pow₀ lower
    _ = (4*H)^14 * avg p^14 := mul_pow _ _ _
    _ ≤ (4*H)^14 * (2*162^13 * triples p) :=
      mul_le_mul_of_nonneg_left (Cap.supersaturation p rangeP pos) (by positivity)
    _ ≤ (2*162^13*4^14) * ((2*H)^3 * triples p * H^11) := by
      have := triples_nn (h := p) (fun i => (rangeP i).1)
      nlinarith only [show 0 ≤ H^14 * triples p by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mono
      (pow_nonneg hp.le _)) (by positivity)

def tensor (h : G → ℚ) (r : ℕ) (x : Fin r → G) := ∏ i, h (x i)

omit [AddCommGroup G] [Module F G] in
lemma tensor_avg (h : G → ℚ) (r : ℕ) : avg (tensor h r) = avg h ^ r := by
  have e := avg_pi (fun _ : Fin r => h)
  simp at e
  exact e

omit [AddCommGroup G] [Module F G] in
lemma tensor_energy (h : G → ℚ) (r : ℕ) : energy (tensor h r) = energy h ^ r := by
  unfold energy
  simp only [tensor,← prod_pow]
  exact tensor_avg (fun x => h x ^ 2) r

omit [Module F G] in
lemma tensor_triples (h : G → ℚ) (r : ℕ) :
    triples (tensor h r) = triples h ^ r := by
  unfold triples
  have t (x : Fin r → G) :
      avg (fun y => tensor h r x * tensor h r y * tensor h r (-x-y)) =
      ∏ i, avg (fun y => h (x i) * h y * h (-x i-y)) := by
    simpa only [tensor,Pi.sub_apply,Pi.neg_apply,prod_mul_distrib] using
      avg_pi (fun i y => h (x i) * h y * h (-x i-y))
  simp_rw [t]
  exact tensor_avg (fun x => avg (fun y => h x * h y * h (-x-y))) r

theorem weighted (h : G → ℚ) (hn : ∀ i, 0 ≤ h i) (mean : avg h = 1) :
    1 ≤ triples h * energy h ^ 11 := by
  by_contra! bad
  let C : ℚ := 2 * 162^13 * 4^14
  have pos : 0 < C := by unfold C; positivity
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr pos) bad
  have u := weak_triples (tensor h r) (fun x => prod_nonneg fun i _ => hn _)
    (by rw [tensor_avg,mean,one_pow])
  rw [tensor_triples,tensor_energy,← pow_mul,mul_comm r, pow_mul,← mul_pow] at u
  exact (not_lt_of_ge u) (by rw [mul_comm C]; exact (lt_div_iff₀ pos).mp hr)
end KLM
