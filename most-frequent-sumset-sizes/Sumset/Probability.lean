module

public import Sumset.Finite

@[expose] public section

namespace Sumsets.Packing

noncomputable section

/-- Uniform probability on the k-subsets of [1,q]. Statements about this
probability only use q ≥ k, or sequences along which this holds eventually. -/
def maximalProbability (h k q : ℕ) : ℝ := (sizeCount h k q (M h k) : ℝ) / q.choose k

def loss (h k q : ℕ) : ℝ := (failures h k q : ℝ) / q.choose k

def ratio (h k q : ℕ) : ℝ := (h:ℝ)^(k-2) / q

variable {k h q : ℕ}

lemma loss_eq (hkq : k ≤ q) : loss h k q = 1 - maximalProbability h k q := by
  have hp : (0:ℝ) < q.choose k := by exact_mod_cast Nat.choose_pos hkq
  have he := congrArg (Nat.cast : ℕ → ℝ) (partition h k q)
  rw [Nat.cast_add] at he
  unfold loss maximalProbability
  rw [eq_sub_iff_add_eq,← add_div,add_comm,he,div_self hp.ne']

lemma loss_nonneg : 0 ≤ loss h k q := by unfold loss; positivity
lemma ratio_nonneg : 0 ≤ ratio h k q := by unfold ratio; positivity

theorem loss_upper (hk : 4 ≤ k) (hq : 2*k ≤ q) (hhq : h ≤ q) :
    loss h k q ≤ (J k:ℝ) * A k * ratio h k q := by
  have hq' : 0 < q := by omega
  have hqR : (0:ℝ) < q := by positivity
  have hC : (0:ℝ) < q.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ q)
  have h₁ := failures_upper hk hq' hhq
  have h₂ := choose_lower hq
  have hA := Apos hk
  have H : (failures h k q:ℤ) * q ≤ J k * A k * (h:ℤ)^(k-2) * q.choose k := by
    apply (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _)).trans
    have he : (q:ℤ)^k = (q:ℤ)^(k-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [he] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A k * (h:ℤ)^(k-2) by positivity)
    convert h₃ using 1 <;> ring
  unfold ratio loss
  rw [← mul_div_assoc,div_le_div_iff₀ hC hqR]
  exact_mod_cast H

theorem loss_lower (hk : 4 ≤ k) (hh : k ≤ h) (hkq : k ≤ q)
    (hq : threshold k * (h:ℤ)^(k-2) ≤ q) :
    ratio h k q ≤ (cost k:ℝ) * loss h k q := by
  have hp : 0 < q := by omega
  have hC : (0:ℝ) < q.choose k := by exact_mod_cast Nat.choose_pos hkq
  have H : (h:ℤ)^(k-2) * q.choose k ≤ cost k * failures h k q * q := by
    have hu : (q.choose k : ℤ) ≤ (q:ℤ)^k := by exact_mod_cast Nat.choose_le_pow q k
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h:ℤ)^(k-2))).trans
    have hb := mul_le_mul_of_nonneg_right (failures_lower hk hh hq) (Int.natCast_nonneg q)
    rw [mul_comm,show (q:ℤ)^k = (q:ℤ)^(k-1)*q by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    convert hb using 1
    ring
  unfold ratio loss
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hC]
  exact_mod_cast H

def penalty (k : ℕ) : ℝ := (threshold k:ℝ) * 2^(k-2) * cost k

/-- A uniform converse beyond the small-h regime. This is the only
place where we truncate h. No convergence of h itself is required. -/
theorem large_loss (hk : 4 ≤ k) (hkq : k ≤ q)
    (hq : threshold k * (k:ℤ)^(k-2) ≤ q) (hh : (q:ℤ) < threshold k * (h:ℤ)^(k-2)) :
    1 < penalty k * loss h k q := by
  let Good := fun n : ℕ => threshold k * (n:ℤ)^(k-2) ≤ q
  have ht : 0 < threshold k := by have := threshold_ge hk; omega
  have hkh : k ≤ h := by
    by_contra! H
    exact hh.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Int.natCast_nonneg h) (by omega : (h:ℤ) ≤ k) _) ht.le).trans hq)
  let t := Nat.findGreatest Good h
  have hkt : k ≤ t := Nat.le_findGreatest hkh (show Good k from hq)
  have hgood : Good t := Nat.findGreatest_spec hkh (show Good k from hq)
  have hth : t < h := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro he
    rw [he] at hgood
    exact hh.not_ge hgood
  have hn : ¬Good (t+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self t) hth
  have h₁ : (q:ℤ) < threshold k * 2^(k-2) * (t:ℤ)^(k-2) := by
    rw [mul_assoc,← mul_pow]
    exact (lt_of_not_ge hn).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Int.natCast_nonneg (t+1)) (by omega) _) ht.le)
  have h₂ : (q:ℝ) < (threshold k:ℝ) * 2^(k-2) * (t:ℝ)^(k-2) := by exact_mod_cast h₁
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc : (0:ℝ) < cost k := by exact_mod_cast cost_pos hk
  have ht' : (0:ℝ) < threshold k := by exact_mod_cast ht
  have hm : loss t k q ≤ loss h k q := by
    unfold loss
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast failures_mono (q := q) (by omega : 1 ≤ k) hth.le
  unfold penalty
  rw [mul_assoc _ (cost k:ℝ)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    ((loss_lower hk hkt hkq hgood).trans (mul_le_mul_of_nonneg_left hm hc.le)) (by positivity))
  unfold ratio
  rwa [← mul_div_assoc,lt_div_iff₀ hq',one_mul]

end
end Sumsets.Packing
