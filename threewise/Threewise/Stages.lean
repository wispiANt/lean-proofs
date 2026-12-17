module

public import Threewise.Pivot
public import Threewise.Encode
public import Threewise.Increment
public import Threewise.Bias
public import Threewise.Restrict
public import Threewise.Patterns
public import Threewise.Marginal

public section
namespace Threewise
open scoped Classical BigOperators
open Real

private lemma exp_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    exp x - 1 ≤ 2*x := by
  have hh := exp_bound_div_one_sub_of_interval hx (by linarith)
  apply sub_le_iff_le_add.mpr
  apply hh.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

/-- Restrict at scale R. Maximality excludes every possible small-codimension increment. -/
theorem scales :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {n p : ℕ} (X : Family n) (R : ℝ),
      100 ≤ p → Even p → (p:ℝ)^8 ≤ R → Up X → (1/2:ℝ)^p ≤ dens X →
      L * (-log (dens X)) ≤ p/1000 →
      ∃ I : Finset (Fin n), let Y := sect X I 1
        Up Y ∧ dens X ≤ dens Y ∧ (I.card:ℝ) ≤ p*R/1000 ∧
        (∀ i, bias Y i ≤ 2/R) ∧ Flat p Y := by
  obtain ⟨K,hK,hinc⟩ := increment
  let L := 1000000*K
  have hL : 1 ≤ L := by unfold L; linarith
  refine ⟨L,hL,?_⟩
  intro n p X R hp he hR hX hd hlog
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hr : 1 ≤ R := (one_le_pow₀ hp').trans hR
  have ha : 0 < dens X := lt_of_lt_of_le (by positivity) hd
  let l := 1/(L*R)
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨I,hu,hy,hi,hb,hj⟩ := exists_restriction hX ha hl
  let Y := sect X I 1
  have hden : 0 < dens Y := ha.trans_le hy
  have hlr : l ≤ 1/R := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hsmall : l ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : 1000000 ≤ L := by unfold L; linarith
    nlinarith
  refine ⟨I,hu,hy,?_,?_,?_⟩
  · change (I.card:ℝ) * (1/(L*R)) ≤ -log (dens X) at hi
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < L*R)] at hi
    nlinarith only [hi,mul_le_mul_of_nonneg_right hlog (show 0 ≤ R by positivity)]
  · intro i
    exact (hb i).trans ((exp_small hl.le hsmall).trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlr (by norm_num)))
  · rcases hinc Y hp he (hd.trans hy) with hf|⟨V,x,hv,hx⟩
    · exact hf
    obtain ⟨J,hJ,haff⟩ := affine_bound hu V x
    have hc : (J.card:ℝ) ≤ K*R :=
      (show (J.card:ℝ) ≤ (Module.finrank (ZMod 2) (Cube n ⧸ V) : ℝ) by
        exact_mod_cast hJ).trans (hv.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
    have hs : l * J.card ≤ 1/1000000 := by
      unfold l
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < L*R)]
      unfold L
      linarith
    have hlt : exp (l*J.card) < 1+1/65536 := by
      linarith [exp_small (by positivity : 0 ≤ l*J.card) (by linarith)]
    exact False.elim ((not_lt_of_ge (hx.trans (haff.trans (hj J))))
      (mul_lt_mul_of_pos_right hlt hden))

private theorem no_triple {n : ℕ} {A : Family n} (hc : Common A)
    (I J : Finset (Fin n)) (s t x y : Cube n)
    (hd : x ∈ sect (sect A I (1-s)) J (1-t))
    (hb : fixBits J t y ∈ sect A I 1)
    (ha : x+y ∈ sect (sect A I s) J 1) : False := by
  simp only [sect, Finset.mem_filter, Finset.mem_univ, true_and] at hd hb ha
  obtain ⟨i,hi,hj,hk⟩ := hc _ hd _ hb _ ha
  have htwo : (1:ZMod 2) + 1 ≠ 1 := by decide
  by_cases h : i ∈ I
  · simp [fixBits,h] at hi hk
    exact zero_ne_one (hi.symm.trans hk)
  by_cases h' : i ∈ J
  · simp [fixBits,h,h'] at hi hj
    exact zero_ne_one (hi.symm.trans hj)
  simp [fixBits,h,h'] at hi hj hk
  simp [hi,hj] at hk

private theorem costs {p a : ℝ} (hp : 1 ≤ p) (ha : a ≤ p/1000) :
    a * (2/p) ≤ 1/100 := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < p)]
  linarith

private theorem two_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div, log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem deficit :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {n : ℕ} (A : Family n), Up A → Common A →
      (∀ i j, bias A i = bias A j) → 0 < dens A →
      (n:ℝ)^(1/21:ℝ) ≤ 4000*L*(-log (dens A)) := by
  obtain ⟨L,hL,restrict⟩ := scales
  refine ⟨L,hL,?_⟩
  intro n A hu hc hr ha
  let d := -log (dens A)
  have hd : 1/2 ≤ d := by
    have hh := log_le_log ha (half_density hc)
    rw [one_div, log_inv] at hh
    unfold d
    linarith [two_log.1]
  have hLd : d ≤ L*d := by nlinarith
  let p := 2 * ⌈1500*L*d⌉₊
  have he : Even p := even_two_mul _
  have hlow : 3000*L*d ≤ (p:ℝ) := by
    unfold p
    push_cast
    linarith [Nat.le_ceil (1500*L*d)]
  have hp : 100 ≤ p := by exact_mod_cast (show (100:ℝ) ≤ p by linarith)
  have hp' : (1:ℝ) ≤ p := by linarith
  have hhigh : (p:ℝ) ≤ 4000*L*d := by
    unfold p
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 1500*L*d by positivity)]
  suffices hn : (n:ℝ) < (p:ℝ)^21 by
    apply le_trans _ hhigh
    have h := rpow_le_rpow (by positivity) hn.le (by norm_num : (0:ℝ) ≤ 1/21)
    rw [← rpow_natCast_mul (by positivity : 0 ≤ (p:ℝ))] at h
    norm_num at h
    exact h
  by_contra! hn
  have hdens : (1/2:ℝ)^p ≤ dens A/2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
      log_div ha.ne' (by norm_num),one_div,log_inv]
    rw [show log (dens A) = -d by simp [d]]
    nlinarith only [hlow,hLd,hd,two_log.2,mul_le_mul_of_nonneg_left two_log.1
      (show 0 ≤ (p:ℝ) by positivity)]
  have hb : ∀ i, bias A i ≤ 2/(p:ℝ)^10 := by
    intro i
    have hsq : (p:ℝ)^21 * (bias A i)^2 ≤ 2*d :=
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans (bias_bound ha hr i)
    rw [le_div_iff₀ (by positivity : 0 < (p:ℝ)^10)]
    have h : (bias A i * (p:ℝ)^10)^2 ≤ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by positivity)
      nlinarith only [hsq,hLd,hlow,hd]
    nlinarith
  obtain ⟨I,hB,hB',hi,hbB,fb⟩ := restrict A ((p:ℝ)^9) hp he
    (pow_le_pow_right₀ hp' (by decide)) hu (hdens.trans (by linarith))
    (show L*d ≤ (p:ℝ)/1000 by linarith)
  have hi' : (I.card:ℝ) ≤ (p:ℝ)^10/1000 := by linarith
  obtain ⟨s,hs,herr⟩ := first_pattern I hu hb ha (costs (one_le_pow₀ hp') hi')
  have hs' : 0 < dens (sect A I s) := by linarith
  have hlog : L*(-log (dens (sect A I s))) ≤ (p:ℝ)/1000 := by
    have h := log_le_log (by positivity) hs
    rw [log_div ha.ne' (by norm_num)] at h
    have h' : -log (dens (sect A I s)) ≤ 3*d := by
      unfold d at *
      linarith [two_log.2]
    linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ L by positivity),hlow]
  obtain ⟨J,hC,hC',hj,_,fc⟩ := restrict (sect A I s) ((p:ℝ)^8) hp he
    le_rfl (up_sect hu I s) (hdens.trans hs) hlog
  have hj' : (J.card:ℝ) ≤ (p:ℝ)^9/1000 := by linarith
  have hj'' : (J.card:ℝ) ≤ (p:ℝ)^10/1000 :=
    hj'.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hp' (by decide)) (by norm_num))
  obtain ⟨t,ht,ht'⟩ := second_pattern I J s hu hb ha herr hB hbB
    (costs (one_le_pow₀ hp') hj'') (costs (one_le_pow₀ hp') hj')
  obtain ⟨x,hx,y,hy,hxy⟩ := marginal _ _ _ J t hp he fb fc (ha.trans_le hB')
    (hs'.trans_le hC') (hdens.trans ht') ht
  exact no_triple hc I J s t x y hx hy hxy

end Threewise
