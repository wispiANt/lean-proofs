module

public import Pivot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Real
noncomputable section
namespace TwoColours.Entropy

/-- Using Ns in place of N log(1+s) gives one exponential chord
for both signs of the displacement. -/
lemma chord {A N : ℝ} (hA : 0 ≤ A) (h : A ≤ N) (hn : 0 < N) (x : ℝ) :
    exp (A*x) - 1 ≤ A/N * (exp (N*x) - 1) := by
  have ha := div_nonneg hA hn.le
  have hb := sub_nonneg.mpr ((div_le_one hn).mpr h)
  have he := convexOn_exp.2 (Set.mem_univ (N*x)) (Set.mem_univ 0) ha hb (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    exp_zero,show A/N*(N*x) = A*x by field_simp] at he
  linarith only [he]

lemma power {n : ℕ} {ρ N x : ℝ} (hr : 0 ≤ ρ) (hn : 0 < N) (h : n*ρ ≤ N)
    (hx : 0 ≤ 1+ρ*x) :
    (1+ρ*x)^n-1 ≤ n*ρ/N * (exp (N*x)-1) := by
  refine le_trans ?_ (chord (by positivity) h hn x)
  rw [mul_assoc,exp_natCast_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ hx (by linarith [add_one_le_exp (ρ*x)]) _) _

lemma shift {ρ N x : ℝ} (hr : 0 ≤ ρ) (hn : 0 < N) (hx : 0 < 1+ρ*x) :
    1-1/(1+ρ*x) ≤ ρ/N * (exp (N*x)-1) := by
  calc
    _ ≤ ρ*x := by
      rw [sub_le_comm,le_div_iff₀ hx]
      nlinarith [sq_nonneg (ρ*x)]
    _ = ρ/N * (N*x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (N*x)]) (by positivity)

lemma z_bound {n : ℕ} {ρ N x : ℝ} (hr : 0 ≤ ρ) (hn : 0 < N) (h : n*ρ ≤ N)
    (hx : 0 < 1+ρ*x) :
    (1+ρ*x)^n-1/(1+ρ*x) ≤ (n+1:ℝ)*ρ/N * (exp (N*x)-1) := by
  have h1 := power hr hn h hx.le
  have h2 := shift hr hn hx
  convert add_le_add h1 h2 using 1 <;> ring

lemma displacements {n : ℕ} {s t M N : ℝ} (hn : 0 < n) (hN : (n:ℝ) ≤ N)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (hm : 0 ≤ M) :
    N*s + M*(1-exp (-(N*s))) ≤ N*(s/(1-s)+M*((1-(1-s)^n)/n)) ∧
    N*(t/(1+t)+M*(((1+t)^n-1)/n)) ≤ (1+M)*(exp (N*t)-1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' := hn'.trans_le hN
  have h1 : ∀ x : ℝ, 0 ≤ 1+x → N*(((1+x)^n-1)/n) ≤ exp (N*x)-1 := by
    intro x hx
    have h := power (ρ := 1) (n := n) zero_le_one hN' (by simpa) (by simpa using hx)
    rw [mul_one,one_mul] at h
    rw [← mul_div_assoc,div_le_iff₀ hn',mul_comm,← le_div_iff₀ hN',mul_comm,
      ← div_mul_eq_mul_div]
    exact h
  constructor
  · have hh := h1 (-s) (by linarith)
    rw [← sub_eq_add_neg,mul_neg] at hh
    have hb : s ≤ s/(1-s) := (le_div_iff₀ (sub_pos.mpr hs')).mpr (by nlinarith)
    simp only [div_eq_mul_inv] at hh hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hb hN'.le,mul_le_mul_of_nonneg_left hh hm]
  · have hh := h1 t (by linarith)
    have hb : t/(1+t) ≤ t := div_le_self ht.le (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hb hN'.le,add_one_le_exp (N*t),
      mul_le_mul_of_nonneg_left hh hm]


lemma weaker (n : ℕ) {w u : ℝ} (hw : 1 ≤ w) (hu : 0 < u) (hu' : u ≤ 1) :
    1/u-u^n ≤ w^n * (1/u-1+1/w^(n+1)*(1-u^n)) := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hw1 := one_add_mul_le_pow (show -2 ≤ w-1 by linarith) n
  have hu1 := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) n
  rw [add_sub_cancel] at hw1 hu1
  have h1 : 1-u ≤ 1/u-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hu]
    nlinarith [sq_nonneg (u-1)]
  have h2 : 1-1/w ≤ w-1 := by
    rw [sub_le_comm,le_div_iff₀ hw']
    nlinarith [sq_nonneg (w-1)]
  have h3 : w^n * (1/w^(n+1)*(1-u^n)) = 1/w*(1-u^n) := by
    rw [pow_succ]
    field_simp
  rw [mul_add,h3]
  have h4 : (w^n-1)*(1/u-1) ≥ (1-1/w)*(1-u^n) := by
    have hx : (n:ℝ)*(w-1) ≤ w^n-1 := by linarith
    have hy : 1-u^n ≤ (n:ℝ)*(1-u) := by linarith
    have ha := mul_le_mul hx h1 (sub_nonneg.mpr hu') (sub_nonneg.mpr (one_le_pow₀ hw))
    have hb := mul_le_mul h2 hy (sub_nonneg.mpr (pow_le_one₀ hu.le hu')) (sub_nonneg.mpr hw)
    linarith only [ha,hb]
  linarith only [h4]

lemma weighted_z {n : ℕ} {ρ N s t : ℝ} (hr : 0 ≤ ρ) (hn : 0 < N) (h : n*ρ ≤ N)
    (hs : 0 < s) (ht : 0 < t) (ht' : ρ*t < 1) :
    let w := 1+ρ*s
    let u := 1-ρ*t
    let C := (n+1:ℝ)*ρ/N
    w^n * (1-1/w^(n+1)) ≤ C * (exp (N*s)-1) ∧
    C * (1-exp (-(N*t))) ≤ w^n * (1/u-1+1/w^(n+1)*(1-u^n)) := by
  intro w u C
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hu : 0 < u := sub_pos.mpr ht'
  constructor
  · have hw' := zero_lt_one.trans_le hw
    rw [show w^n*(1-1/w^(n+1)) = w^n-1/w by rw [pow_succ]; field_simp]
    exact z_bound hr hn h hw'
  · refine le_trans ?_ (weaker n hw hu (sub_le_self _ (by positivity)))
    have h1 := z_bound (x := -t) hr hn h (by simpa [u,sub_eq_add_neg] using hu)
    rw [mul_neg,← sub_eq_add_neg,mul_neg] at h1
    unfold u C
    linarith only [h1]

end TwoColours.Entropy
