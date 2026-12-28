module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import ExpChord
public import LargeSum
public import Peak

@[expose] public section

open Finset Real
noncomputable section
namespace AllColours.Large

-- Same trial convention as Binomial.
def prob (N i : ℕ) (z : ℝ) := z^i * (1-z)^(N-i) * N.choose i

theorem moment {N i : ℕ} (hi : i ≤ N) {z w x : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hw : 1 ≤ w) (hx : N*z ≤ x) :
    prob N i z ≤ exp ((w-1)*x) * (1/w)^i := by
  have h0 := hz.1
  have h1 := sub_nonneg.mpr hz.2
  have h2 := sub_nonneg.mpr hw
  have h3 : 0 < w := by linarith
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (w*z)^i * (1-z)^(N-i) * N.choose i := by unfold prob; rw [mul_pow]; ring
    _ ≤ (w*z+(1-z))^N := by
      rw [add_pow]
      exact single_le_sum (f := fun j => (w*z)^j * (1-z)^(N-j) * (N.choose j:ℝ))
        (fun j _ => by positivity) (mem_range.mpr (by omega))
    _ ≤ exp ((w-1)*z)^N := pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp ((w-1)*z)]) _
    _ ≤ _ := by
      rw [← exp_natCast_mul]
      exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hx h2])

def disc (i : ℕ) : ℝ := if 2 ≤ i then 13/25 else 1

lemma disc_pos (i : ℕ) : 0 < disc i := by unfold disc; split <;> norm_num

lemma discount {N i : ℕ} (hi : i ≤ N) {z w x : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hz' : z ≤ 67/100) (hw : 1 ≤ w) (hw' : w ≤ 5/4) (hx : N*z ≤ x) :
    prob N i z ≤ disc i * exp ((w-1)*x) * (1/w)^i := by
  by_cases h : 2 ≤ i
  swap
  · simpa [disc,h] using moment hi hz hw hx
  have h0 := hz.1
  have h1 := sub_nonneg.mpr hz.2
  have h2 := sub_nonneg.mpr hw
  have h3 : 0 < w := by linarith
  have hh : w*z ≤ 18/25*(w*z+(1-z)) := by nlinarith
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),disc,ite_eq_left h]
  calc
    _ = term N i (w*z) (1-z) := by unfold term prob; rw [mul_pow]; ring
    _ ≤ _ := (peak h hi (by positivity) h1 hh).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity : 0 ≤ w*z+(1-z))
        (show w*z+(1-z) ≤ exp ((w-1)*z) by linarith only [add_one_le_exp ((w-1)*z)]) N).trans
        (by rw [← exp_natCast_mul]; exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hx h2]))) (by norm_num))

lemma tiny {x : ℝ} (hx : x ≤ 1/70) : exp x ≤ 21/20 := by
  rw [← neg_neg x,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [add_one_le_exp (-x),hx]

variable {N i r : ℕ} {z A L u : ℝ}

lemma tilted (hi : i ≤ N) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hz2 : z ≤ 67/100) (hA : A ≤ 2*exp (-u/4)) (h0 : 0 ≤ A) (hx : N*z ≤ u+1/L)
    {w : ℝ} (hw : 1 ≤ w) (hw2 : w ≤ 5/4) (hsmall : (w-1)*(1/L) ≤ 1/70) :
    A * prob N i z ≤ 21/10 * disc i * exp ((w-1-1/4)*u) * (1/w)^i := by
  have hc := disc_pos i
  refine (mul_le_mul_of_nonneg_left (discount hi hz hz2 hw hw2 hx) h0).trans ?_
  rw [← mul_assoc]
  have : 0 < w := by linarith
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans ?_
  rw [mul_assoc,mul_left_comm (exp _) (disc i),← exp_add,show -u/4+(w-1)*(u+1/L) = (w-1)*(1/L)+(w-1-1/4)*u by ring,
    exp_add,← mul_assoc (disc i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left (tiny hsmall) hc.le]) (exp_pos _).le

theorem flatEarly (hi : i ≤ N) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hz2 : z ≤ 67/100) (hA : A ≤ 2*exp (-u/4)) (h0 : 0 ≤ A) (hx : N*z ≤ u+1/L)
    (_hu : 0 ≤ u) (hL : 32 ≤ L) (r : ℕ) (hrL : L^2 = r) :
    58/5 / (r:ℝ) * (A * prob N i z) ≤ earlyCap r L i := by
  have h := tilted hi hz hz2 hA h0 hx (by norm_num : (1:ℝ) ≤ 5/4) (by norm_num)
    (by linarith only [one_div_le_one_div_of_le (by norm_num) hL])
  norm_num at h
  have hLp : 0 < L := by linarith
  have hr : 1024 ≤ (r:ℝ) := by nlinarith
  have hp : 0 < (r:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 58/5/r)).trans ?_
  unfold disc earlyCap
  rcases i with _|(_|i)
  · norm_num
    field_simp
    nlinarith
  · norm_num
    field_simp
    norm_num
  · simp only [Nat.succ_ne_zero, Nat.succ.injEq,↓reduceIte,
      show 2 ≤ i+1+1 by omega,add_zero]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    field_simp
    norm_num

theorem flatLate (hi : i ≤ N) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hz2 : z ≤ 67/100) (hA : A ≤ 2*exp (-u/4)) (h0 : 0 ≤ A) (ha : A ≤ 1) (hx : N*z ≤ u+1/L)
    (hL : 32 ≤ L) (hr : L^2 = r) {P : ℝ} (hp : 0 ≤ P)
    (hP : P ≤ 91/20/L) (hP' : 1 ≤ u → P ≤ 30/r)
    (_hu : 0 ≤ u) (hPu : u ≤ 1 → P*u ≤ 32/r) :
    7/4 * P * (A * prob N i z) ≤ lateCap L i := by
  have hLp : 0 < L := by linarith
  have hq := one_div_le_one_div_of_le (by norm_num) hL
  have h0' : 0 < (r:ℝ) := by nlinarith
  have hz0 := hz.1
  have hz1 := sub_nonneg.mpr hz.2
  unfold lateCap
  split
  next h =>
    subst i
    have hb : prob N 0 z ≤ 1 := by
      simpa [prob] using pow_le_one₀ hz1 (show 1-z ≤ 1 by linarith) (n := N)
    have hn : 0 ≤ prob N 0 z := by unfold prob; positivity
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ 7/4 * P)
      ((mul_le_of_le_one_left hn ha).trans hb)).trans ?_
    field_simp at hP ⊢
    linarith
  next hi0 =>
    rw [hr]
    have hc := disc_pos i
    have cap : 111*disc i/r*(4/5)^i ≤ 58/(r:ℝ)*(4/5)^i + if i = 1 then 44/(r:ℝ) else 0 := by
      by_cases h : i = 1
      · subst i; norm_num [disc]; field_simp; norm_num
      · simp only [disc,ite_eq_left (by omega : 2 ≤ i),ite_eq_right h,add_zero]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) h0'.le) (by positivity)
    refine le_trans ?_ cap
    rcases le_total u 1 with hu'|hu'
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hc' : ((n+1).choose (j+1):ℝ) * (↑(j+1:ℕ):ℝ) = (n.choose j:ℝ) * (n+1:ℕ) := by
        exact_mod_cast (show (n+1).choose (j+1) * (j+1) = n.choose j * (n+1) by
          rw [Nat.choose_mul_succ_eq]
          nlinarith [Nat.choose_succ_right_eq (n+1) j])
      have hch : ((n+1).choose (j+1):ℝ) ≤ disc (j+1) * ((n.choose j:ℝ) * (n+1:ℕ)) := by
        rw [← hc',mul_left_comm]
        apply le_mul_of_one_le_right (by positivity)
        unfold disc
        split
        · have : (2:ℝ) ≤ ↑(j+1:ℕ) := by exact_mod_cast (by omega : 2 ≤ j+1)
          linarith
        · push_cast; linarith
      have hm := moment (N := n) (i := j) (by omega) hz (by norm_num : (1:ℝ) ≤ 5/4)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hz0).trans hx)
      have he : exp ((5/4-1)*(u+1/L)) ≤ 27/20 := by
        rw [← neg_neg ((5/4-1)*(u+1/L)),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        linarith only [hq,hu',add_one_le_exp (-((5/4-1)*(u+1/L)))]
      rw [show 1/((5:ℝ)/4) = 4/5 by norm_num] at hm
      have hpz : prob (n+1) (j+1) z ≤ disc (j+1)*(((↑(n+1:ℕ):ℝ)*z)*(27/20*(4/5)^j)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hm.trans (mul_le_mul_of_nonneg_right he (by positivity))) (by positivity)) hc.le)
        unfold prob
        rw [Nat.succ_sub_succ_eq_sub,pow_succ]
        apply le_trans (mul_le_mul_of_nonneg_left hch (by positivity))
        ring_nf
        exact le_rfl
      have hb : P*((↑(n+1:ℕ):ℝ)*z) ≤ (32+91/20)/r := by
        have h1 : P/L ≤ 91/20/r := by
          rw [← hr, sq, ← div_div]
          exact div_le_div_of_nonneg_right hP hLp.le
        refine (mul_le_mul_of_nonneg_left hx hp).trans ?_
        rw [mul_add,← div_eq_mul_one_div,add_div]
        exact add_le_add (hPu hu') h1
      refine (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (by unfold prob; positivity) ha).trans hpz)
        (by positivity : (0:ℝ) ≤ 7/4*P)).trans ?_
      rw [mul_left_comm _ (disc _),← mul_assoc (7/4*P), mul_assoc (7/4:ℝ)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by norm_num : (0:ℝ) ≤ 7/4)) (by positivity)) hc.le).trans ?_
      rw [pow_succ]
      field_simp
      norm_num
    · have ht := tilted hi hz hz2 hA h0 hx (by norm_num : (1:ℝ) ≤ 5/4) (by norm_num) (by linarith)
      norm_num at ht
      refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 7/4*P)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hk := hP' hu'
      field_simp at hk ⊢
      linarith only [hk]

end AllColours.Large
