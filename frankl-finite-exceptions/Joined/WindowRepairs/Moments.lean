module

public import Joined.Bernstein
public import Joined.WindowHomogeneous.ScoreBounds
public import Joined.WindowRepairs.Step

@[expose] public section

/-! Finite standing data, the variance of a row in a pool, and the sum of squares of a
uniform pool. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous LastTools
open scoped BigOperators

variable {N : ℕ}

/-- The scores of §11 at one index, with a bound `τ` for the coefficients. -/
structure Scores (r d : ℕ) (v : Fin N → ℝ) (τ : ℝ) : Prop where
  card : N = r*d
  two_le : 2 ≤ r
  d_pos : 0 < d
  mono : Monotone v
  zero : ∑ x, v x = 0
  norm : (d:ℝ)*∑ x, (v x)^2 = N-1
  bound : ∀ x, |v x| ≤ τ

theorem rowAvg_smean (d : ℕ) (P : Row N) (φ : Row N → ℝ) : rowAvg d P φ = smean P d φ := by
  rw [rowAvg_eq,smean_eq]

theorem rowAvg_sprob (d : ℕ) (P : Row N) (E : Row N → Prop) :
    rowAvg d P (fun X => ind (E X)) = sprob P d E := by
  classical
  rw [rowAvg_smean]; unfold sprob ind
  congr 1

section
variable {r d : ℕ} {v : Fin N → ℝ} {τ : ℝ}

theorem Scores.N_two (h : Scores r d v τ) : 2 ≤ N := by
  rw [h.card]; exact h.two_le.trans (Nat.le_mul_of_pos_right _ h.d_pos)

theorem Scores.square_le (h : Scores r d v τ) : ∑ x, (v x)^2 ≤ r := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.d_pos
  have h₁ := h.norm
  have hN : (N:ℝ) = r*d := by rw [h.card]; push_cast; rfl
  by_contra! hc
  rw [hN] at h₁; nlinarith

theorem Scores.tau_nonneg (h : Scores r d v τ) : 0 ≤ τ :=
  (abs_nonneg _).trans (h.bound ⟨0,by have := h.N_two; omega⟩)

/-- `dτ² ≥ 1/2`. -/
theorem Scores.tau_large (h : Scores r d v τ) : 1 ≤ 2*(d*τ^2) := by
  have hN : (2:ℝ) ≤ N := by exact_mod_cast h.N_two
  have h₁ : ∑ x, (v x)^2 ≤ N*τ^2 := by
    calc
      _ ≤ ∑ _x : Fin N, τ^2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound x) 2
      _ = _ := by simp
  have hd : (0:ℝ) < d := by exact_mod_cast h.d_pos
  have h₂ := h.norm
  have h₃ := mul_le_mul_of_nonneg_left h₁ hd.le
  rw [h₂] at h₃
  have h₄ : (N:ℝ)*1 ≤ N*(2*(d*τ^2)) := by nlinarith
  exact le_of_mul_le_mul_left h₄ (by linarith)

theorem Scores.tau_pos (h : Scores r d v τ) : 0 < τ := by
  refine lt_of_le_of_ne h.tau_nonneg fun hh => ?_
  have := h.tau_large
  rw [← hh] at this; norm_num at this

/-- The score of a row of a pool of `k` rows has mean `W/k` and variance at most `Σv²/k`. -/
theorem row_variance {P : Row N} {k : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hP : P.card = k*d) :
    rowAvg d P (fun X => (score v X-score v P/k)^2) ≤ sq v P/k := by
  classical
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have hn : (P.card:ℝ) = k*d := by rw [hP]; push_cast; rfl
  have hn₀ : (0:ℝ) < P.card := by rw [hn]; positivity
  have hdP : d ≤ P.card := by rw [hP]; exact Nat.le_mul_of_pos_left _ hk
  let u : ℝ := score v P/P.card
  have h₀ : ∑ x ∈ P, (v x-u) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [u,score]
    rw [mul_div_cancel₀ _ hn₀.ne',sub_self]
  have h₁ := WindowSlices.score_bernstein_variance (k := d) hdP h₀
  have h₂ : rowAvg d P (fun X => (score v X-score v P/k)^2) =
      smean P d (fun X => (∑ x ∈ X, (v x-u))^2) := by
    rw [← rowAvg_smean]
    refine rowAvg_congr fun X _ hc => ?_
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc]
    simp only [u,score]
    rw [hn]; congr 2; field_simp
  rw [h₂,h₁]
  have h₃ : ∑ x ∈ P, (v x-u)^2 ≤ sq v P := by
    have : ∑ x ∈ P, (v x-u)^2 = sq v P-P.card*u^2 := by
      simp only [sub_sq]
      rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
      rw [show ∑ i ∈ P, v i = score v P from rfl,show ∑ i ∈ P, v i^2 = sq v P from rfl]
      simp only [u]; field_simp; ring
    rw [this]; nlinarith [mul_nonneg hn₀.le (sq_nonneg u)]
  have h₄ : 0 ≤ ∑ x ∈ P, (v x-u)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₅ : (d:ℝ)*(P.card-d)/(P.card*(P.card-1)) ≤ 1/k := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [hn]; simp
    · have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
      have : (0:ℝ) < P.card-1 := by rw [hn]; nlinarith
      rw [div_le_div_iff₀ (by positivity) hk₀,hn]
      nlinarith [mul_pos hk₀ hd₀]
  calc
    _ ≤ 1/k*∑ x ∈ P, (v x-u)^2 := mul_le_mul_of_nonneg_right h₅ h₄
    _ ≤ 1/k*sq v P := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

/-- 18.2, step 1, and 18.5: the sum of squares over a uniform pool of `m` rows. -/
theorem sq_tail (h : Scores r d v τ) {m : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) {β : ℝ} (hβ : 0 < β)
    (hβ₁ : β ≤ 1) (hN : 2 ≤ β*N) :
    rowAvg (m*d) univ (fun U : Row N => ind (β*m < |sq v U-m|)) ≤
      2*Real.exp (-(β^2/16*(m/τ^2))) := by
  classical
  have hτ := h.tau_pos
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hd₀ : (0:ℝ) < d := by exact_mod_cast h.d_pos
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by have := h.N_two; omega : 0 < N)
  have hNe : (N:ℝ) = r*d := by exact_mod_cast h.card
  let S := ∑ x, (v x)^2
  let a := S/N
  let b : Fin N → ℝ := fun x => (v x)^2-a
  have hS₀ : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hv (x) : (v x)^2 ≤ τ^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound x) 2
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a ≤ τ^2 := by
    simp only [a]; rw [div_le_iff₀ hN₀]
    calc
      S ≤ ∑ _x : Fin N, τ^2 := sum_le_sum fun x _ => hv x
      _ = _ := by simp; ring
  have hb₀ : ∑ x, b x = 0 := by
    simp only [b]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    simp only [a]; rw [mul_div_cancel₀ _ hN₀.ne']; exact sub_self _
  have hb (x) : |b x| ≤ τ^2 := by
    rw [abs_le]; constructor <;> simp only [b] <;> linarith [hv x,sq_nonneg (v x)]
  have hb₂ : ∑ x, b x^2 ≤ τ^2*S := by
    have : ∑ x, b x^2 = ∑ x, ((v x)^2)^2-N*a^2 := by
      simp only [b,sub_sq]
      rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
      rw [show ∑ i, v i^2 = S from rfl]
      simp only [a,card_univ,Fintype.card_fin]; field_simp; ring
    rw [this]
    have h₁ : ∑ x, ((v x)^2)^2 ≤ τ^2*S := by
      simp only [S]; rw [mul_sum]
      exact sum_le_sum fun x _ => by nlinarith [hv x,sq_nonneg (v x)]
    nlinarith [mul_nonneg hN₀.le (sq_nonneg a)]
  have hmN : m*d ≤ (univ : Row N).card := by
    rw [card_univ,Fintype.card_fin,h.card]; exact Nat.mul_le_mul_right _ hmr
  have hy : 0 ≤ β*m/2 := by positivity
  have hB := WindowSlices.score_bernstein_tail hmN hb₀ (B := τ^2) (y := β*m/2)
    (fun x _ => hb x) hy
  have hda : (d:ℝ)*S = N-1 := h.norm
  have hmda : (m*d:ℕ)*a = m-m/N := by
    simp only [a]; push_cast; field_simp; rw [hda]
  have hstep : rowAvg (m*d) univ (fun U : Row N => ind (β*m < |sq v U-m|)) ≤
      sprob univ (m*d) (fun U => β*m/2 ≤ |∑ i ∈ U, b i|) := by
    rw [← rowAvg_sprob]
    refine rowAvg_mono fun U _ hU => ind_mono fun hh => ?_
    have h₁ : ∑ i ∈ U, b i = sq v U-m+m/N := by
      simp only [b]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hU,hmda]
      simp only [sq,score]; ring
    have h₂ : (m:ℝ)/N ≤ β*m/2 := by
      rw [div_le_iff₀ hN₀]; nlinarith
    rw [h₁]
    have h₃ := abs_sub_abs_le_abs_sub (sq v U-m) (-(m/N:ℝ))
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ m/N),sub_neg_eq_add] at h₃
    linarith
  let V : ℝ := ((m*d:ℕ):ℝ)/(univ : Row N).card*∑ i, b i^2
  have hV₀ : 0 ≤ V := by positivity
  have hV : V ≤ m*τ^2 := by
    calc
      V ≤ ((m*d:ℕ):ℝ)/(univ : Row N).card*(τ^2*S) :=
        mul_le_mul_of_nonneg_left hb₂ (by positivity)
      _ = τ^2*((m*d:ℕ)*a) := by simp only [a,card_univ,Fintype.card_fin]; ring
      _ ≤ τ^2*m := by
        rw [hmda]; have : (0:ℝ) ≤ m/N := by positivity
        nlinarith [sq_nonneg τ]
      _ = _ := by ring
  rcases hV₀.eq_or_lt with hz | hz
  · have hb' : ∀ i, b i = 0 := by
      have hq : (0:ℝ) < ((m*d:ℕ):ℝ)/(univ : Row N).card := by
        rw [card_univ,Fintype.card_fin]; push_cast; positivity
      have h₁ : ∑ i, b i^2 = 0 := (mul_eq_zero.mp hz.symm).resolve_left hq.ne'
      intro i
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h₁ i (mem_univ i))
    refine hstep.trans ?_
    rw [← rowAvg_sprob]
    refine (rowAvg_le hmN (c := 0) fun U _ _ => ?_).trans (by positivity)
    rw [ind_false]
    simp only [hb',sum_const_zero,abs_zero,not_le]
    positivity
  refine hstep.trans (hB.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le))
  change -(1/4)*min ((β*m/2)^2/V) (β*m/2/τ^2) ≤ _
  have h₁ : β^2/4*(m/τ^2) ≤ (β*m/2)^2/V := by
    calc
      _ = (β*m/2)^2/(m*τ^2) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hz hV
  have h₂ : β^2/4*(m/τ^2) ≤ β*m/2/τ^2 := by
    calc
      _ = β^2/4*m/τ^2 := by ring
      _ ≤ _ := by gcongr; nlinarith
  have := le_min h₁ h₂
  linarith

end
end WindowRepairs
