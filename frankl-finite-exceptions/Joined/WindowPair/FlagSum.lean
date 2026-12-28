module

public import Joined.WindowPair.OrderCorrelation

@[expose] public section

/-! Mixtures over the set of flagged slots, and the correlation bound of
`OrderCorrelation` summed over the flags. -/

set_option linter.unusedSectionVars false

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators

variable {P Λ : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]

theorem av_congr {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i = g i) : av f = av g := by
  rw [funext h]

theorem offMean_of_reads {W : Finset P} {ψ : (P ≃ Λ) → ℝ} (h : ReadsAt W ψ) (e : P ≃ Λ) :
    offMean W ψ e = ψ e := by
  unfold offMean; simp only [h.off,av_const]

theorem ReadsAt.mono {S T : Finset P} (hST : S ⊆ T) {φ : (P ≃ Λ) → ℝ} (h : ReadsAt S φ) :
    ReadsAt T φ := fun e e' he => h e e' fun p hp => he p (hST hp)

/-- A mean off `W` may be moved to the other factor. -/
theorem av_mul_offMean {W : Finset P} {φ : (P ≃ Λ) → ℝ} (h : ReadsAt W φ) (ψ : (P ≃ Λ) → ℝ) :
    (av fun e => φ e*ψ e) = av fun e => φ e*offMean W ψ e := by
  rw [av_off W]
  congr 1
  funext e
  simp only [h.off]
  rw [av_mul_left]; rfl

theorem offMean_sq_le (W : Finset P) (ψ : (P ≃ Λ) → ℝ) :
    (av fun e => offMean W ψ e^2) ≤ av fun e => ψ e^2 := by
  rw [av_off W (fun e => ψ e^2)]
  exact av_mono fun e => av_sq_le _

theorem offMean_sum {J : Type*} (W : Finset P) (s : Finset J) (c : J → ℝ)
    (ψ : J → (P ≃ Λ) → ℝ) (e : P ≃ Λ) :
    offMean W (fun e => ∑ j ∈ s, c j*ψ j e) e = ∑ j ∈ s, c j*offMean W (ψ j) e := by
  unfold offMean; rw [av_sum]; simp only [av_mul_left]

/-- `reads_conditional` without the conditions on the sizes. -/
theorem reads_conditional' [Nonempty (P ≃ Λ)] {W T S : Finset P} (hSW : Disjoint S W)
    (hTW : Disjoint T W) (hST : Disjoint S T)
    {φ ψ : (P ≃ Λ) → ℝ} (hφ : ReadsAt (W ∪ T) φ) (hψ : ReadsSet W S ψ) :
    |av fun e => φ e*(ψ e-offMean W ψ e)| ≤
      Real.sqrt (disRate (Fintype.card P-W.card) T.card S.card)*
        (Real.sqrt (av fun e => φ e^2)*Real.sqrt (av fun e => ψ e^2)) := by
  have hnn : 0 ≤ Real.sqrt (disRate (Fintype.card P-W.card) T.card S.card)*
        (Real.sqrt (av fun e => φ e^2)*Real.sqrt (av fun e => ψ e^2)) := by positivity
  rcases Nat.eq_zero_or_pos S.card with hS|hS
  · have hS' : S = ∅ := card_eq_zero.mp hS
    have : ReadsAt W ψ := fun e e' h => hψ e e' h (by subst hS'; simp)
    simp only [offMean_of_reads this,sub_self,mul_zero,av_const,abs_zero]
    exact hnn
  rcases Nat.eq_zero_or_pos T.card with hT|hT
  · have hT' : T = ∅ := card_eq_zero.mp hT
    have h : ReadsAt W φ := by subst hT'; simpa using hφ
    simp only [mul_sub]
    rw [av_sub,av_mul_offMean h ψ,sub_self,abs_zero]
    exact hnn
  · exact reads_conditional hSW hTW hST hS hT hφ hψ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weights on the sets of flagged slots, with mean share at most `p`. -/
structure Flags (w : Finset ι → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ F, 0 ≤ w F
  sum : ∑ F, w F = 1
  mean : ∑ F, w F*F.card ≤ p*Fintype.card ι

theorem Flags.pnonneg [Nonempty ι] {w : Finset ι → ℝ} {p : ℝ} (h : Flags w p) : 0 ≤ p := by
  have h₁ : 0 ≤ ∑ F, w F*F.card := sum_nonneg fun F _ => mul_nonneg (h.nonneg F) (Nat.cast_nonneg _)
  have h₂ : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_left (h₁.trans h.mean) h₂

/-- The square of a mixture. -/
theorem Flags.sq_le {w : Finset ι → ℝ} {p : ℝ} (h : Flags w p) (z : Finset ι → (P ≃ Λ) → ℝ) :
    (av fun e => (∑ F, w F*z F e)^2) ≤ ∑ F, w F*av fun e => z F e^2 := by
  have h₁ (e : P ≃ Λ) : (∑ F, w F*z F e)^2 ≤ ∑ F, w F*z F e^2 := by
    have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun F => Real.sqrt (w F))
      (fun F => Real.sqrt (w F)*z F e)
    simp only [← mul_assoc,Real.mul_self_sqrt (h.nonneg _),mul_pow,Real.sq_sqrt (h.nonneg _),
      h.sum,one_mul] at h₂
    exact h₂
  refine (av_mono h₁).trans_eq ?_
  rw [av_sum]; simp only [av_mul_left]

/-- Summing `√(|F|/n)‖z_F‖` over the flags. -/
theorem Flags.sum_sqrt {w : Finset ι → ℝ} {p : ℝ} (h : Flags w p)
    {x : Finset ι → ℝ} (hx : ∀ F, 0 ≤ x F) :
    ∑ F, w F*(Real.sqrt (F.card/Fintype.card ι)*Real.sqrt (x F)) ≤
      Real.sqrt p*Real.sqrt (∑ F, w F*x F) := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · refine le_trans (le_of_eq (sum_eq_zero fun F _ => ?_)) (by positivity)
    simp
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun F => Real.sqrt (w F)*Real.sqrt (F.card/Fintype.card ι))
    (fun F => Real.sqrt (w F)*Real.sqrt (x F))
  have h₂ (F : Finset ι) : Real.sqrt (w F)*Real.sqrt (F.card/Fintype.card ι)*
      (Real.sqrt (w F)*Real.sqrt (x F)) =
        w F*(Real.sqrt (F.card/Fintype.card ι)*Real.sqrt (x F)) := by
    calc _ = (Real.sqrt (w F)*Real.sqrt (w F))*
          (Real.sqrt (F.card/Fintype.card ι)*Real.sqrt (x F)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (h.nonneg F)]
  simp only [h₂,mul_pow,Real.sq_sqrt (h.nonneg _),Real.sq_sqrt (hx _)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have h₃ (F : Finset ι) : w F*Real.sqrt (F.card/Fintype.card ι)^2 =
      w F*F.card/Fintype.card ι := by
    rw [Real.sq_sqrt (by positivity),mul_div_assoc]
  simp only [h₃]
  rw [← sum_div,div_le_iff₀ hn]
  exact h.mean

/-- The correlation bound summed over the flags. -/
theorem flags_conditional [Nonempty (P ≃ Λ)] {w : Finset ι → ℝ} {p : ℝ}
    (h : Flags w p) {W S : Finset P} {T : Finset ι → Finset P} (hSW : Disjoint S W)
    (hTW : ∀ F, Disjoint (T F) W) (hST : ∀ F, Disjoint S (T F))
    (hrate : ∀ F, disRate (Fintype.card P-W.card) (T F).card S.card ≤ F.card/Fintype.card ι)
    {φ : Finset ι → (P ≃ Λ) → ℝ} {ψ : (P ≃ Λ) → ℝ} (hφ : ∀ F, ReadsAt (W ∪ T F) (φ F))
    (hψ : ReadsSet W S ψ) :
    |av fun e => (∑ F, w F*φ F e)*(ψ e-offMean W ψ e)| ≤
      Real.sqrt p*(Real.sqrt (∑ F, w F*av fun e => φ F e^2)*
        Real.sqrt (av fun e => ψ e^2)) := by
  have h₁ : (av fun e => (∑ F, w F*φ F e)*(ψ e-offMean W ψ e)) =
      ∑ F, w F*av fun e => φ F e*(ψ e-offMean W ψ e) := by
    simp only [sum_mul,mul_assoc]
    rw [av_sum]; simp only [av_mul_left]
  rw [h₁]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₂ (F : Finset ι) : |w F*av fun e => φ F e*(ψ e-offMean W ψ e)| ≤
      w F*(Real.sqrt (F.card/Fintype.card ι)*Real.sqrt (av fun e => φ F e^2))*
        Real.sqrt (av fun e => ψ e^2) := by
    rw [abs_mul,abs_of_nonneg (h.nonneg F),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg F)
    refine (reads_conditional' hSW (hTW F) (hST F) (hφ F) hψ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hrate F)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine (sum_le_sum fun F _ => h₂ F).trans ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.sum_sqrt fun F => av_nonneg fun e => sq_nonneg _)
    (Real.sqrt_nonneg _)

end WindowPair
