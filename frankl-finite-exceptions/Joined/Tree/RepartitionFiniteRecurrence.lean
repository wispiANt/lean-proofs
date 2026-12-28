module

public import Joined.Tree.ActualRepartitionCorrelation
public import Joined.Tree.RepartitionTail

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The tail witness and the pair covariance estimates give the
finite recurrence for a schedule with 2^a final rows. The product
of the two endpoint densities is absorbed by the smaller-rank
two-row term. -/
theorem repartition_finite_cutoff_recurrence {Ω : Type*} (S : Finset Ω)
    (w : Ω → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (a k : ℕ) (first : Fin (2^a)) (X Y : Ω → Fin (2^a) → ℤ)
    (d e f l₁ l₂ p₀ p₁ p₂ err : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hdf : d ≤ f) (hef : e ≤ f) (hp₂ : 0 ≤ p₂) :
    let b := 2^a
    let q := k/(8*b)
    let src (x : Ω) := X x first < -(k : ℤ)
    (∑ x ∈ S, w x*(if src x then (1 : ℝ) else 0)) = d →
    (∑ x ∈ S, w x*(if (∑ i, X x i) ≠ ∑ i, Y x i then (1 : ℝ) else 0)) ≤ p₀ →
    (∑ x ∈ S, w x*(if ∃ i ≠ first, (q : ℤ) < X x i then (1 : ℝ) else 0)) ≤ p₁ →
    (∀ i, (∑ x ∈ S, w x*(if src x ∧ Y x i < -((k/2 : ℕ) : ℤ) then (1 : ℝ) else 0)) ≤
      d*e+(1/2 : ℝ)^a*l₁*l₂+(1/4 : ℝ)^a*Real.sqrt (d*e)+err) →
    (∀ i j, (∑ x ∈ S, w x*(if i ≠ j ∧ Y x i < -(q : ℤ) ∧ Y x j < -(q : ℤ) then (1 : ℝ) else 0)) ≤
      p₂*f^2) →
    d ≤ l₁*l₂+((2 : ℝ)^a)⁻¹*Real.sqrt (d*e)+
      ((2 : ℝ)^a+(2 : ℝ)^(2*a)*p₂)*f^2+p₀+p₁+(2 : ℝ)^a*err := by
  intro b q src hsrc hf₀ hf₁ hsingle hpair
  have hb : 0 < b := by dsimp [b]; positivity
  have h := repartition_tail_probability S w hb first X Y k hw
  dsimp only at h
  change (∑ x ∈ S, w x*(if src x then (1 : ℝ) else 0)) ≤ _ at h
  rw [hsrc] at h
  have hs := sum_le_sum (s := (univ : Finset (Fin (2^a)))) (fun i _ => hsingle i)
  have hp := sum_le_sum (s := (univ : Finset (Fin (2^a) × Fin (2^a)))) (fun ij _ => hpair ij.1 ij.2)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Fintype.card_prod,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_mul,← pow_add,two_mul] at hs hp
  have hde : d*e ≤ f^2 := by
    rw [sq]
    exact mul_le_mul hdf hef he (hd.trans hdf)
  have hb₁ : (2 : ℝ)^a*(1/2 : ℝ)^a = 1 := by rw [← mul_pow]; norm_num
  have hb₂ : (2 : ℝ)^a*(1/4 : ℝ)^a = ((2 : ℝ)^a)⁻¹ := by
    rw [← mul_pow,← inv_pow]
    congr 1
    norm_num
  have hb₃ : (2 : ℝ)^a*d*e ≤ (2 : ℝ)^a*f^2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hde (by positivity)
  have hss := add_le_add (add_le_add (add_le_add hf₀ hf₁) hs) hp
  have he' := h.trans hss
  have hn (x y p c : ℝ) : x*(y+(1/2 : ℝ)^a*l₁*l₂+(1/4 : ℝ)^a*p+c) =
      x*y+(x*(1/2 : ℝ)^a)*l₁*l₂+(x*(1/4 : ℝ)^a)*p+x*c := by ring
  rw [hn,hb₁,hb₂] at he'
  have hm : (2 : ℝ)^a*(d*e) ≤ (2 : ℝ)^a*f^2 :=
    mul_le_mul_of_nonneg_left hde (by positivity)
  refine he'.trans ?_
  calc
    _ ≤ p₀+p₁+((2 : ℝ)^a*f^2+1*l₁*l₂+((2 : ℝ)^a)⁻¹*Real.sqrt (d*e)+(2 : ℝ)^a*err)+
          (2 : ℝ)^(a+a)*(p₂*f^2) := by
        gcongr
    _ = _ := by rw [two_mul]; ring

end WindowTree
