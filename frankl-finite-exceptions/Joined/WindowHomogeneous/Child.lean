module

public import Joined.WindowHomogeneous.Geometry

@[expose] public section

/-! The cutoff of a group test, as used by the next merge: a probability space with a clipped
cutoff `X`, and a shifted test with private coins whose tail under the pool law is that of `X`.
`P` is the certificate, a property of every pool that passes. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- Scores and half width `H = R'` of the window per row. -/
structure ScoreWin (N d : ℕ) (v : Fin N → ℝ) (τ H : ℝ) : Prop where
  two_le : 2 ≤ N
  d_pos : 0 < d
  bound : ∀ x, |v x| ≤ τ
  norm : (d:ℝ)*∑ x, (v x)^2 = (N:ℝ)-1
  tau_le : τ ≤ 1
  H_nonneg : 0 ≤ H
  small : 120000*(τ*H) ≤ 1

def RightShift {N : ℕ} (v : Fin N → ℝ) (F : Finset (Fin N) → Prop) : Prop :=
  ∀ S x y, x ∈ S → y ∉ S → v x < v y → F S → F (insert y (S.erase x))

structure Child (N d : ℕ) (v : Fin N → ℝ) (P : Finset (Fin N) → Prop) (H : ℝ) (n : ℕ) where
  Ω : Type
  ms : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  X : Ω → ℝ
  meas : Measurable X
  hi : ℝ
  hi_le : hi ≤ n*H
  lo_le : -(n*H) ≤ hi
  mem : ∀ᵐ x ∂μ, X x ∈ Set.Icc (-(n*H)) hi
  C : Type
  fC : Fintype C
  α : C → ℝ
  α_nonneg : ∀ q, 0 ≤ α q
  α_sum : ∑ q, α q = 1
  F : C → Finset (Fin N) → Prop
  shift : ∀ q, RightShift v (F q)
  cert : ∀ q S, F q S → P S
  K : ℕ
  I : Type
  O : Type
  fI : Fintype I
  fO : Fintype O
  dI : DecidableEq I
  dO : DecidableEq O
  sizeI : K+Fintype.card I = n*d
  sizeO : K+Fintype.card O = N-n*d
  l : ℝ
  l_ge : nodeRate d n ≤ l
  l_floor : ⌊l+l⌋₊ < K
  l_floor' : ⌊l+l⌋₊ ≤ pairsOf d n
  K_ge : pairsOf d n ≤ K
  tail : open Classical in ∀ z ∈ Set.Ioc (-(n*H)) hi, measuredCutoffTail μ X z =
    ∑ q, α q*tiltedPoolExpect (K := K) (I := I) (O := O) v l (-z*d)
      (fun S => if F q S then (1:ℝ) else 0)

attribute [instance] Child.ms Child.prob Child.fC Child.fI Child.fO Child.dI Child.dO

/-- `P_z(E)` for the pool of a group, in the normal form of the parameters. -/
def poolProb {N : ℕ} (d n : ℕ) (v : Fin N → ℝ) (z : ℝ) (E : Finset (Fin N) → Prop) : ℝ :=
  open Classical in tiltedPoolExpect (K := pairsOf d n) (I := InRest d n) (O := OutRest N d n) v
    (nodeRate d n) (-z*d) fun S => if E S then 1 else 0

/-- `P_z` for the test of a child. -/
def Child.pass {N d : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} {H : ℝ} {n : ℕ}
    (c : Child N d v P H n) (z : ℝ) : ℝ :=
  open Classical in ∑ q, c.α q*tiltedPoolExpect (K := c.K) (I := c.I) (O := c.O) v c.l (-z*d)
    (fun S => if c.F q S then (1:ℝ) else 0)

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}

/-- The numerical conditions of the merge theorems. -/
structure MergeNum (N d a b : ℕ) (v : Fin N → ℝ) (τ H l₁ l₂ : ℝ) : Prop where
  l_pos : 0 < nodeRate d (a+b)
  kappa : (d:ℝ)/nodeRate d (a+b) = 40/(a+b:ℕ)
  sigma : 0 < 2*τ
  gap : ∀ i j, |v i-v j| ≤ 2*τ
  tau : 1/(2*((a+b:ℕ)*d)) ≤ τ/(a+b:ℕ)
  clip : ∀ s t : ℝ, |s| ≤ (a+b:ℕ)*H → |t| ≤ (a+b:ℕ)*H →
    (d:ℝ)/nodeRate d (a+b)*(|s|+|t|)*(2*τ) ≤ 3/100 ∧
    |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*s)|+
      |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*t)| ≤ nodeRate d (a+b)/18 ∧
    |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*s)|+
      |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*t)| ≤ l₁/18 ∧
    |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*s)|+
      |2*τ*(-nodeRate d (a+b)*(d/nodeRate d (a+b))*t)| ≤ l₂/18
  jump : ∀ x y z : Fin N, 0 ≤
    1-(d:ℝ)/nodeRate d (a+b)*((a+b:ℕ)*H)*(max (v x-v y) 0+max (v y-v z) 0)-
      (d:ℝ)/nodeRate d (a+b)*(- -((a+b:ℕ)*H))*(max (v y-v x) 0+max (v z-v y) 0)

theorem merge_num (g : Geo N d a b) (w : ScoreWin N d v τ H) {l₁ l₂ : ℝ}
    (h₁ : nodeRate d a ≤ l₁) (h₂ : nodeRate d b ≤ l₂) : MergeNum N d a b v τ H l₁ l₂ := by
  have hd : (0:ℝ) < d := by exact_mod_cast w.d_pos
  have ha : (1:ℝ) ≤ a := by exact_mod_cast g.a_pos
  have hb : (1:ℝ) ≤ b := by exact_mod_cast g.b_pos
  have hab : (a:ℝ) ≤ b+1 := by exact_mod_cast g.ab
  have hba : (b:ℝ) ≤ a+1 := by exact_mod_cast g.ba
  have hm : (1:ℝ) ≤ (a+b:ℕ) := by push_cast; linarith
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (w.bound ⟨0,by have := w.two_le; omega⟩)
  have key : (1:ℝ)/120*((a+b:ℕ)*d) ≤ nodeRate d (a+b) := by
    unfold nodeRate; push_cast; nlinarith [mul_pos (by linarith : (0:ℝ) < a+b) hd]
  have k₁ : (1:ℝ)/120*((a+b:ℕ)*d) ≤ l₁ := by
    refine le_trans ?_ h₁; unfold nodeRate; push_cast
    have : ((a:ℝ)+b)*d ≤ (3*a)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith
  have k₂ : (1:ℝ)/120*((a+b:ℕ)*d) ≤ l₂ := by
    refine le_trans ?_ h₂; unfold nodeRate; push_cast
    have : ((a:ℝ)+b)*d ≤ (3*b)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith
  obtain ⟨r₁,r₂,r₃,-,r₅,r₆⟩ := normalized_merge_window v d τ 1 H (1/120) (a+b:ℕ)
    (nodeRate d (a+b)) l₁ l₂ hd hτ w.tau_le (by simpa using w.two_le) w.bound
    (by simpa using w.norm) one_pos w.H_nonneg (by norm_num) hm key k₁ k₂
    (by linarith [w.small])
  have hl : 0 < nodeRate d (a+b) := lt_of_lt_of_le (by positivity) key
  refine ⟨hl,?_,r₁,r₂,r₃,?_,?_⟩
  · unfold nodeRate; field_simp
  · simpa only [one_mul] using r₅
  · simpa only [one_mul] using r₆

theorem rate_tilt {l : ℝ} (hl : 0 < l) (z : ℝ) : -l*((d:ℝ)/l)*z = -z*d := by
  field_simp

end
end WindowHomogeneous
