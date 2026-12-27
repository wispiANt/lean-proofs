module

public import Four.Expansion
public import UI3.Count

@[expose] public section

open Finset Recht.Three
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Fix the last label at zero. This removes the common translation before
inclusion-exclusion, leaving only the partitions of three indices. -/
def edges (n : ℕ) [NeZero n] : Triple n ≃ Triple n where
  toFun x := (x.1-x.2.1,x.2.1-x.2.2,x.2.2)
  invFun y := (y.1+(y.2.1+y.2.2),y.2.1+y.2.2,y.2.2)
  left_inv x := by simp
  right_inv y := by simp

omit [NeZero n] in
lemma distinct_sum (f g h : Fin n → ℂ) :
    (∑ i, off (fun i j k => f i * g j * h k) i) =
    (∑ i, f i) * (∑ i, g i) * (∑ i, h i) -
    (∑ i, f i * g i) * (∑ i, h i) -
    (∑ i, f i) * (∑ i, g i * h i) -
    (∑ i, f i * h i) * (∑ i, g i) +
    2 * (∑ i, f i * g i * h i) := by
  simp only [exclude,sum_add_distrib,sum_sub_distrib]
  have e (i j) : f i * g j * h j = f i * (g j * h j) := mul_assoc ..
  have t (i j) : f i * g j * h i = f i * h i * g j := by ring
  simp only [e,t,← sum_mul,← mul_sum]
  ring

namespace Cyclic
variable (p : Cyclic n)

def charNZ (a i : Fin n) : ℂ := if i = 0 then 0 else star (p.w a i)

lemma char_mul (a b i : Fin n) :
    p.charNZ a i * p.charNZ b i = p.charNZ (a+b) i := by
  unfold charNZ
  rw [p.symm (a+b),p.add,p.symm i a,p.symm i b,star_mul]
  split <;> simp [mul_comm]

def moment (a : Fin n) : ℂ := (if a = 0 then (n : ℂ) else 0) - 1

lemma char_sum (a : Fin n) : ∑ i, p.charNZ a i = moment a := by
  have e (i) : p.charNZ a i = star (p.w i a) - (if i = 0 then 1 else 0) := by
    rw [charNZ,p.symm a i]
    split
    · subst i; rw [p.symm,p.zero]; simp
    · simp
  have h := p.ortho 0 a
  simp only [p.zero,one_mul] at h
  simp only [e,sum_sub_distrib,h,sum_ite_eq',mem_univ,ite_true,moment]
  split_ifs <;> grind

lemma anchored (a b c i j k : Fin n) :
    mask (edges n (i,j,k)) * star (p.wave (a,b,c) (edges n (i,j,k))) =
    if distinct i j k then p.charNZ a i * p.charNZ (b-a) j * p.charNZ (c-b) k else 0 := by
  have m := edge_mask i j k 0
  rw [sub_zero] at m
  change mask (i-j,j-k,k) * star (p.w a (i-j) * p.w b (j-k) * p.w c k) = _
  rw [m,p.sub,p.sub,p.symm b j]
  simp only [charNZ,distinct,p.symm (b-a) j,p.symm (c-b) k,p.sub,
    p.symm j a,p.symm k b,p.symm k c,star_mul,star_star]
  split_ifs <;> first | ring1 | grind

/-- Closed scalar expression for the Fourier coefficients in (3). -/
def polynomial (u v w : Fin n) :=
  moment u * moment v * moment w - moment (u+v) * moment w -
    moment u * moment (v+w) - moment (u+w) * moment v + 2 * moment (u+v+w)

theorem weight_eq (a b c : Fin n) :
    p.weight (a,b,c) = ((Recht.rate n)⁻¹ : ℝ) •
      ((n : ℂ)⁻¹^3 * polynomial a (b-a) (c-b)) := by
  unfold weight coeff
  rw [← Equiv.sum_comp (edges n)]
  simp only [Fintype.sum_prod_type,p.anchored]
  have h := distinct_sum (p.charNZ a) (p.charNZ (b-a)) (p.charNZ (c-b))
  unfold off at h
  rw [h]
  simp only [p.char_mul,p.char_sum,polynomial]

end Cyclic
end
end UI4
