module

public import Four.DerivTrace
public import Four.CyclicTrace

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1000000
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

def slope (X B V : M) (h : ℝ) :=
  cycle (V*B+B*V) X X X + 2*h*cycle B V X X + 2*h*cycle B X V X + 2*h*cycle B X X V

omit [NeZero n] in
lemma scale₁ (t : ℝ) (A B C D : M) :
    cycle (t • A) B C D = t * cycle A B C D := by
  rw [cycle,Matrix.smul_mul,tr_smul]; rfl
lemma scale₂ (t : ℝ) (A B C D : M) :
    cycle A (t • B) C D = t * cycle A B C D := by
  rw [cycle_rot A,scale₁,cycle_rot A]
lemma scale₃ (t : ℝ) (A B C D : M) :
    cycle A B (t • C) D = t * cycle A B C D := by
  rw [cycle_rot A,scale₂,cycle_rot A]
lemma scale₄ (t : ℝ) (A B C D : M) :
    cycle A B C (t • D) = t * cycle A B C D := by
  rw [cycle_rot A,scale₃,cycle_rot A]

lemma slope_scale (X B V : M) (h : ℝ) :
    slope (h • X) (h • B) V h = h^4 * slope X B V 1 := by
  simp only [slope,Matrix.mul_smul,Matrix.smul_mul,← smul_add,scale₁,scale₂,scale₃,scale₄]
  ring

lemma slope_one {X B V : M} (x : Xᴴ = X) (b : Bᴴ = B) (v : Vᴴ = V) :
    slope X B V 1 = 2 * derivativeScore V X B := by
  have a : cycle (V*B+B*V) X X X = 2 * tr (V * multiplier E X X X * B) := by
    rw [cycle,Matrix.add_mul,tr_add]
    have e : tr (V*B*multiplier E X X X) = tr (V*multiplier E X X X*B) := by
      rw [← tr_star,conjTranspose_mul,conjTranspose_mul,multiplier_adj x x x,b,v,
        ← Matrix.mul_assoc,cyc _ V,← Matrix.mul_assoc]
    rw [e,Matrix.mul_assoc B V,cyc B,two_mul]
  have c : cycle B X V X = cycle V X B X := by
    rw [cycle_rot B,cycle_rot X]
  have g : cycle B X X V = cycle V X X B := by
    rw [reverse_cycle b x x v,cycle_rot B]
  rw [slope,a,cycle_rot B V,c,g,derivativeScore]
  change _ = 2 * (_ + 2 * cycle V X X B + cycle V X B X)
  ring

lemma slope_sum {ι : Type*} (s : Finset ι) (V : ι → M) (X B : M) (h : ℝ) :
    slope X B (∑ i ∈ s, V i) h = ∑ i ∈ s, slope X B (V i) h := by
  have e (P : M) : slope X B P h =
      cycle (P*B+B*P) X X X + 2*h*cycle P X X B + 2*h*cycle P X B X + 2*h*cycle P B X X := by
    rw [slope,cycle_rot B P,cycle_rot B X P,cycle_rot X P,cycle_rot B X X,cycle_rot X X,
      cycle_rot X P B]
  simp only [e,cycle,Matrix.sum_mul,Matrix.add_mul,tr_add,tr_finset,
    sum_add_distrib,mul_sum]

/-- Homogeneous slope estimate at any positive clipping height. -/
theorem slope_bound (p : Cyclic n) (hn : 8 ≤ n) {X B V : M} {h : ℝ} (hh : 0 < h)
    (hx : 0 ≤ X) (hu : X ≤ h • (1 : M)) (hl : -X ≤ B) (hr : B ≤ X)
    (hv : Proj V) (he : X*V = h • V) :
    slope X B V h ≤ 8*h^4*tr V ∧
    (slope X B V h = 8*h^4*tr V → ∀ i, i ≠ 0 → p.twist i X * V = 0) := by
  let A := h⁻¹ • X
  let C := h⁻¹ • B
  have a : 0 ≤ A := scalePos (inv_pos.mpr hh).le hx
  have u : A ≤ 1 := by
    apply sub_nonneg.mp
    simpa only [A,smul_sub,inv_smul_smul₀ hh.ne'] using
      scalePos (inv_pos.mpr hh).le (sub_nonneg.mpr hu)
  have l : -A ≤ C := by
    apply sub_nonneg.mp
    simpa only [A,C,smul_sub,smul_neg] using
      scalePos (inv_pos.mpr hh).le (sub_nonneg.mpr hl)
  have r : C ≤ A := by
    apply sub_nonneg.mp
    simpa only [A,C,smul_sub] using scalePos (inv_pos.mpr hh).le (sub_nonneg.mpr hr)
  have e : A * V = V := by rw [show A = h⁻¹ • X from rfl,Matrix.smul_mul,he,inv_smul_smul₀ hh.ne']
  have c : Cᴴ = C := by
    have f := herm (sub_nonneg.mpr r)
    rw [conjTranspose_sub,herm a] at f
    exact sub_right_inj.mp f
  have s : slope X B V h = h^4 * (2 * derivativeScore V A C) := by
    rw [← slope_one (herm a) c hv.adj,← slope_scale]
    simp only [A,C,smul_inv_smul₀ hh.ne']
  obtain ⟨a₁,a₂⟩ := trace_bound p hn a u l r hv e
  rw [s,show 8*h^4*tr V = h^4*(2*(4*tr V)) by ring]
  have hp := pow_pos hh 4
  refine ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a₁ (by norm_num)) hp.le,?_⟩
  intro eq i hi
  have z := a₂ (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (mul_left_cancel₀ hp.ne' eq)) i hi
  rw [← smul_inv_smul₀ hh.ne' X,p.twist_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  rw [p.twist_eq] at z
  rw [z,smul_zero]

/-- The estimate after summing over active rays, with equality on every ray. -/
theorem active_bound (p : Cyclic n) (hn : 8 ≤ n) {X B : M} {h : ℝ} (hh : 0 < h)
    (hx : 0 ≤ X) (hu : X ≤ h • (1 : M)) (hl : -X ≤ B) (hr : B ≤ X)
    {ι : Type*} (s : Finset ι) (V : ι → M)
    (hv : ∀ i ∈ s, Proj (V i)) (ht : ∀ i ∈ s, tr (V i) = 1)
    (he : ∀ i ∈ s, X*V i = h • V i) :
    slope X B (∑ i ∈ s, V i) h ≤ 8*h^4*(s.card : ℝ) ∧
    (slope X B (∑ i ∈ s, V i) h = 8*h^4*(s.card : ℝ) →
      ∀ i ∈ s, ∀ a, a ≠ 0 → p.twist a X * V i = 0) := by
  have b (i : ι) (hi : i ∈ s) := slope_bound p hn hh hx hu hl hr (hv i hi) (he i hi)
  have g (i : ι) (hi : i ∈ s) : slope X B (V i) h ≤ 8*h^4 := by
    simpa only [ht i hi,mul_one] using (b i hi).1
  have e : 8*h^4*(s.card : ℝ) = ∑ _i ∈ s, 8*h^4 := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [slope_sum,e]
  refine ⟨sum_le_sum g,fun eq i hi => (b i hi).2 ?_⟩
  rw [ht i hi,mul_one]
  exact (sum_eq_sum_iff_of_le g).mp eq i hi
