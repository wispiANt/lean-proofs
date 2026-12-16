module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex Complex.HadamardThreeLines
open scoped Matrix
set_option maxHeartbeats 800000

structure Strip (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bound : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ M

namespace Strip
variable {f g : ℂ → ℂ}
lemma const (c : ℂ) : Strip (fun _ => c) :=
  ⟨differentiable_const _, ‖c‖, fun _ _ => le_rfl⟩

lemma add (a : Strip f) (b : Strip g) : Strip (fun z => f z + g z) := by
  obtain ⟨u,h⟩ := a.bound
  obtain ⟨v,l⟩ := b.bound
  exact ⟨a.diff.add b.diff,u+v,fun z hz => (norm_add_le ..).trans (add_le_add (h z hz) (l z hz))⟩

lemma mul (a : Strip f) (b : Strip g) : Strip (fun z => f z * g z) := by
  obtain ⟨u,h⟩ := a.bound
  obtain ⟨v,l⟩ := b.bound
  refine ⟨a.diff.mul b.diff,u*v,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h z hz) (l z hz) (norm_nonneg _) ((norm_nonneg _).trans (h z hz))

lemma exponential (x : ℝ) : Strip (fun z => Complex.exp (x*z)) := by
  refine ⟨(differentiable_const _ |>.mul differentiable_id).cexp, Real.exp |x|, ?_⟩
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  rw [norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self x) hz.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hz.2))

variable {ι : Type*}
lemma sum (s : Finset ι) {a : ℂ → ι → ℂ} (h : ∀ i, Strip (fun z => a z i)) :
    Strip (fun z => ∑ i ∈ s, a z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (s : Finset ι) {a : ℂ → ι → ℂ} (h : ∀ i, Strip (fun z => a z i)) :
    Strip (fun z => ∏ i ∈ s, a z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma interpolate (h : Strip f) {a b u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a) (hb : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ b) :
    ‖f u‖ ≤ a ^ (1-u) * b ^ u := by
  obtain ⟨M,hM⟩ := h.bound
  exact norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := u) hu
    h.diff.diffContOnCl ⟨M,by rintro _ ⟨z,hz,rfl⟩; exact hM z hz⟩ ha hb
end Strip

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
def Regular (X : ℂ → Matrix m n ℂ) := ∀ i j, Strip fun z => X z i j

omit [Fintype m] [Fintype n] in
lemma Regular.const (X : Matrix m n ℂ) : Regular (fun _ => X) := fun _ _ => Strip.const _

omit [Fintype m] [Fintype p] in
lemma Regular.mul {X : ℂ → Matrix m n ℂ} {Y : ℂ → Matrix n p ℂ}
    (h : Regular X) (g : Regular Y) : Regular (fun z => X z * Y z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Strip.sum _ (a := fun z l => X z i l * Y z l j) (fun l => (h i l).mul (g l j))

lemma Regular.det [DecidableEq n] {X : ℂ → Matrix n n ℂ} (h : Regular X) :
    Strip (fun z => (X z).det) := by
  simp only [Matrix.det_apply']
  apply Strip.sum
  intro σ
  apply Strip.mul (Strip.const _)
  exact Strip.prod _ (a := fun z i => X z (σ i) i) (fun i => h _ _)

def Iso [DecidableEq n] (U : Matrix m n ℂ) : Prop := Uᴴ * U = 1

def Bound (k : ℕ) (X : Matrix m n ℂ) (a : ℝ) : Prop :=
  ∀ (U : Matrix m (Fin k) ℂ) (V : Matrix n (Fin k) ℂ), Iso U → Iso V →
    ‖(Uᴴ * X * V).det‖ ≤ a

variable {k : ℕ} {a b : ℝ}

lemma Bound.interpolate {X : ℂ → Matrix m n ℂ} (h : Regular X)
    (ha : ∀ z : ℂ, z.re = 0 → Bound k (X z) a)
    (hb : ∀ z : ℂ, z.re = 1 → Bound k (X z) b)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Bound k (X u) (a ^ (1-u) * b ^ u) := by
  intro U V hU hV
  exact (((Regular.const Uᴴ).mul h).mul (Regular.const V)).det.interpolate hu
    (fun z e => ha z e U V hU hV) (fun z e => hb z e U V hU hV)

lemma Bound.adj {X : Matrix m n ℂ} (h : Bound k X a) : Bound k Xᴴ a := by
  intro U V u v
  have e := h V U v u
  simpa [Matrix.mul_assoc] using (show ‖(Vᴴ * X * U)ᴴ.det‖ ≤ a by rw [Matrix.det_conjTranspose]; simpa using e)

omit [Fintype p] in
lemma Iso.mul [DecidableEq n] [DecidableEq p] {X : Matrix m n ℂ} {Y : Matrix n p ℂ}
    (h : Iso X) (g : Iso Y) : Iso (X * Y) := by
  unfold Iso at *
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,h,Matrix.one_mul,g]

lemma Bound.left [DecidableEq p] {X : Matrix m n ℂ} {R : Matrix p m ℂ}
    (h : Bound k X a) (e : Iso Rᴴ) : Bound k (R * X) a := by
  intro U V u v
  simpa [Matrix.mul_assoc] using h _ _ (e.mul u) v

end FH
