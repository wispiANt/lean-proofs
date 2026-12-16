module

public import FH.Volume

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

def row (X : ι → Sq n) : Matrix n (n × ι) ℂ := Matrix.of fun i j => X j.2 i j.1

omit [DecidableEq n] [DecidableEq ι] in
lemma row_mul (X Y : ι → Sq n) : row X * (row Y)ᴴ = ∑ i, X i * (Y i)ᴴ := by
  ext i j
  simp only [mul_apply,Fintype.sum_prod_type,conjTranspose_apply, row,of_apply,Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq n] in
lemma row_block (X Y : ι → Sq n) :
    row X * blockDiagonal Y = row fun i => X i * Y i := by
  ext i ⟨j,l⟩
  simp [row,mul_apply,Fintype.sum_prod_type,blockDiagonal_apply]

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
lemma mul_row (A : Sq n) (X : ι → Sq n) : A * row X = row fun i => A * X i := by
  ext i j
  simp [row,mul_apply]

lemma block_iso {X : ι → Sq n} (h : ∀ i, Iso (X i)) : Iso (blockDiagonal X) := by
  unfold Iso at *
  rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
  simp_rw [h]
  exact blockDiagonal_one

omit [Fintype n] [DecidableEq n] [Fintype ι] in
lemma block_reg {X : ι → ℂ → Sq n} (h : ∀ i, Regular (X i)) :
    Regular (fun z => blockDiagonal fun i => X i z) := by
  intro i j
  simp only [blockDiagonal_apply]
  by_cases e : i.2 = j.2
  · simp only [if_pos e]; exact h _ _ _
  · simp only [if_neg e]; exact Strip.const _

def bp (A : ι → PD n) (x : ℝ) := blockDiagonal fun i => (A i).pow x
omit [Fintype ι] in
@[simp] lemma bp_adj (A : ι → PD n) (x : ℝ) : (bp A x)ᴴ = bp A x := by simp [bp]
lemma bp_add (A : ι → PD n) (x y : ℝ) : bp A x * bp A y = bp A (x+y) := by
  simp only [bp,← blockDiagonal_mul,PD.plus]
omit [Fintype ι] in
@[simp] lemma bp_zero (A : ι → PD n) : bp A 0 = 1 := by
  unfold bp
  simp_rw [PD.pow_zero]
  exact blockDiagonal_one

variable {k : ℕ} {a b u : ℝ}

lemma Bound.blocks (A T : ι → PD n) (x y : ℝ) {W : Sq (n × ι)}
    (h : Bound k W a) (g : Bound k (bp A x * W * bp T y) b)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Bound k (bp A (x*u) * W * bp T (y*u)) (a ^ (1-u) * b ^ u) := by
  let f := fun (P : ι → PD n) (s : ℝ) (z : ℂ) => blockDiagonal fun i => (P i).flow (s*z)
  have reg (P : ι → PD n) (s : ℝ) : Regular (f P s) := block_reg fun i => (P i).regular s
  have im (P : ι → PD n) (s : ℝ) (z : ℂ) (hz : z.re = 0) : Iso (f P s z) :=
    block_iso fun i => (P i).imaginary _ (by simp [mul_re,hz])
  have rev (P : ι → PD n) (s : ℝ) (z : ℂ) (hz : z.re = 0) : Iso (f P s z)ᴴ := by
    rw [Iso,conjTranspose_conjTranspose,mul_eq_one_comm]
    exact im P s z hz
  have real (P : ι → PD n) (s : ℝ) : bp P (s*u) = f P s u := by simp [bp,f,PD.pow]
  rw [real,real]
  apply Bound.interpolate (((reg A x).mul (Regular.const W)).mul (reg T y)) _ _ hu
  · exact fun z hz => (h.left (rev A x z hz)).right (im T y z hz)
  · intro z hz
    have l : f A x z = f A x (z-1) * bp A x := by
      simp only [bp,f,← blockDiagonal_mul,PD.pow,PD.add,show (x:ℂ)*(z-1)+x = x*z by ring]
    have r : f T y z = bp T y * f T y (z-1) := by
      simp only [bp,f,← blockDiagonal_mul,PD.pow,PD.add,show (y:ℂ)+y*(z-1) = y*z by ring]
    rw [l,r]
    simpa only [Matrix.mul_assoc] using
      (g.left (rev A x (z-1) (by simp [hz]))).right (im T y (z-1) (by simp [hz]))

lemma Bound.mixed (A : PD n) (T : ι → PD n) (x y : ℝ) {Z : Matrix n (n × ι) ℂ}
    (h : Bound k Z a) (g : Bound k (A.pow x * Z * bp T y) b)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Bound k (A.pow (x*u) * Z * bp T (y*u)) (a ^ (1-u) * b ^ u) := by
  let f := fun (z : ℂ) => blockDiagonal fun i => (T i).flow (y*z)
  have reg : Regular f := block_reg fun i => (T i).regular y
  have im (z : ℂ) (hz : z.re = 0) : Iso (f z) :=
    block_iso fun i => (T i).imaginary _ (by simp [mul_re,hz])
  have rev (z : ℂ) (hz : z.re = 0) : Iso (A.flow (x*z))ᴴ := by
    rw [PD.adj]
    exact A.imaginary _ (by simp [mul_re,hz])
  rw [show bp T (y*u) = f u by simp [bp,f,PD.pow],PD.pow,ofReal_mul]
  apply Bound.interpolate (((A.regular x).mul (Regular.const Z)).mul reg) _ _ hu
  · exact fun z hz => (h.left (rev z hz)).right (im z hz)
  · intro z hz
    have r : f z = bp T y * f (z-1) := by
      simp only [bp,f,← blockDiagonal_mul,PD.pow,PD.add,show (y:ℂ)+y*(z-1) = y*z by ring]
    rw [show (x:ℂ)*z = x*(z-1)+(x:ℂ) by ring,← PD.add,r]
    simpa only [Matrix.mul_assoc,PD.pow] using
      (g.left (rev (z-1) (by simp [hz]))).right (im (z-1) (by simp [hz]))

variable [Nonempty ι]
def total (A : ι → PD n) : PD n :=
  ⟨∑ i, (A i).val, Matrix.posDef_sum univ_nonempty fun i _ => (A i).pos⟩

omit [DecidableEq ι] in
lemma coisometry (A : ι → PD n) :
    Iso ((total A).pow (-(1/2)) * row (fun i => (A i).pow (1/2)))ᴴ := by
  have e : ∑ i, (A i).pow (1/2) * ((A i).pow (1/2))ᴴ = (total A).val := by
    simp only [PD.herm,PD.plus,add_halves,PD.pow_one,total]
  rw [Iso,conjTranspose_conjTranspose,conjTranspose_mul,PD.herm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (row _),row_mul,e]
  conv => lhs; rhs; lhs; rw [← (total A).pow_one]
  rw [PD.plus,PD.plus,show -(1/2:ℝ)+(1+ -(1/2)) = 0 by ring,PD.pow_zero]

lemma reduce (A T : ι → PD n) (Z : ι → Sq n) {s y : ℝ} (hs : 1 ≤ s)
    (h : Bound k (blockDiagonal Z) a)
    (g : Iso (bp A (-(s/2)) * blockDiagonal Z * bp T y)) :
    Bound k ((total A).pow (-(1/2)) * row Z * bp T (y*(1/s))) (a ^ (1-1/s)) := by
  have sp : 0 < s := by linarith
  have q := h.blocks A T _ _ g.bound (u := 1/s)
    ⟨(one_div_pos.mpr sp).le,div_le_one_of_le₀ hs sp.le⟩
  rw [Real.one_rpow,mul_one,show -(s/2)*(1/s) = -(1/2) by field_simp] at q
  have b := q.left (coisometry A)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (row _),bp,row_block] at b
  simpa only [PD.plus,add_neg_cancel,PD.pow_zero,show row (fun _ : ι => (1 : Sq n)) *
    blockDiagonal Z = row Z by rw [row_block]; simp, Matrix.mul_assoc] using b
end FH
