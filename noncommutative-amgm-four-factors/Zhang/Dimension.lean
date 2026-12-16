module

public import Zhang.Frames
public import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

def ip (x y : n → K) := star x ⬝ᵥ y

lemma flip (h : ip x y = 0) : ip y x = 0 := by
  unfold ip at *
  rw [star_dotProduct,h,star_zero]

lemma move (h : Mᴴ = M) (x y : n → K) : ip (M *ᵥ x) y = ip x (M *ᵥ y) := by
  unfold ip
  rw [star_mulVec,h,dotProduct_mulVec]

lemma left (a : ℝ) (x y : n → K) : ip (a • x) y = a • ip x y := by
  simp only [ip,star_smul,star_trivial,smul_dotProduct]

lemma right (a : ℝ) (x y : n → K) : ip x (a • y) = a • ip x y := dotProduct_smul _ _ _

lemma orth (h : Mᴴ = M) (a : M *ᵥ x = r • x) (b : M *ᵥ y = q • y) (c : r ≠ q) :
    ip x y = 0 := by
  have e := move h x y
  rw [a,b,left,right] at e
  exact (smul_eq_zero.mp (by rw [sub_smul,e,sub_self] : (r-q) • ip x y = 0)).resolve_left
    (sub_ne_zero.mpr c)

lemma length_eq (h : Mᴴ = M) (a : M *ᵥ x = y) (b : M *ᵥ y = r • x) :
    ip y y = r • ip x x := by
  simpa only [a,b,right] using move h x y

lemma ip_ne (hx : x ≠ 0) : ip x x ≠ 0 := mt dotProduct_star_self_eq_zero.mp hx

lemma dim {m : ℕ} (v : Fin m → n → K) (h : ∀ i, ip (v i) (v i) ≠ 0)
    (g : ∀ i j, i ≠ j → ip (v i) (v j) = 0) : m ≤ Fintype.card n := by
  have li : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have e := congrArg (fun y => star (v i) ⬝ᵥ y) ha
    simp only [dotProduct_sum,dotProduct_smul,dotProduct_zero,smul_eq_mul] at e
    rw [Finset.sum_eq_single i] at e
    · exact (mul_eq_zero.mp e).resolve_right (h i)
    · intro j _ hj
      rw [show star (v i) ⬝ᵥ v j = 0 from g i j hj.symm,mul_zero]
    · simp
  simpa using li.fintype_card_le_finrank

theorem LowerFrame.gram (a : LowerFrame P E Q F r x y z) (d : Data P E Q F) (hr : Root r) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip y z = 0 ∧
    ip y y = (r/3) • ip x x ∧ ip z z = (1-r) • ip x x := by
  have h := herm d.pp
  have pz : P *ᵥ z = (0:ℝ) • z := by rw [a.pz,zero_smul]
  exact ⟨orth h a.px a.py (by linarith [hr.lo]),orth h a.px pz (by linarith [hr.lo]),
    orth h a.py pz (by norm_num),length_eq d.e a.ex a.ey,length_eq d.j a.fx a.fz⟩

theorem UpperFrame.gram (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip x w = 0 ∧ ip y z = 0 ∧ ip y w = 0 ∧ ip z w = 0 ∧
    ip y y = (2*p/3) • ip x x ∧ ip z z = (1/3:ℝ) • ip y y ∧ ip w w = δ • ip x x := by
  have h := herm d.pp
  have pz : P *ᵥ z = (0:ℝ) • z := by rw [a.pz,zero_smul]
  have pw : P *ᵥ w = (0:ℝ) • w := by rw [a.pw,zero_smul]
  have xw := orth h a.px pw (by norm_num [p])
  refine ⟨orth h a.px a.py (by norm_num [p]),orth h a.px pz (by norm_num [p]),xw,
    orth h a.py pz (by norm_num),orth h a.py pw (by norm_num),?_,length_eq d.e a.ex a.ey,
    length_eq d.j a.fy a.fz,?_⟩
  · rw [← a.fy,move d.j,a.fw]
    exact dotProduct_zero _
  · have b := move (herm d.qq) x w
    rw [a.qx,a.qw] at b
    unfold ip at b xw ⊢
    simpa only [star_add,star_smul,star_trivial,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,xw,smul_zero,zero_add,add_zero] using b

theorem LowerFrame.minimum (a : LowerFrame P E Q F r x y z) (d : Data P E Q F) (hr : Root r) :
    3 ≤ Fintype.card n := by
  obtain ⟨xy,xz,yz,yy,zz⟩ := a.gram d hr
  have xx := ip_ne a.nz
  apply dim ![x,y,z]
  · intro i
    fin_cases i <;> simp [yy,zz,xx,show r ≠ 0 by linarith [hr.lo],sub_ne_zero.mpr hr.hi.ne']
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [xy,xz,yz,flip xy,flip xz,flip yz]

theorem UpperFrame.minimum (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    4 ≤ Fintype.card n := by
  obtain ⟨xy,xz,xw,yz,yw,zw,yy,zz,ww⟩ := a.gram d
  have xx := ip_ne a.nz
  apply dim ![x,y,z,w]
  · intro i
    fin_cases i <;> norm_num [yy,zz,ww,xx,p,δ,smul_ne_zero]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [xy,xz,xw,yz,yw,zw,flip xy,flip xz,flip xw,flip yz,flip yw,flip zw]

/-- Common invariance of a predicate under all four operators. -/
def Stable (P E Q F : Mat n K) (W : (n → K) → Prop) :=
  ∀ v, W v → W (P *ᵥ v) ∧ W (E *ᵥ v) ∧ W (Q *ᵥ v) ∧ W (F *ᵥ v)

lemma ip_add (x y z : n → K) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,star_add,add_dotProduct]

lemma ip_zero (v : n → K) : ip 0 v = 0 := by simp [ip]

/-- The displayed block reduces all four operators. -/
theorem LowerFrame.complement (a : LowerFrame P E Q F r x y z) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0) := by
  rintro v ⟨i,j,l⟩
  simp only [← move (herm d.pp),← move d.e,← move (herm d.qq),← move d.j,
    a.px,a.py,a.pz,a.ex,a.ey,a.ez,a.qx,a.qy,a.qz,a.fx,a.fy,a.fz,
    left,i,j,l,smul_zero,ip_zero,and_self]

theorem UpperFrame.complement (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0 ∧ ip w v = 0) := by
  rintro v ⟨i,j,l,t⟩
  simp only [← move (herm d.pp),← move d.e,← move (herm d.qq),← move d.j,
    a.px,a.py,a.pz,a.pw,a.ex,a.ey,a.ez,a.ew,a.qx,a.qy,a.qz,a.qw,a.fx,a.fy,a.fz,a.fw,
    ip_add,left,i,j,l,t,smul_zero,ip_zero,zero_add,and_self]

theorem UpperFrame.has_slack (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    P+Q ≠ 1 := by
  intro e
  have l := congrArg (fun M : Mat n K => M *ᵥ x) e
  simp only [add_mulVec,a.px,a.qx,one_mulVec] at l
  have h := congrArg (fun v => ip v x) l
  have xw := (a.gram d).2.2.1
  simp only [ip_add,left,flip xw,add_zero] at h
  have r : (p+α-1) • ip x x = 0 := by rw [sub_smul,add_smul,h,one_smul,sub_self]
  exact smul_ne_zero (by norm_num [p,α]) (ip_ne a.nz) r
