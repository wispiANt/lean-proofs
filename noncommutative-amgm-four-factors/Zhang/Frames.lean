module

public import Zhang.Numerals
public import Zhang.Norm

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

lemma Coupling.actions (h : Coupling P E Q M q x) (px : P *ᵥ x = u • x) :
    P *ᵥ (E *ᵥ x) = (1-q) • (E *ᵥ x) ∧
    Q *ᵥ (E *ᵥ x) = q • (E *ᵥ x) ∧ E *ᵥ (E *ᵥ x) = (u*(1-q)) • x := by
  let v := E *ᵥ x
  let l := M *ᵥ v
  have a := h.plus
  have b := h.minus
  have s := h.sl
  simp only [add_mulVec,sub_mulVec,mulVec_sub,mulVec_add,mulVec_smul,px] at a b
  simp only [sub_mulVec,one_mulVec,h.eig] at s
  have pl : P *ᵥ l = (1-q) • l := by
    unfold l v
    linear_combination (norm := module) -s
  have el : E *ᵥ l = (k*u) • x := by
    unfold l v
    linear_combination (norm := module) -(1/2:ℝ) • a - (1/2:ℝ) • b
  have e : k • v = (1-q) • l := by
    rw [← pl]
    unfold l v
    linear_combination (norm := module) (1/2:ℝ) • a - (1/2:ℝ) • b
  have ql : Q *ᵥ l = q • l := h.eig
  have hk : k ≠ 0 := by norm_num [k]
  change P *ᵥ v = _ • v ∧ Q *ᵥ v = _ • v ∧ E *ᵥ v = _
  refine ⟨?_,?_,?_⟩ <;> rw [← smul_right_inj hk]
  · rw [← mulVec_smul,e,mulVec_smul,pl,smul_comm k,e]
  · rw [← mulVec_smul,e,mulVec_smul,ql,smul_comm k,e,smul_comm q]
  · rw [← mulVec_smul,e,mulVec_smul,el]
    module

lemma signed_kernel (a : 0 ≤ P+E) (b : 0 ≤ P-E) (h : P *ᵥ x = 0) :
    E *ᵥ x = 0 := by
  have g := ((cert a).add (cert b)).kill x (by
    rw [add_mulVec,add_mulVec,sub_mulVec,h]; abel)
  simpa [add_mulVec,h] using g.1

lemma Data.zeroPE (d : Data P E Q F) (h : Q *ᵥ z = z) : P *ᵥ z = 0 ∧ E *ᵥ z = 0 := by
  have g := ((cert d.pp).add (cert d.slack)).kill z (by
    simp only [add_mulVec,sub_mulVec,one_mulVec,h]; abel)
  exact ⟨g.1,signed_kernel d.pe d.me g.1⟩

/-- Actions in the basis x, y = Ex, z = Fx. -/
structure LowerFrame (P E Q F : Mat n K) (r : ℝ) (x y z : n → K) : Prop where
  nz : x ≠ 0
  px : P *ᵥ x = r • x
  py : P *ᵥ y = (1/3:ℝ) • y
  pz : P *ᵥ z = 0
  ex : E *ᵥ x = y
  ey : E *ᵥ y = (r/3) • x
  ez : E *ᵥ z = 0
  qx : Q *ᵥ x = (1-r) • x
  qy : Q *ᵥ y = (2/3:ℝ) • y
  qz : Q *ᵥ z = z
  fx : F *ᵥ x = z
  fy : F *ᵥ y = 0
  fz : F *ᵥ z = (1-r) • x

theorem Data.lower_iff (d : Data P E Q F) (hr : Root r) (nx : x ≠ 0) :
    word P E Q F *ᵥ x = -(f r • x) ↔ ∃ y z, LowerFrame P E Q F r x y z := by
  constructor
  · intro h
    obtain ⟨⟨px,qpx⟩,a,g,l,j⟩ := (d.lower hr).kill x (by
      rw [add_mulVec,smul_mulVec,one_mulVec,h,add_neg_cancel])
    have nr : r ≠ 0 := by linarith [hr.lo]
    rw [px,mulVec_smul,smul_comm (1-r),smul_right_inj nr] at qpx
    rw [px,mulVec_smul,mulVec_smul,smul_right_inj nr] at g
    rw [px,mulVec_smul,smul_eq_zero] at l
    have fz := l.resolve_left nr
    rw [sub_mulVec,qpx,← mulVec_mulVec,sub_eq_zero] at fz
    obtain ⟨py,qy,ey⟩ := a.actions px
    obtain ⟨pz,ez⟩ := d.zeroPE g
    exact ⟨_,_,nx,px,by rw [py]; module,pz,rfl,by rw [ey]; module,ez,qpx,qy,g,rfl,j,fz.symm⟩
  · rintro ⟨y,z,h⟩
    simp only [word,sub_mulVec,← mulVec_mulVec,mulVec_sub,mulVec_smul,mulVec_zero,
      h.px,h.ex,h.ey,h.qx,h.qy,h.fx,h.fy,h.fz,f,k]
    module

theorem Data.norm_iff (d : Data P E Q F) (hr : Root r) :
    ‖word P E Q F‖ = f r ↔ ∃ x y z, LowerFrame P E Q F r x y z := by
  rw [d.norm_eq hr]
  exact ⟨fun ⟨_,nx,h⟩ => ⟨_,(d.lower_iff hr nx).mp h⟩,
    fun ⟨x,y,z,h⟩ => ⟨x,h.nz,(d.lower_iff hr h.nz).mpr ⟨y,z,h⟩⟩⟩

def α : ℝ := 11/86
open scoped AMGMNumerals in
def γ : ℝ := 16/43
open scoped AMGMNumerals in
def δ : ℝ := 88/1849

/-- Actions in the basis x, y = Ex, z = Fy, w = Qx - αx. -/
structure UpperFrame (P E Q F : Mat n K) (x y z w : n → K) : Prop where
  nz : x ≠ 0
  px : P *ᵥ x = p • x
  py : P *ᵥ y = (2/3:ℝ) • y
  pz : P *ᵥ z = 0
  pw : P *ᵥ w = 0
  ex : E *ᵥ x = y
  ey : E *ᵥ y = (2*p/3) • x
  ez : E *ᵥ z = 0
  ew : E *ᵥ w = 0
  qx : Q *ᵥ x = α • x + w
  qy : Q *ᵥ y = (1/3:ℝ) • y
  qz : Q *ᵥ z = z
  qw : Q *ᵥ w = δ • x + γ • w
  fx : F *ᵥ x = 0
  fy : F *ᵥ y = z
  fz : F *ᵥ z = (1/3:ℝ) • y
  fw : F *ᵥ w = 0

theorem Data.upper_iff (d : Data P E Q F) (nx : x ≠ 0) :
    word P E Q F *ᵥ x = c • x ↔ ∃ y z w, UpperFrame P E Q F x y z w := by
  constructor
  · intro h
    obtain ⟨px,a,⟨g,l⟩,j,i,qz⟩ := d.upper.kill x (by
      rw [sub_mulVec,smul_mulVec,one_mulVec,h,sub_self])
    obtain ⟨py,qy,ey⟩ := a.actions px
    obtain ⟨pz,ez⟩ := d.zeroPE qz
    rw [sub_mulVec,qy,← mulVec_mulVec,sub_eq_zero] at i
    rw [px,mulVec_smul,smul_eq_zero] at j
    have fx := j.resolve_left (by norm_num [p])
    simp only [Z,sub_mulVec,one_mulVec,add_mulVec,smul_mulVec,← mulVec_mulVec,
      mulVec_sub,mulVec_add,mulVec_smul,px,p] at g l
    have pl : P *ᵥ (Q *ᵥ x) = (11/108:ℝ) • x := by
      linear_combination (norm := module) -(27/43:ℝ) • g
    have ql : Q *ᵥ (Q *ᵥ x) = (1/2:ℝ) • (Q *ᵥ x) := by
      linear_combination (norm := module) -(27/43:ℝ) • l
    let w := Q *ᵥ x - α • x
    have pw : P *ᵥ w = 0 := by
      unfold w
      rw [mulVec_sub,pl,mulVec_smul,px]
      unfold α p
      module
    have fl := signed_kernel d.qf d.mf
      (show Q *ᵥ (Q *ᵥ x - (1/2:ℝ) • x) = 0 by rw [mulVec_sub,ql,mulVec_smul,sub_self])
    rw [mulVec_sub,mulVec_smul,fx,smul_zero,sub_zero] at fl
    refine ⟨_,_,w,nx,px,by rw [py]; module,pz,pw,rfl,by rw [ey]; module,ez,
      signed_kernel d.pe d.me pw,by unfold w; abel,qy,qz,?_,fx,rfl,i.symm,?_⟩
    · unfold w α δ γ
      rw [mulVec_sub,ql,mulVec_smul]
      module
    · unfold w; rw [mulVec_sub,mulVec_smul,fx,fl,smul_zero,sub_zero]
  · rintro ⟨y,z,w,h⟩
    simp only [word,sub_mulVec,← mulVec_mulVec,mulVec_sub,mulVec_add,mulVec_smul,mulVec_zero,
      h.px,h.pw,h.ex,h.ey,h.qx,h.qw,h.qy,h.fx,h.fy,h.fz,α,δ,γ,p,c]
    module

theorem Data.upper_spectrum (d : Data P E Q F) :
    c ∈ spectrum ℝ (word P E Q F) ↔ ∃ x y z w, UpperFrame P E Q F x y z w := by
  rw [mem_iff]
  exact ⟨fun ⟨_,nx,h⟩ => ⟨_,(d.upper_iff nx).mp h⟩,
    fun ⟨x,y,z,w,h⟩ => ⟨x,h.nz,(d.upper_iff h.nz).mpr ⟨y,z,w,h⟩⟩⟩
