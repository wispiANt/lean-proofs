module

public import Four.SmallGoal

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1800000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {P Q E X : Mat d ℂ}

/-- Trace to pay after moving the rectangular factors in (8) to the original space. -/
def cost (X E L H : Mat d ℂ) :=
  tr (E * (X * ((20:ℝ) • X^3 + (78:ℝ) • L - (46:ℝ) • L^2 + (16:ℝ) • L^3))) +
  tr ((1-E) * (X * ((20:ℝ) • H^3 + (55:ℝ) • H^2 + (60:ℝ) • H))) +
  8 * (tr (E * L^2) + tr ((1-E) * (H^2 + (2:ℝ) • H)))

/-- The slot construction follows UI3.Lift. At t=1 the endpoint formulas simplify. -/
lemma construct (C : Matrix m d ℂ) (x : Cᴴ*C = X) (c : Clip X 1)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) :
    ∃ a : Slot m ℂ 1, a.X = C*Cᴴ ∧ a.u = Two.liftM C P ∧ a.v = Two.liftM C Q ∧
      bill a ≤ cost X (P+Q) c.L c.H := by
  let t := (1:ℝ)
  have ht : 0 ≤ t := zero_le_one
  let E := P+Q
  have pe : Proj E := p.join q o
  let Y := C*Cᴴ
  let H := Two.liftM C c.G
  let L := t • (1 : Mat m ℂ) - Y + H
  have y : Y*C = C*X := by rw [← x,← Matrix.mul_assoc]
  have xp : 0 ≤ X := x ▸ (posSemidef_conjTranspose_mul_self C).nonneg
  have gx : c.G*X = c.H := by simpa [herm xp,herm c.gp,herm c.hp] using congrArg conjTranspose c.xg
  have h : H*C = C*c.H := by
    unfold H Two.liftM
    rw [Matrix.mul_assoc _ Cᴴ,x,Matrix.mul_assoc,gx]
  have l : L*C = C*c.L := by
    unfold L
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,y,h]
    have e : c.L = t • (1 : Mat d ℂ) - X + c.H := by
      conv_rhs => lhs; rhs; rw [c.split]
      abel

    conv_rhs => rw [e]
    rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  have lh : L*H = 0 := by
    unfold H Two.liftM
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc C,c.lg,Matrix.mul_zero,Matrix.zero_mul]
  have eh : t • (1 : Mat m ℂ) - L = Y-H := by unfold L; abel
  have b : 0 ≤ t • (1 : Mat m ℂ) - L := by
    rw [eh]
    simpa only [Y,H,Two.liftM,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one] using
      ((sub_nonneg.mpr c.gl).posSemidef.mul_mul_conjTranspose_same C).nonneg
  have kb : 0 ≤ L*(t • (1 : Mat m ℂ) - L) := by
    rw [eh,Matrix.mul_sub,lh,sub_zero,show Y = C*Cᴴ from rfl,← Matrix.mul_assoc,l]
    exact (c.lp.posSemidef.mul_mul_conjTranspose_same C).nonneg
  have lp : 0 ≤ L := by
    have ep : 0 < t := zero_lt_one
    have a : Lᴴ = L := by simp [L,H,Y,Two.liftM,herm c.gp,Matrix.mul_assoc]
    have s := add_nonneg kb (show 0 ≤ L*L by
      simpa only [a] using (posSemidef_conjTranspose_mul_self L).nonneg)
    rw [Matrix.mul_sub,sub_add_cancel,Matrix.mul_smul,Matrix.mul_one] at s
    simpa only [inv_smul_smul₀ ep.ne'] using scalePos (inv_nonneg.mpr ht) s
  have ed : Two.liftM C P + Two.liftM C Q = Two.liftM C E := by simp [E,Two.liftM,Matrix.mul_add,Matrix.add_mul]
  have ey : t • (1 : Mat m ℂ) - L + H = Y := by rw [eh,sub_add_cancel]
  have ew : Y - Two.liftM C E = Two.liftM C (1-E) := by simp [Y,Two.liftM,Matrix.mul_sub,Matrix.sub_mul]
  have wp : 0 ≤ t • (1 : Mat m ℂ) - L + H - (Two.liftM C P + Two.liftM C Q) := by
    rw [ey,ed,ew]
    exact (pe.compl.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg
  let a : Slot m ℂ t := ⟨L,H,Two.liftM C P,Two.liftM C Q,lp,
    (c.gp.posSemidef.mul_mul_conjTranspose_same C).nonneg,
    (p.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg,
    (q.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg,b,wp,lh,kb⟩
  have ax : a.X = Y := ey
  have ad : a.D = Two.liftM C E := ed
  have aw : a.W = Two.liftM C (1-E) := by rw [Slot.W,ax,ad,ew]
  refine ⟨a,ax,rfl,rfl,?_⟩
  have e (M : Mat m ℂ) (N : Mat d ℂ) (r : M*C = C*N) :
      Cᴴ*M*C = X*N := by rw [Matrix.mul_assoc,r,← Matrix.mul_assoc,x]
  have f (M : Mat m ℂ) (N : Mat d ℂ) (r : M*C = C*N) (k : ℕ) :
      M^k*C = C*N^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,r,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  have g : tr (Two.liftM C E * Two.liftM C (1-E)) = tr (E*X*(1-E)*X) := by
    rw [Three.lift_tr,← x]
    simp only [Two.liftM,Matrix.mul_assoc]
  have cross := cutoff_cross pe pe.compl (by abel) c.hp c.lp (by simpa using c.ll)
    (by simpa [herm c.lp,herm c.hp] using congrArg conjTranspose c.hl)
    (by simpa using c.split : X = 1 - c.L + c.H)
  have first : ((20:ℝ) • Y^3 + (78:ℝ) • L - (46:ℝ) • L^2 + (16:ℝ) • L^3) * C =
      C * ((20:ℝ) • X^3 + (78:ℝ) • c.L - (46:ℝ) • c.L^2 + (16:ℝ) • c.L^3) := by
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,f _ _ y,f _ _ l,l,
      Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul]
  have second : ((20:ℝ) • H^3 + (55:ℝ) • H^2 + (60:ℝ) • H) * C =
      C * ((20:ℝ) • c.H^3 + (55:ℝ) • c.H^2 + (60:ℝ) • c.H) := by
    simp only [Matrix.add_mul,Matrix.smul_mul,f _ _ h,h,Matrix.mul_add,Matrix.mul_smul]
  rw [bill,aw,ad,ax,g,show a.k = L from rfl,show a.h = H from rfl,
    Three.lift_tr,Three.lift_tr,e _ _ first,e _ _ second]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cross (by norm_num))

end
end UI4.Small
