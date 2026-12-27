module
public import UI3.Clip
public import UI3.Slot
public import UI3.Interaction

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {P Q E X : Mat d K} {t : ℝ}

def bill (X E L H : Mat d K) (t : ℝ) :=
  tr (E*X^3) + 2*t*tr (E*(X*L)) + t*tr (E*(L*L)) +
  (tr ((1-E)*(X*(H*H))) + t*tr ((1-E)*(X*H)) +
   t*tr ((1-E)*(H*H)) + 2*t^2*tr ((1-E)*H))

lemma lift_tr (C : Matrix m d K) (E : Mat d K) (Y : Mat m K) :
    tr (Two.liftM C E * Y) = tr (E * (Cᴴ * Y * C)) := by
  simp only [Two.liftM,Matrix.mul_assoc]
  rw [rot C]
  simp only [Matrix.mul_assoc]

lemma build_slot (C : Matrix m d K) (x : Cᴴ*C = X) (ht : 0 ≤ t) (c : Clip X t)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) :
    ∃ a : Slot m K t, a.X = C*Cᴴ ∧ a.u = Two.liftM C P ∧ a.v = Two.liftM C Q ∧
      a.budget ≤ bill X (P+Q) c.L c.H t := by
  let E := P+Q
  have pe : Proj E := p.join q o
  let Y := C*Cᴴ
  let H := Two.liftM C c.G
  let L := t • (1 : Mat m K) - Y + H
  have y : Y*C = C*X := by rw [← x,← Matrix.mul_assoc]
  have xp : 0 ≤ X := x ▸ (posSemidef_conjTranspose_mul_self C).nonneg
  have gx : c.G*X = c.H := by simpa [herm xp,herm c.gp,herm c.hp] using congrArg conjTranspose c.xg
  have h : H*C = C*c.H := by
    unfold H Two.liftM
    rw [Matrix.mul_assoc _ Cᴴ,x,Matrix.mul_assoc,gx]
  have l : L*C = C*c.L := by
    unfold L
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,y,h]
    have e : c.L = t • (1 : Mat d K) - X + c.H := by
      conv_rhs => lhs; rhs; rw [c.split]
      abel

    conv_rhs => rw [e]
    rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  have lh : L*H = 0 := by
    unfold H Two.liftM
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc C,c.lg,Matrix.mul_zero,Matrix.zero_mul]
  have eh : t • (1 : Mat m K) - L = Y-H := by unfold L; abel
  have b : 0 ≤ t • (1 : Mat m K) - L := by
    rw [eh]
    simpa only [Y,H,Two.liftM,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one] using
      ((sub_nonneg.mpr c.gl).posSemidef.mul_mul_conjTranspose_same C).nonneg
  have kb : 0 ≤ L*(t • (1 : Mat m K) - L) := by
    rw [eh,Matrix.mul_sub,lh,sub_zero,show Y = C*Cᴴ from rfl,← Matrix.mul_assoc,l]
    exact (c.lp.posSemidef.mul_mul_conjTranspose_same C).nonneg
  have lp : 0 ≤ L := by
    rcases ht.eq_or_lt with e|e
    · simp [L,H,Y,Two.liftM,c.gz e.symm,← e]
    have a : Lᴴ = L := by simp [L,H,Y,Two.liftM,herm c.gp,Matrix.mul_assoc]
    have s := add_nonneg kb (show 0 ≤ L*L by
      simpa only [a] using (posSemidef_conjTranspose_mul_self L).nonneg)
    rw [Matrix.mul_sub,sub_add_cancel,Matrix.mul_smul,Matrix.mul_one] at s
    simpa only [inv_smul_smul₀ e.ne'] using scalePos (inv_nonneg.mpr ht) s
  have ed : Two.liftM C P + Two.liftM C Q = Two.liftM C E := by simp [E,Two.liftM,Matrix.mul_add,Matrix.add_mul]
  have ey : t • (1 : Mat m K) - L + H = Y := by rw [eh,sub_add_cancel]
  have ew : Y - Two.liftM C E = Two.liftM C (1-E) := by simp [Y,Two.liftM,Matrix.mul_sub,Matrix.sub_mul]
  have wp : 0 ≤ t • (1 : Mat m K) - L + H - (Two.liftM C P + Two.liftM C Q) := by
    rw [ey,ed,ew]
    exact (pe.compl.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg
  let a : Slot m K t := ⟨L,H,Two.liftM C P,Two.liftM C Q,lp,
    (c.gp.posSemidef.mul_mul_conjTranspose_same C).nonneg,
    (p.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg,
    (q.pos.posSemidef.mul_mul_conjTranspose_same C).nonneg,b,wp,lh,kb⟩
  have ax : a.X = Y := ey
  have ad : a.D = Two.liftM C E := ed
  have aw : a.W = Two.liftM C (1-E) := by rw [Slot.W,ax,ad,ew]
  refine ⟨a,ax,rfl,rfl,?_⟩
  have e (M : Mat m K) (N : Mat d K) (r : M*C = C*N) :
      Cᴴ*M*C = X*N := by rw [Matrix.mul_assoc,r,← Matrix.mul_assoc,x]
  have f (M : Mat m K) (N : Mat d K) (r : M*C = C*N) :
      Cᴴ*(M*M)*C = X*(N*N) := by
    apply e
    rw [Matrix.mul_assoc,r,← Matrix.mul_assoc,r,Matrix.mul_assoc]
  have g : tr (Two.liftM C E * Two.liftM C (1-E)) = tr (E*X*((1-E)*X)) := by
    rw [lift_tr,← x]
    simp only [Two.liftM,Matrix.mul_assoc]
  rw [Slot.budget,aw,ad,ax,g,show a.k = L from rfl,show a.h = H from rfl,
    lift_tr,lift_tr,lift_tr,lift_tr,e _ _ l,e _ _ h,f _ _ h,f _ _ y]
  have z := mul_le_mul_of_nonneg_left (interaction pe c.hp c.lp c.ll c.hl c.split) ht
  change _ ≤ bill X E c.L c.H t
  unfold bill
  rw [pow_succ X,pow_two,Matrix.mul_assoc X]
  linarith only [z]
