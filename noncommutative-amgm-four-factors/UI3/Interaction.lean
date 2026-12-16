module
public import UI3.Base

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1600000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {E H L X : Mat d K} {t : ℝ}

lemma cross (p : Proj E) (h : 0 ≤ H) (_l : 0 ≤ L) (u : L ≤ t • (1 : Mat d K))
    (z : H * L = 0) :
    -t * tr ((1-E)*H) ≤ tr (E*L*((1-E)*H)) := by
  let R := 1-E
  have g : 0 ≤ R*H*R := by
    simpa only [show Rᴴ = R from p.compl.adj] using (h.posSemidef.conjTranspose_mul_mul_same R).nonneg
  have a := tr_prod (sub_nonneg.mpr u) g
  have b : tr (R*H*R) = tr (R*H) := by rw [cyc,← Matrix.mul_assoc]; unfold R; rw [p.compl.sq]
  have c : tr (L*(R*H*R)) = tr (R*L*(R*H)) := by rw [← Matrix.mul_assoc,cyc,Matrix.mul_assoc R L]
  rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,tr_sub,tr_smul,b,c] at a
  have y : tr (L*(R*H)) = 0 := by rw [← Matrix.mul_assoc,cyc,← Matrix.mul_assoc,z,Matrix.zero_mul]; simp [tr]
  change -t * tr (R*H) ≤ tr (E*L*(R*H))
  have d : tr (R*L*(R*H)) = tr (L*(R*H)) - tr (E*L*(R*H)) := by
    rw [show R*L = L-E*L by simp [R,sub_mul],sub_mul,tr_sub]
  rw [d,y] at a
  linarith

lemma interaction (p : Proj E) (h : 0 ≤ H) (l : 0 ≤ L) (u : L ≤ t • (1 : Mat d K))
    (z : H * L = 0) (e : X = t • (1 : Mat d K) - L + H) :
    tr (E*X*((1-E)*X)) ≤ tr (E*(L*L)) + tr ((1-E)*(H*H)) + 2*t*tr ((1-E)*H) := by
  let R := 1-E
  have g (P Y : Mat d K) (q : Proj P) (y : 0 ≤ Y) : 0 ≤ tr (P*Y*(P*Y)) := by
    have f := tr_prod (q.pos.posSemidef.conjTranspose_mul_mul_same Y).nonneg q.pos
    rw [herm y,cyc,Matrix.mul_assoc] at f
    simpa only [Matrix.mul_assoc] using f
  have i : tr (E*L*(R*L)) ≤ tr (E*(L*L)) := by
    have r : R*L = L-E*L := by simp [R,sub_mul]
    rw [r,mul_sub,tr_sub,Matrix.mul_assoc E L L]
    exact sub_le_self _ (g _ _ p l)
  have j : tr (E*H*(R*H)) ≤ tr (R*(H*H)) := by
    have r : E*H = H-R*H := by simp [R,sub_mul]
    rw [r,sub_mul,tr_sub,cyc H,Matrix.mul_assoc R H H]
    exact sub_le_self _ (g _ _ p.compl h)
  have k := cross p h l u z
  have f : tr (E*H*(R*L)) = tr (E*L*(R*H)) := by
    have rev (M : Mat d K) : tr Mᴴ = tr M := by simp [tr]
    rw [← rev,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,p.adj,p.compl.adj,
      herm h,herm l,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc L,cyc]
    simp only [Matrix.mul_assoc]
    rw [rot H]
    simp only [Matrix.mul_assoc,R]
  have o : E*R = 0 := by simp [R,mul_sub,p.sq]
  have o' : R*E = 0 := by simp [R,sub_mul,p.sq]
  have y (Y : Mat d K) : tr (E*Y*R) = 0 := by rw [cyc,← Matrix.mul_assoc,o',Matrix.zero_mul]; simp [tr]
  have y' (Y : Mat d K) : E*(R*Y) = 0 := by rw [← Matrix.mul_assoc,o,Matrix.zero_mul]
  change tr (E*X*(R*X)) ≤ tr (E*(L*L)) + tr (R*(H*H)) + 2*t*tr (R*H)
  rw [e]
  simp only [mul_add,mul_sub,sub_mul,add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    o,y',smul_zero,tr_add,tr_sub,tr_smul,y,f,show tr (0 : Mat d K) = 0 by simp [tr]]
  unfold R at *
  linarith only [i,j,k]
