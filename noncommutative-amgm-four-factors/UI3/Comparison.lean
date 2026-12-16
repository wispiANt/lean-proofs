module
public import UI3.Common
public import UI3.Embed
public import Norms.Dominance

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1400000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

lemma compare_of_trace (tb : TraceBound (Fin n × d) n)
    (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (th₃ ha) k ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    (ky (th₃ ha) k = ky (cube_pos (Spos ha)).posSemidef.isHermitian k ↔ TopCommon₃ ha k) := by
  by_cases z : k = 0
  · subst k
    have e : TopCommon₃ ha 0 :=
      ⟨0,⟨by simp,by simp⟩,by simp [tr],by simp [ky,fan,pref,tr],by simp⟩
    simp [ky,fan,pref,e]
  obtain ⟨P,Q,p,q,o,t,u,_⟩ := select (th₃ ha) hk
  have et : tr (P+Q) = k := by rw [tr_add,t]
  obtain ⟨l,r⟩ := signed tb hn ha p q o et hk (Nat.pos_of_ne_zero z)
  rw [← tr_sub,← sub_mul] at u
  refine ⟨u.trans_le l,fun eq => ?_,?_⟩
  · obtain ⟨sq,f⟩ := r (u.symm.trans eq)
    have h (i) : A i * Q = avg n • (S A * Q) := by rw [kill ha sq,sq,smul_zero]
    have g (i) : A i * (P+Q) = avg n • (S A * (P+Q)) := by
      rw [mul_add,f,h,mul_add,smul_add]
    refine ⟨P+Q,p.join q o,et,?_,g⟩
    rw [← common_score hn ha (p.join q o) g,← eq,u,add_mul,sub_mul,tr_add,tr_sub,
      common_score hn ha q h]
    have e : Q*S A = 0 := by simpa [q.adj,sHerm ha] using congrArg conjTranspose sq
    rw [pow_succ',← Matrix.mul_assoc,e,Matrix.zero_mul]
    simp [tr]
  · rintro ⟨R,s,y,b,f⟩
    have h := ky_bound (th₃ ha) hk s.pos s.le y.le
    rw [common_score hn ha s f,b] at h
    exact le_antisymm (u.trans_le l) h

lemma normalize (hn : 3 ≤ n) (A : Fin n → Mat d K) :
    0 < (avg n)^3 ∧
    ((n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ))⁻¹ • F₃ A = (avg n)^3 • T₃ A ∧
    (avg n • S A)^3 = (avg n)^3 • (S A)^3 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have a : (0:ℝ) < n := by linarith
  refine ⟨pow_pos (inv_pos.mpr a) _,?_,?_⟩
  · rw [T₃,smul_smul]
    congr 1
    unfold Cubic.coeff avg
    have b : (n:ℝ)-1 ≠ 0 := by linarith
    have c : (n:ℝ)-2 ≠ 0 := by linarith
    field_simp
  · simp only [pow_succ,pow_zero,one_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
