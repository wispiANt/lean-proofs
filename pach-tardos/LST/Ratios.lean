module

public import LST.Padding
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset
namespace LST
noncomputable section

/-- K = t+s and M = K+s. The larger index at a tie is s. -/
structure Bias (p z : ℝ) (K s : ℕ) : Prop where
  gap : s+2 ≤ K
  pos : 0 < p
  half : p < 1/2
  odds : z * (1-p) = p
  lower : (s:ℝ) ≤ z*(K-1 : ℝ)
  upper : z*K < (s:ℝ)+1

variable {p z : ℝ} {K s i j : ℕ}

theorem makeBias {t : ℕ} (ht : 2 ≤ t) (hp : 0 < p) (hq : p < 1/2)
    (h : LastWin p t s) : Bias p (p/(1-p)) (t+s) s := by
  have hq' : 0 < 1-p := by linarith
  refine ⟨by omega,hp,hq,div_mul_cancel₀ _ hq'.ne',?_,?_⟩
  · push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hq']
    linarith [h.1.1]
  · push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq']
    linarith [h.2]

namespace Bias
variable (h : Bias p z K s)
include h

theorem unit : p < 1 := by linarith [h.half]
theorem qpos : 0 < 1-p := by linarith [h.half]
theorem zpos : 0 < z := by
  apply pos_of_mul_pos_left _ h.qpos.le
  rw [h.odds]; exact h.pos

theorem zlt : z < 1 := by
  apply (mul_lt_mul_iff_left₀ h.qpos).mp
  rw [h.odds]
  linarith [h.half]

theorem wlt : z^2 < 1 := by nlinarith [h.zlt,h.zpos]

theorem kp : 0 < K := by have := h.gap; omega
end Bias

/-- The ratio in the omissions direction, without division by an atom. -/
theorem atom_ratio {m : ℕ} (hi : i < m) (p : ℝ) :
    atom p m (i+1) * p * ((i:ℝ)+1) =
    atom p m i * (1-p) * (↑(m-i) : ℝ) := by
  have h : (m.choose (i+1) : ℝ) * (i+1) = m.choose i * (↑(m-i) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  unfold atom
  rw [pow_succ (1-p), show m-i = m-(i+1)+1 by omega, pow_succ p]
  rw [show m-i = m-(i+1)+1 by omega] at h
  linear_combination p^(m-(i+1))*p*(1-p)^i*(1-p) * h

def cRatio (z : ℝ) (K s i : ℕ) : ℝ := (↑(s-i) : ℝ) / (z * (K + (i:ℝ) + 1))
def bRatio (K i : ℕ) : ℝ := (↑(K-(i+1)) : ℝ) / (K + (i:ℝ) + 1)
def Lseq (z : ℝ) (K s : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => Lseq z K s i * cRatio z K s i
def Qseq (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => Qseq K i * bRatio K i
def low (p : ℝ) (K s i : ℕ) := if i ≤ s then H p (K+s) (s-i) else 0
def leftAtom (p : ℝ) (K s i : ℕ) := if i ≤ s then atom p (K+s) (s-i) else 0
def baseAtom (p : ℝ) (K s : ℕ) := atom p (K+s) s

theorem low_step (p : ℝ) (K s i : ℕ) :
    low p K s i = leftAtom p K s i + low p K s (i+1) := by
  rcases lt_trichotomy i s with hi|hi|hi
  · simp only [low,leftAtom,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ s from hi)]
    rw [show s-i = s-(i+1)+1 by omega,H_step,add_comm]
  · subst i; simp [low,leftAtom,H,atom]
  · simp [low,leftAtom,not_le.mpr hi,not_le.mpr (by omega : s < i+1)]

theorem b_bounds (K i : ℕ) : 0 ≤ bRatio K i ∧ bRatio K i < 1 := by
  unfold bRatio
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  have : (↑(K-(i+1)) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K _
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem Q_bounds (K i : ℕ) : 0 ≤ Qseq K i ∧ Qseq K i ≤ 1 := by
  induction i with
  | zero => simp [Qseq]
  | succ i ih =>
    rw [Qseq]
    exact ⟨mul_nonneg ih.1 (b_bounds K i).1,(mul_le_of_le_one_left (b_bounds K i).1 ih.2).trans (b_bounds K i).2.le⟩

namespace Bias
variable (h : Bias p z K s)
include h

theorem Dpos : 0 < baseAtom p K s := atom_pos h.pos h.unit (by omega)
theorem cnonneg (i : ℕ) : 0 ≤ cRatio z K s i := by
  have := h.zpos
  unfold cRatio
  positivity

theorem c_le_b (i : ℕ) : cRatio z K s i ≤ bRatio K i := by
  by_cases hi : i ≤ s
  · have hK : i+1 ≤ K := by have := h.gap; omega
    unfold cRatio bRatio
    rw [Nat.cast_sub hi,Nat.cast_sub hK,Nat.cast_add,Nat.cast_one,← div_div,
      div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ h.zpos]
    nlinarith [h.lower,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h.zlt.le)]
  · simpa [cRatio,Nat.sub_eq_zero_of_le (not_le.mp hi).le] using (b_bounds K i).1

theorem c_anti (hij : i ≤ j) : cRatio z K s j ≤ cRatio z K s i := by
  have := h.zpos
  unfold cRatio
  exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.sub_le_sub_left hij s)
    (by positivity) (mul_le_mul_of_nonneg_left (by gcongr) this.le)

theorem L_bounds (i : ℕ) : 0 ≤ Lseq z K s i ∧ Lseq z K s i ≤ Qseq K i := by
  induction i with
  | zero => simp [Lseq,Qseq]
  | succ i ih =>
    rw [Lseq,Qseq]
    exact ⟨mul_nonneg ih.1 (h.cnonneg _),mul_le_mul ih.2 (h.c_le_b _) (h.cnonneg _)
      (Q_bounds K i).1⟩

theorem L_submul (i j : ℕ) : Lseq z K s (i+j) ≤ Lseq z K s i * Lseq z K s j := by
  induction j with
  | zero => simp [Lseq]
  | succ j ih =>
    rw [← Nat.add_assoc,Lseq,Lseq,← mul_assoc]
    exact mul_le_mul ih (h.c_anti (by omega)) (h.cnonneg _) (mul_nonneg
      (h.L_bounds _).1 (h.L_bounds _).1)

theorem left_step (i : ℕ) : leftAtom p K s (i+1) =
    leftAtom p K s i * z^2 * cRatio z K s i := by
  by_cases hi : i < s
  · have hz := h.zpos
    have hp := h.pos
    have hd := h.qpos
    have e := atom_ratio (show s-(i+1) < K+s by omega) p
    rw [show K+s-(s-(i+1)) = K+i+1 by omega,show s-(i+1)+1 = s-i by omega,
        ← Nat.cast_one (R := ℝ), ← Nat.cast_add,show s-(i+1)+1 = s-i by omega,
        Nat.cast_add,Nat.cast_add,Nat.cast_one] at e
    simp only [leftAtom,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ s from hi),cRatio]
    field_simp
    apply mul_right_cancel₀ hd.ne'
    linear_combination  -e - atom p (K+s) (s-i) * (↑(s-i) : ℝ) * h.odds
  · simp [leftAtom,not_le.mpr (by omega : s < i+1),cRatio,Nat.sub_eq_zero_of_le (by omega : s ≤ i)]

theorem left_eq (i : ℕ) : leftAtom p K s i = baseAtom p K s * (z^2)^i * Lseq z K s i := by
  induction i with
  | zero => simp [leftAtom,baseAtom,Lseq]
  | succ i ih => rw [h.left_step,ih,Lseq,pow_succ]; ring

theorem low_bound (i j : ℕ) :
    low p K s (i+j) ≤ (z^2)^i * Lseq z K s i * low p K s j := by
  suffices ∀ d a : ℕ, s < a+d →
      low p K s (i+a) ≤ (z^2)^i * Lseq z K s i * low p K s a from this (s+1) j (by omega)
  intro d
  induction d with
  | zero =>
    intro a ha
    simp [low,not_le.mpr (by omega : s < i+a),not_le.mpr (by omega : s < a)]
  | succ d ih =>
    intro a ha
    rw [low_step _ _ _ (i+a),low_step _ _ _ a,mul_add,Nat.add_assoc]
    refine add_le_add ?_ (ih _ (by omega))
    rw [h.left_eq,h.left_eq a,pow_add]
    have := h.Dpos
    exact (mul_le_mul_of_nonneg_left (h.L_submul i a)
      (by positivity : 0 ≤ baseAtom p K s * ((z^2)^i * (z^2)^a))).trans_eq (by ring)

end Bias

def Tseq (p z : ℝ) (K s i : ℕ) :=
  (leftAtom p K s i - (1-z^2)*low p K s i) / baseAtom p K s

def rho (p z : ℝ) (K s : ℕ) := (1-z^2) * low p K s 0 / baseAtom p K s

namespace Bias
variable (h : Bias p z K s)
include h

theorem T_zero : Tseq p z K s 0 = 1-rho p z K s := by
  unfold Tseq rho
  rw [h.left_eq, Lseq, pow_zero]
  have := h.Dpos
  field_simp

theorem T_drop (i : ℕ) :
    Tseq p z K s i - Tseq p z K s (i+1) =
      (z^2)^(i+1)*Lseq z K s i*(1-cRatio z K s i) := by
  unfold Tseq
  rw [low_step p K s i, h.left_step, h.left_eq i,pow_succ]
  have := h.Dpos
  field_simp
  ring

theorem T_ge (i : ℕ) :
    Tseq p z K s 0 * (z^2)^i * Lseq z K s i ≤ Tseq p z K s i := by
  have hle := h.low_bound i 0
  rw [Nat.add_zero] at hle
  unfold Tseq
  rw [h.left_eq i,h.left_eq 0,Lseq,pow_zero]
  have := h.Dpos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h.wlt.le)]

theorem T_nn (i : ℕ) : 0 ≤ Tseq p z K s i := by
  suffices ∀ d a : ℕ, s < a+d → 0 ≤ Tseq p z K s a from this (s+1) i (by omega)
  intro d
  induction d with
  | zero => intro a ha; simp [Tseq,leftAtom,low,not_le.mpr (by omega : s < a)]
  | succ d ih =>
    intro a ha
    have hl := (h.L_bounds a).1
    have hc := sub_nonneg.mpr ((h.c_le_b a).trans (b_bounds K a).2.le)
    have hd := h.T_drop a
    exact (ih (a+1) (by omega)).trans (sub_nonneg.mp (hd.symm ▸
      (by positivity : 0 ≤ (z^2)^(a+1)*Lseq z K s a*(1-cRatio z K s a))))

theorem T_pos : 0 < Tseq p z K s 0 := by
  have hc := sub_pos.mpr ((h.c_le_b 0).trans_lt (b_bounds K 0).2)
  have hz := h.zpos
  have he := h.T_drop 0
  rw [Lseq,pow_one,mul_one] at he
  linarith only [he,h.T_nn 1,mul_pos (pow_pos hz 2) hc]

theorem rhopos : 0 < rho p z K s := by
  have hl : 0 < low p K s 0 := by
    simp only [low,zero_le,ite_true,Nat.sub_zero]
    unfold H
    exact sum_pos (fun a ha => atom_pos h.pos h.unit (by have := mem_range.mp ha; omega))
      (nonempty_range_iff.mpr (by omega))
  exact div_pos (mul_pos (sub_pos.mpr h.wlt) hl) h.Dpos
end Bias
end
end LST
