module

public import LST.Ratios

@[expose] public section

namespace LST
noncomputable section
variable {p z α : ℝ} {K s u : ℕ}

def V (p z : ℝ) (K s : ℕ) : ℕ → ℝ
  | 0 => low p K s 0
  | i+1 => V p z K s i + baseAtom p K s * Qseq K i / (z^2)^(i+1)

def knotE (p z : ℝ) (K s u : ℕ) :=
  (z^2)^u - rho p z K s * (low p K s u / low p K s 0)
def knotF (p z : ℝ) (K s u : ℕ) :=
  (z^2)^u * ((1-rho p z K s) + rho p z K s * (V p z K s u / low p K s 0))

def linearGap (ρ α E F : ℝ) := (ρ + (1-ρ)*α)*(ρ*α+E)-α*F

def localGap (ρ α X Y U : ℝ) := U*(1-α*Y) - (ρ+(1-ρ)*α)*(X-α)

theorem gap_id (ρ α X Y U : ℝ) :
    ρ * localGap ρ α X Y U =
      linearGap ρ α (U-ρ*X) (U*((1-ρ)+ρ*Y)) := by
  unfold localGap linearGap
  ring

namespace Bias
variable (h : Bias p z K s)
include h

theorem Cpos : 0 < low p K s 0 := by
  have hρ := h.rhopos
  unfold rho at hρ
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right h.Dpos).mp hρ) (sub_nonneg.mpr h.wlt.le)

theorem right_ratio (hu : u < K) :
    z^2 * atom p (K+s) (s+u+1) * ((s:ℝ)+u+1) =
      atom p (K+s) (s+u) * z * ((K:ℝ)-u) := by
  have he := atom_ratio (show s+u < K+s by omega) p
  rw [show K+s-(s+u) = K-u by omega, Nat.cast_sub hu.le,Nat.cast_add] at he
  apply mul_right_cancel₀ h.qpos.ne'
  linear_combination z*he + z*atom p (K+s) (s+u+1)*((s:ℝ)+u+1)*h.odds

theorem right_atom (hu : u < K) :
    (z^2)^(u+1) * atom p (K+s) (s+u+1) < baseAtom p K s * Qseq K u := by
  have hz := h.zpos
  have hd := h.Dpos
  induction u with
  | zero =>
    rw [pow_one,Nat.add_zero,Qseq,mul_one]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (s:ℝ)+1)).mp
    have he := h.right_ratio hu
    simp only [Nat.cast_zero,add_zero,sub_zero] at he
    rw [he]
    unfold baseAtom
    exact (mul_assoc _ _ _).le.trans_lt (mul_lt_mul_of_pos_left h.upper hd)
  | succ u ih =>
    have hu' : u < K := by omega
    have he := h.right_ratio hu
    have hzK : z*((K:ℝ)+(u:ℝ)+1) < (s:ℝ)+(↑(u+1) : ℝ)+1 := by
      push_cast
      nlinarith [h.upper, h.zlt, mul_nonneg (sub_nonneg.mpr h.zlt.le)
        (Nat.cast_nonneg (α := ℝ) u)]
    have hku : (0:ℝ) < K - (↑(u+1) : ℝ) := sub_pos.mpr (by exact_mod_cast hu)
    rw [Qseq,bRatio,Nat.cast_sub hu.le,← mul_assoc]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (s:ℝ)+(↑(u+1) : ℝ)+1)).mp
    rw [mul_assoc] at he
    rw [pow_succ _ (u+1),mul_assoc,mul_assoc,he]
    have eq : (z^2)^(u+1) * (atom p (K+s) (s+(u+1)) * z * ((K:ℝ)-↑(u+1))) =
        (z^2)^(u+1)*atom p (K+s) (s+u+1) * z * ((K:ℝ)-↑(u+1)) := by
      rw [Nat.add_assoc]
      ring
    rw [eq]
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (ih hu') hz) hku).trans_le ?_
    have step := (le_div_iff₀ (by positivity : (0:ℝ) < K+(u:ℝ)+1)).mpr hzK.le
    have nn := mul_nonneg hd.le (Q_bounds K u).1
    convert mul_le_mul_of_nonneg_left step (mul_nonneg nn hku.le) using 1 <;> ring

theorem right_lt (hu : u < K) : H p (K+s) (s+u+1) < V p z K s (u+1) := by
  induction u with
  | zero =>
    rw [V,H_step,Nat.add_zero]
    have hz := h.zpos
    have he := h.right_atom hu
    rw [Nat.add_zero] at he
    have e : V p z K s 0 = H p (K+s) s := by simp [V,low]
    rw [e]
    exact add_lt_add_right ((lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])) _
  | succ u ih =>
    rw [V,Nat.add_assoc s u 1] at *
    rw [H_step]
    have hz := h.zpos
    exact add_lt_add (ih (by omega)) ((lt_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact h.right_atom hu))

theorem E_start : knotE p z K s 0 = Tseq p z K s 0 := by
  rw [knotE,h.T_zero,pow_zero,div_self h.Cpos.ne',mul_one]

theorem F_start : knotF p z K s 0 = Qseq K 0 := by
  rw [knotF,V,Qseq,pow_zero,div_self h.Cpos.ne']
  ring

theorem E_next (u : ℕ) : knotE p z K s (u+1) =
    z^2*knotE p z K s u + (1-z^2)*Tseq p z K s u := by
  have hc := h.Cpos
  have hd := h.Dpos
  unfold knotE rho Tseq
  rw [pow_succ]
  field_simp
  rw [low_step p K s u]
  ring

theorem F_next (u : ℕ) : knotF p z K s (u+1) =
    z^2*knotF p z K s u + (1-z^2)*Qseq K u := by
  have hc := h.Cpos
  have hd := h.Dpos
  have hz := h.zpos
  unfold knotF rho
  rw [V,pow_succ]
  field_simp
  ring

theorem knots
    (hg : ∀ i, 0 ≤ linearGap (rho p z K s) α (Tseq p z K s i) (Qseq K i)) (u : ℕ) :
    let g := localGap (rho p z K s) α (low p K s u / low p K s 0)
      (V p z K s u / low p K s 0) ((z^2)^u)
    0 ≤ g ∧ (g = 0 → α = 1) := by
  let ρ := rho p z K s
  let g := fun i => linearGap ρ α (knotE p z K s i) (knotF p z K s i)
  have all (i : ℕ) : 0 ≤ g i ∧ (g i = 0 → α = 1) := by
    induction i with
    | zero =>
      unfold g
      rw [h.E_start,h.F_start]
      refine ⟨hg 0,fun e => ?_⟩
      rw [h.T_zero,Qseq] at e
      have ht := h.T_pos
      rw [h.T_zero] at ht
      have hr := h.rhopos
      by_contra hn
      have := mul_pos (mul_pos hr ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      unfold linearGap ρ at e
      linarith only [this,e]
    | succ i ih =>
      have he : g (i+1) = z^2*g i + (1-z^2)*linearGap ρ α (Tseq p z K s i) (Qseq K i) := by
        unfold g linearGap
        rw [h.E_next,h.F_next]
        ring
      rw [he]
      have hn := mul_nonneg (sub_nonneg.mpr h.wlt.le) (hg i)
      have hz := pow_pos h.zpos 2
      refine ⟨add_nonneg (mul_nonneg hz.le ih.1) hn,fun e => ih.2 ?_⟩
      apply le_antisymm _ ih.1
      by_contra! hlt
      exact (add_pos_of_pos_of_nonneg (mul_pos hz hlt) hn).ne' e
  dsimp only
  have he := all u
  unfold g ρ knotE knotF at he
  rw [← gap_id] at he
  exact ⟨(mul_nonneg_iff_of_pos_left h.rhopos).mp he.1,
    fun e => he.2 (by rw [e,mul_zero])⟩
end Bias
end
end LST
