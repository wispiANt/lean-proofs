module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WindowMerge

set_option maxHeartbeats 600000 in
theorem reset_relative_scales (k j l n V c θ σ τ ε q : ℝ)
    (hk : 0 < k) (hj : 0 < j) (hl : 0 < l) (hn : 0 ≤ n) (hnk : n ≤ k) (hnj : n ≤ j)
    (hV : 0 ≤ V) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hε : 0 < ε) (hτε : τ ≤ ε)
    (hq : 1 ≤ q) (hθ : c*(l/k+l/j) = θ) :
    let m := n/k+n/j
    let L := 52*(2*|c| *τ)*|c| *m+|c*m-θ|
    let b := 14*σ*|θ|^3*τ
    let c₂ := σ*θ^2+8*b
    let A := (1+4*τ+2*Real.sqrt (k*(V/j)))*(208*c^2+|θ|+1)
    let H := A*(1+c₂)+14*σ*|θ|^3
    let x := ε+|n/l-1|
    let t := A*x
    let G := t*(1+c₂)+b
    q*H*x ≤ 1 → 0 < t ∧ t ≤ 1 ∧ 4*L*τ ≤ t ∧ 4*L^2*k*(V/j) ≤ t^2 ∧
      q*G ≤ 1 ∧ G ≤ H*x := by
  intro m L b c₂ A H x t G hx
  have hm : 0 ≤ m := by unfold m; positivity
  have hm₂ : m ≤ 2 := by
    unfold m
    linarith [(div_le_one hj).mpr hnj,(div_le_one hk).mpr hnk]
  have hmx : c*m-θ = θ*(n/l-1) := by
    rw [← hθ]
    unfold m
    field_simp
  have hL : 0 ≤ L := by unfold L; positivity
  have hxt : τ ≤ x := hτε.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hxd : |n/l-1| ≤ x := le_add_of_nonneg_left hε.le
  have hx₀ : 0 < x := by unfold x; positivity
  have hbase : L ≤ (208*c^2+|θ|+1)*x := by
    unfold L
    rw [hmx,abs_mul,show 52*(2*|c| *τ)*|c| *m = 104*|c|^2*τ*m by ring,sq_abs]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul hxt hm₂ hm hx₀.le)
      (by positivity : (0:ℝ) ≤ 104*c^2)
    linarith [mul_le_mul_of_nonneg_left hxd (abs_nonneg θ)]
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c₂ := by unfold c₂; positivity
  have hA : 0 < A := by unfold A; positivity
  have ht : 0 < t := by unfold t; positivity
  have hg : G ≤ H*x := by
    unfold G H t b
    linarith only [mul_le_mul_of_nonneg_left hxt (by positivity : 0 ≤ 14*σ*|θ|^3)]
  have htg : t ≤ G := by unfold G; nlinarith only [ht,hb,hc]
  have hq' : q*G ≤ 1 :=
    (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ q)).trans (by rwa [← mul_assoc])
  have ht' := htg.trans ((le_mul_of_one_le_left (ht.le.trans htg) hq).trans hq')
  have hh : (1+4*τ+2*Real.sqrt (k*(V/j)))*L ≤ t :=
    (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by unfold t A; ring)
  have hs := Real.sqrt_nonneg (k*(V/j))
  refine ⟨ht,ht',by linarith only [hh,hL,mul_nonneg hs hL],?_,hq',hg⟩
  have hs' : 2*Real.sqrt (k*(V/j))*L ≤ t := by linarith only [hh,hL,mul_nonneg hτ hL]
  have hsq := pow_le_pow_left₀ (by positivity) hs' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hsq
  exact le_trans (le_of_eq (by ring)) hsq
end WindowMerge
