module

public import FW.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Real inequalities underlying the score. Concavity interpolates the
weighted pair of powers directly, without introducing an inverse function. -/
namespace FW.Cells
noncomputable section

def A (p B a : ℝ) := ((1-a)/p)^B
def T (p B a : ℝ) := (a/(1-p))^B

theorem grid_gain {p B a s X D t : ℝ}
    (hp : 0 < p) (hq : p < 1) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hs : 0 ≤ s) (hs' : s < 1-p) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hx : 0 ≤ X) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hgrid : t*(A p B s-T p B s) ≤ A p B s-1)
    (hd : D ≤ X*(A p B a-T p B a))
    (hd' : s = 0 ∨ D ≤ X*(A p B s-T p B s)) :
    t*D ≤ X*(A p B a-1) := by
  rcases lt_or_ge a s with h|h
  · have hs0 : 0 < s := ha.trans_lt h
    have hA : A p B s ≤ A p B a :=
      Real.rpow_le_rpow (div_nonneg (by linarith) hp.le)
        (div_le_div_of_nonneg_right (by linarith) hp.le) hb
    calc
      _ ≤ t*(X*(A p B s-T p B s)) :=
        mul_le_mul_of_nonneg_left (hd'.resolve_left hs0.ne') ht
      _ = X*(t*(A p B s-T p B s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgrid.trans (by linarith)) hx
  let k := (1-p-a)/(1-p-s)
  have hden : 0 < 1-p-s := by linarith
  have hk : 0 ≤ k := div_nonneg (by linarith) hden.le
  have hk' : 0 ≤ 1-k := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  have he : k*(1-p-s) = 1-p-a := div_mul_cancel₀ _ hden.ne'
  have convex (x : ℝ) (h0 : 0 ≤ x) :
      k*x^B + (1-k) ≤ (k*x+(1-k))^B := by
    have hu := (Real.concaveOn_rpow hb hb').2 (Set.mem_Ici.mpr h0)
      (Set.mem_Ici.mpr (show (0:ℝ) ≤ 1 by norm_num)) hk hk' (by ring)
    simpa only [smul_eq_mul,Real.one_rpow,mul_one] using hu
  have hA : k*A p B s+(1-k) ≤ A p B a := by
    have e : k*((1-s)/p)+(1-k) = (1-a)/p := by field_simp; linarith
    simpa only [A,e] using convex ((1-s)/p) (div_nonneg (by linarith) hp.le)
  have hT : k*T p B s+(1-k) ≤ T p B a := by
    have hq' : 0 < 1-p := by linarith
    have e : k*(s/(1-p))+(1-k) = a/(1-p) := by field_simp; linarith
    simpa only [T,e] using convex (s/(1-p)) (div_nonneg hs hq'.le)
  have hh : t*(A p B a-T p B a) ≤ A p B a-1 := by
    linarith only [mul_le_mul_of_nonneg_left hgrid hk,
      mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hT ht]
  calc
    _ ≤ t*(X*(A p B a-T p B a)) := mul_le_mul_of_nonneg_left hd ht
    _ = X*(t*(A p B a-T p B a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hx

theorem floor_mul (x y : ℕ) : (↑(x/y) : ℝ)*y ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x y

theorem S_pos : (0:ℝ) < S := by unfold S; norm_num

theorem phi_bound {r : Row} {a t : ℝ} (hr : S < r.R) (hu : r.U < S)
    (ha : (r.R:ℝ)/S ≤ a) (ht : (r.U:ℝ)/S ≤ t) :
    (phi r : ℝ)/S ≤ 1 ∧ (phi r : ℝ)/S*(a-t) ≤ a-1 := by
  have hs := S_pos
  have h := floor_mul (S*(r.R-S)) (r.R-r.U)
  rw [Nat.cast_sub (hu.trans hr).le,Nat.cast_mul,Nat.cast_sub hr.le] at h
  have hr' : (S : ℝ) < r.R := by exact_mod_cast hr
  have hu' : (r.U : ℝ) < S := by exact_mod_cast hu
  change (phi r : ℝ)*_ ≤ _ at h
  have hh : (phi r : ℝ) ≤ S := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (hu'.trans hr'))
    nlinarith
  refine ⟨(div_le_one hs).mpr hh,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  apply le_of_mul_le_mul_right _ hs
  linarith only [h,mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp ha) (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp ht) (Nat.cast_nonneg (α := ℝ) (phi r))]

theorem score_false {G d i j k : ℕ} {g D a b c : ℝ}
    (h : S < S*G/d+i+j+k) (hd : D ≤ (d:ℝ)/S) (hp : 0 < D)
    (hg : (G:ℝ)/S ≤ g) (ha : (i:ℝ)/S*D ≤ a) (hb : (j:ℝ)/S*D ≤ b)
    (hc : (k:ℝ)/S*D ≤ c) (hbudget : g+a+b+c ≤ D) : False := by
  have hs := S_pos
  have hf := floor_mul (S*G) d
  rw [Nat.cast_mul] at hf
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hd)
    (Nat.cast_nonneg (α := ℝ) (S*G/d))
  have h2 : (↑(S*G/d) : ℝ)*D ≤ G := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hf,h1]
  have h3 : (S:ℝ) < ↑(S*G/d)+(i:ℝ)+j+k := by exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hs] at ha hb hc
  linarith only [mul_lt_mul_of_pos_right h3 hp,h2,(div_le_iff₀ hs).mp hg,ha,hb,hc,
    mul_le_mul_of_nonneg_right hbudget hs.le]

end
end FW.Cells
