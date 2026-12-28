module

public import Joined.Recover.PrefixDrift

@[expose] public section

open Finset

namespace Window.Recover

/-- The residual count after subtracting the conditional mean on the side
of the reference width containing the prefix. -/
noncomputable def prefixNoise (a : Parameters) (X : Row a.n) (J v : ℕ) : ℝ :=
  let m := width a J
  let l := prefixCount m X
  if v ≤ m then
    (prefixCount v X : ℝ) - (l : ℝ)*v/m
  else
    (prefixCount v X : ℝ) - l - ((a.d : ℝ)-l)*((v : ℝ)-m)/(a.n-m : ℕ)

/-- A positive barrier height is witnessed at an actual prefix of the row. -/
theorem barrier_witness (a : Parameters) (X : Row a.n) (J : ℕ) {h : ℝ}
    (hv : 0 < a.ϑ) (hh : 0 < h) (hY : h ≤ barrierHeight a J X) :
    ∃ v ≤ a.n, centeredAtWidth a X v ≤
      a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-h/a.ϑ := by
  classical
  let f (v : ℕ) := a.ϑ*(a.ϑ*|(v : ℝ)-width a J|/(((4 : ℕ) : ℝ)*a.r)-centeredAtWidth a X v)
  let T := insert 0 ((range (a.n+1)).image f)
  have hmem : barrierHeight a J X ∈ T := max'_mem _ _
  have hp : 0 < barrierHeight a J X := hh.trans_le hY
  obtain ⟨v,hv',he⟩ := mem_image.mp ((mem_insert.mp hmem).resolve_left hp.ne')
  refine ⟨v,by have := mem_range.mp hv'; omega,?_⟩
  have hh' := hY.trans_eq he.symm
  dsimp only [f] at hh'
  simp only [Nat.cast_ofNat] at hh'
  change h ≤ a.ϑ*(a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-centeredAtWidth a X v) at hh'
  have h' : h/a.ϑ ≤ a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-centeredAtWidth a X v :=
    (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact hh')
  linarith only [h']

set_option maxHeartbeats 900000 in
/-- The deterministic implication for the barrier event in Lemma 10.3(a).
It applies to any rank at or above -h/(2ϑ). -/
theorem barrier_noise (a : Parameters) (X : Row a.n) (J : ℕ) {h : ℝ}
    (hr : 0 < a.r) (hm : 0 < width a J) (hn : width a J < a.n) (hJ : J ≤ a.d)
    (hv : 0 < a.ϑ) (hh : 0 < h)
    (hα : 3*a.ϑ/4 ≤ (Split.pure a J).α) (hβ : 3*a.ϑ/4 ≤ (Split.pure a J).β)
    (hl : -h/(2*a.ϑ) ≤ (prefixCount (width a J) X : ℝ)-J)
    (hY : h ≤ barrierHeight a J X) :
    ∃ v ≤ a.n, prefixNoise a X J v ≤ -h/(2*a.ϑ) -
      a.ϑ*|(v : ℝ)-width a J|/(2*a.r) := by
  obtain ⟨v,hvn,hvY⟩ := barrier_witness a X J hv hh hY
  refine ⟨v,hvn,?_⟩
  let m := width a J
  let l := (prefixCount m X : ℝ)-J
  let θ := a.ϑ
  let R := (a.r : ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  change 0 < θ at hv
  change 3*θ/4 ≤ (Split.pure a J).α at hα
  change 3*θ/4 ≤ (Split.pure a J).β at hβ
  change centeredAtWidth a X v ≤ θ*|(v : ℝ)-m|/(4*R) - h/θ at hvY

  have hq : 0 ≤ h/(2*θ) := by positivity
  by_cases hvm : v ≤ m
  · have hvR : (v : ℝ) ≤ m := by exact_mod_cast hvm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hCoeff0 : 0 ≤ (v : ℝ)/m := by positivity
    have hCoeff1 : (v : ℝ)/m ≤ 1 := (div_le_one hmR).mpr hvR
    have hLin : -h/(2*θ) ≤ l*v/m := by
      have hu := mul_le_mul_of_nonneg_right (show -h/(2*θ) ≤ l from hl) hCoeff0
      have h' := mul_le_mul_of_nonpos_left hCoeff1 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (by positivity : 0 ≤ 2*θ))
      nlinarith only [h',hu,show l*v/m=l*((v : ℝ)/m) by ring]
    have hDrift : (3*θ/4)*((m : ℝ)-v)/R ≤ (Split.pure a J).α*((m : ℝ)-v)/R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hvR)) hR.le
    have he := prefix_drift_left a X J v hr hm
    dsimp only at he
    have hNoise : prefixNoise a X J v =
        (prefixCount v X : ℝ) - (prefixCount m X : ℝ)*v/m := by
      unfold prefixNoise
      rw [ite_eq_left hvm]
    rw [← hNoise] at he
    change centeredAtWidth a X v = l*v/m+(Split.pure a J).α*((m : ℝ)-v)/R+prefixNoise a X J v at he
    change _ ≤ -h/(2*θ)-θ*|(v : ℝ)-m|/(2*R)
    rw [abs_of_nonpos (sub_nonpos.mpr hvR),neg_sub] at hvY ⊢
    have hE : h/θ = 2*(h/(2*θ)) := by ring
    have hD : (3*θ/4)*((m : ℝ)-v)/R = θ*((m : ℝ)-v)/(4*R)+θ*((m : ℝ)-v)/(2*R) := by ring
    rw [hD] at hDrift
    rw [hE] at hvY
    rw [neg_div] at hLin ⊢
    linarith only [hLin,hDrift,he,hvY]
  · have hmv : m ≤ v := by omega
    have hvR : (m : ℝ) ≤ v := by exact_mod_cast hmv
    let N : ℝ := (a.n-m : ℕ)
    have hNp : 0 < N := by dsimp [N,m]; exact_mod_cast (Nat.sub_pos_of_lt hn)
    have hbound : (v : ℝ)-m ≤ N := by
      dsimp [N]
      rw [Nat.cast_sub hn.le,sub_le_sub_iff_right]
      exact_mod_cast hvn
    have hCoeff0 : 0 ≤ 1-((v : ℝ)-m)/N := by rw [sub_nonneg,div_le_one hNp]; exact hbound
    have hCoeff1 : 1-((v : ℝ)-m)/N ≤ 1 := by
      linarith [div_nonneg (sub_nonneg.mpr hvR) hNp.le]
    have hLin : -h/(2*θ) ≤ l*(1-((v : ℝ)-m)/N) := by
      have hu := mul_le_mul_of_nonneg_right (show -h/(2*θ) ≤ l from hl) hCoeff0
      have h' := mul_le_mul_of_nonpos_left hCoeff1 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (by positivity : 0 ≤ 2*θ))
      linarith only [h',hu]
    have hDrift : (3*θ/4)*((v : ℝ)-m)/R ≤ (Split.pure a J).β*((v : ℝ)-m)/R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hvR)) hR.le
    have he := prefix_drift_right a X J v hr hn hJ
    dsimp only at he
    have hNoise : prefixNoise a X J v =
        (prefixCount v X : ℝ)-prefixCount m X-((a.d : ℝ)-prefixCount m X)*((v : ℝ)-m)/N := by
      unfold prefixNoise
      rw [ite_eq_right hvm]
    rw [← hNoise] at he
    change centeredAtWidth a X v = l*(1-((v : ℝ)-m)/N)+(Split.pure a J).β*((v : ℝ)-m)/R+
      prefixNoise a X J v at he
    change _ ≤ -h/(2*θ)-θ*|(v : ℝ)-m|/(2*R)
    rw [abs_of_nonneg (sub_nonneg.mpr hvR)] at hvY ⊢
    have hE : h/θ = 2*(h/(2*θ)) := by ring
    have hD : (3*θ/4)*((v : ℝ)-m)/R = θ*((v : ℝ)-m)/(4*R)+θ*((v : ℝ)-m)/(2*R) := by ring
    rw [hD] at hDrift
    rw [hE] at hvY
    rw [neg_div] at hLin ⊢
    linarith only [hLin,hDrift,he,hvY]

end Window.Recover
