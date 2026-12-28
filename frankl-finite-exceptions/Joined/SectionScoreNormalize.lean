module

public import Joined.G4Normalize

@[expose] public section

/-! Centering end marks together with a centered middle score. -/

open Set MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

def sectionJoinedScore {ι κ : Type*} (ζ : ι → ℝ) (v : κ → ℝ) (P σ : ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => ζ i/P) (fun i => v i/σ)

theorem section_joined_score_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ζ : ι → ℝ) (v : κ → ℝ) (P σ : ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, sectionJoinedScore ζ v P σ i) = (∑ i, ζ i)/P := by
  rw [Fintype.sum_sum_type]
  change (∑ i, ζ i/P)+(∑ i, v i/σ) = _
  rw [← sum_div,← sum_div,hv,zero_div,add_zero]

theorem section_joined_score_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ζ : ι → ℝ) (v : κ → ℝ) (P σ : ℝ) (hv : ∑ i, v i = 0) :
    let c := sectionJoinedScore ζ v P σ
    let N := (Fintype.card ι : ℝ)+(Fintype.card κ : ℝ)
    let m := (∑ i, ζ i)/(N*P)
    (∑ i, (c i-m)) = 0 ∧
    (∑ i, (c i-m)^2) =
      (∑ i, (ζ i)^2)/P^2 + (∑ i, (v i)^2)/σ^2 - N*m^2 := by
  intro c N m
  have hsum : (∑ i, c i) = (∑ i, ζ i)/P := section_joined_score_sum ζ v P σ hv
  have hm : N*m = ∑ i, c i := by
    by_cases hN : N = 0
    · have hι : Fintype.card ι = 0 := by
        have hh : (Fintype.card ι : ℝ) = 0 := by
          dsimp [N] at hN
          linarith only [hN,show (0:ℝ) ≤ Fintype.card ι by positivity,show (0:ℝ) ≤ Fintype.card κ by positivity]
        exact_mod_cast hh
      haveI := Fintype.card_eq_zero_iff.mp hι
      rw [hN,zero_mul,hsum]
      simp
    · rw [hsum,show m = (∑ i, ζ i)/(N*P) from rfl]
      by_cases hP : P = 0
      · simp [hP]
      · field_simp
  have hc (x : ℝ) : ∑ _ : ι ⊕ κ, x = N*x := by
    simp [sum_const,Fintype.card_sum,N,add_mul]
  constructor
  · rw [sum_sub_distrib,hc,hm,sub_self]
  · have h₀ : (∑ i, (c i)^2) =
        (∑ i, (ζ i)^2)/P^2 + (∑ i, (v i)^2)/σ^2 := by
      rw [Fintype.sum_sum_type]
      change (∑ i, (ζ i/P)^2)+(∑ i, (v i/σ)^2) = _
      simp_rw [div_pow,← sum_div]
    simp_rw [sub_sq]
    have he : (∑ x, 2*c x*m) = (2*m)*(∑ x, c x) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_add_distrib,sum_sub_distrib,h₀,he,hc,← hm]
    ring

theorem section_joined_score_centering {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ζ : ι → ℝ) (v : κ → ℝ) (P σ r : ℝ) (X : Finset (ι ⊕ κ))
    (hN : 0 < (Fintype.card ι : ℝ)+(Fintype.card κ : ℝ))
    (hP : 0 < P) (hr : 0 < r) :
    let c := sectionJoinedScore ζ v P σ
    let N := (Fintype.card ι : ℝ)+(Fintype.card κ : ℝ)
    let m := (∑ i, ζ i)/(N*P)
    (∑ i ∈ X, (c i-m)) - ((∑ i ∈ X, c i)-(∑ i, ζ i)/(r*P)) =
      ((∑ i, ζ i)/P)*(1/r-(X.card:ℝ)/N) := by
  intro c N m
  rw [sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold m
  change _ = _ * (1/r-(X.card:ℝ)/N)
  field_simp [hN.ne',hP.ne',hr.ne']
  ring

end Diffuse
