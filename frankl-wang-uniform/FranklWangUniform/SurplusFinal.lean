module

public import FranklWangUniform.Double
public import FranklWangUniform.SurplusArithmetic

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section

def penaltyFactor (l d : ℚ) := (d-l)*(d-l-1)/(l*(l+1))

theorem surplus_linear {l d q a g : ℚ} (hl : 1 ≤ l) (hd : l+1 ≤ d) (hd' : d ≤ 2*l)
    (hq : q = d+l) (hg : 7*l/25 ≤ d-l)
    (h₂ : a ≤ A₂ l q) (h₃ : (l+2)*a + d*g ≤ (q+2)*A₃ l q) :
    (2-penaltyFactor l d)*a + (a+l*g)/(l+1) < 2*l/q - d*(d-1)/(q*(q+1)) := by
  have dl : 0 < d := by linarith
  have ql : 0 < q := by linarith
  have ll : 0 < l := by linarith
  have hH : penaltyFactor l d ≤ 1 := by
    rw [penaltyFactor,div_le_iff₀ (by positivity : 0 < l*(l+1)),one_mul]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) ll.le
  let u := 2-penaltyFactor l d + 1/(l+1) - l*(l+2)/(d*(l+1))
  let v := l/(d*(l+1))
  have hu : 0 ≤ u := by
    have : l*(l+2)/(d*(l+1)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < d*(l+1)),one_mul]
      nlinarith
    unfold u
    linarith [show 0 < 1/(l+1) by positivity]
  have hv : 0 ≤ v := by unfold v; positivity
  have hz := surplus_slack_identity (l := l) (d := d) (h := d-l) (q := q)
    (by ring) hq dl.ne' ql.ne' (by positivity) (by positivity) ll.ne'
      (by positivity) (by positivity)
  have hpos := surplus_numerator_pos hl hg
  have hh : 0 < l * (5*(d-l)^3 + 5*(d-l)^2*(l-1) + 10*(d-l)*l*(l+2)-3*l^3-l^2) /
      (20*d*q*(l+2)*(q+1)) := div_pos (mul_pos ll hpos) (by positivity)
  calc
    _ = u*a + v*((l+2)*a+d*g) := by unfold u v; field_simp; ring
    _ ≤ u*A₂ l q + v*((q+2)*A₃ l q) :=
      add_le_add (mul_le_mul_of_nonneg_left h₂ hu) (mul_le_mul_of_nonneg_left h₃ hv)
    _ = u*A₂ l q + l*(q+2)/(d*(l+1))*A₃ l q := by unfold v; ring
    _ < _ := sub_pos.mp (hz.symm ▸ hh)

variable {p : EndpointParameters}

theorem penalty_lower (p : EndpointParameters) :
    penaltyFactor p.l p.d ≤ ∑ j ∈ penaltyRanks p,
      penalty p j * ((j : ℚ)*(j+1)/((p.l : ℚ)*(p.l+1))-1) := by
  have hl := p.one_le_l
  have hd := p.l_lt_d
  have l : (0 : ℚ) < p.l := by exact_mod_cast hl
  have e (j) (hj : j ∈ penaltyRanks p) :
      (p.d+1 : ℚ) / (p.l * (p.l+1 : ℚ)) - penalty p j ≤
      penalty p j * ((j : ℚ)*(j+1)/((p.l : ℚ)*(p.l+1))-1) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    have hj' : (1 : ℚ) < j := by exact_mod_cast (by omega : 1 < j)
    have h' : (j : ℚ) < p.d := by exact_mod_cast hb
    rw [mul_sub,mul_one,sub_le_sub_iff_right,penalty,Nat.cast_sub (by omega : 1 ≤ p.d),
      Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    have h0 : (0 : ℚ) < (j : ℚ) - 1 := by linarith
    have h1 : (0 : ℚ) < j := by linarith
    field_simp
    nlinarith
  refine le_trans ?_ (sum_le_sum e)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,TailData.penalty_sum]
  have hc : (penaltyRanks p).card = p.d - (p.l+1) := by simp [penaltyRanks]
  rw [hc,Nat.cast_sub hd,Nat.cast_succ,Nat.cast_sub (by omega : 1 ≤ p.d),Nat.cast_one,penaltyFactor]
  apply le_of_eq
  field_simp
  ring

/-- Normalized form of the shadow estimate needed on the double section. -/
def DoubleShadow : Prop :=
  ∀ {p} (T : TailData p), ∀ c ∈ T.double, ∀ j ∈ penaltyRanks p,
    T.alpha (T.tail \ c) * ((j : ℚ)*(j+1)/(p.l*(p.l+1 : ℚ))) ≤
      density (T.tail \ c) (j+1) (T.legalComplements (T.tail \ c))

namespace TailData
variable (T : TailData p)

def correction (D : Finset (Fin p.n)) :=
  ∑ j ∈ penaltyRanks p, penalty p j *
    (density D (j+1) (T.legalComplements D) - T.alpha D)

theorem correction_lower (s : DoubleShadow) {c} (hc : c ∈ T.double) :
    penaltyFactor p.l p.d * T.alpha (T.tail \ c) ≤ T.correction (T.tail \ c) := by
  have ha : 0 ≤ T.alpha (T.tail \ c) := by unfold alpha density; positivity
  refine (mul_le_mul_of_nonneg_right (penalty_lower p) ha).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [mul_assoc,sub_mul,one_mul,mul_comm _ (T.alpha _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (s T c hc j hj) le_rfl)
    (by unfold penalty; positivity)

theorem sum_phi (D : Finset (Fin p.n)) (he : D.card = p.q+1) :
    (∑ v ∈ D, T.phi (D.erase v)) =
      D.card * (2*(1-T.alpha D) + T.correction D) -
      ∑ v ∈ D, density (D.erase v) (p.l+1)
        (cliqueLayer (D.erase v) p.l (T.legalComplements (D.erase v))) := by
  have hl : p.l < D.card := by rw [he]; unfold EndpointParameters.q; omega
  have h (j) (hj : j ∈ penaltyRanks p) :
      (∑ v ∈ D, penalty p j * (density (D.erase v) j (T.legalComplements (D.erase v)) -
         density (D.erase v) p.l (T.legalComplements (D.erase v)))) =
      D.card * (penalty p j * (density D (j+1) (T.legalComplements D) - T.alpha D)) := by
    have hj' := (mem_Ico.mp hj).2
    have hjD : j < D.card := by rw [he]; unfold EndpointParameters.q; omega
    rw [← mul_sum,sum_sub_distrib,T.mean_density j D hjD,T.mean_density p.l D hl,alpha]
    ring
  unfold phi
  dsimp only
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    T.mean_density p.l D hl,sum_comm (s := D) (t := penaltyRanks p),sum_congr rfl h,← mul_sum]
  unfold correction alpha
  ring

end TailData

theorem doubleSurplus_of_shadow (s : DoubleShadow) (r : PairwiseRatioBound) :
    DoubleSectionSurplus := by
  intro p T c hc
  let D := T.tail \ c
  have hD : D.card = p.q+1 := T.double_card hc
  have hq : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have hl : 1 ≤ (p.l : ℚ) := by exact_mod_cast p.one_le_l
  have hd : (p.l : ℚ)+1 ≤ p.d := by exact_mod_cast (show p.l+1 ≤ p.d from p.l_lt_d)
  have hd' : (p.d : ℚ) ≤ 2*p.l := by exact_mod_cast p.d_le_two_l
  have hp : (0 : ℚ) < p.q := by linarith
  have hg : 7*(p.l : ℚ)/25 ≤ (p.d : ℚ)-p.l := by
    have h : 7*(p.l : ℚ)+4 ≤ 25*(↑(p.d-p.l : ℕ) : ℚ) := by exact_mod_cast p.lower_gap
    rw [Nat.cast_sub p.l_lt_d.le] at h
    linarith
  obtain ⟨h₂,h₃⟩ := T.pair_bounds r hc
  have ha := surplus_linear hl hd hd' hq hg h₂ h₃
  have hb := T.mean_clique_le p.l D (by
    rw [hD]; unfold EndpointParameters.q; have := p.two_le_d; omega)
  let B := ∑ v ∈ D, density (D.erase v) (p.l+1)
      (cliqueLayer (D.erase v) p.l (T.legalComplements (D.erase v)))
  have hb' : B ≤ D.card * ((T.alpha D + p.l * T.gamma D)/(p.l+1 : ℚ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact hb
  have hI := T.correction_lower s hc
  change penaltyFactor p.l p.d * T.alpha D ≤ T.correction D at hI
  change (2-penaltyFactor p.l p.d)*T.alpha D + (T.alpha D + p.l*T.gamma D)/(p.l+1 : ℚ) < _ at ha
  have hs : (p.d : ℚ)*(p.d-1 : ℕ)/p.q =
      D.card*(2-2*p.d/(p.q : ℚ) - (2*p.l/(p.q : ℚ) -
        p.d*((p.d : ℚ)-1)/(p.q*(p.q+1 : ℚ)))) := by
    rw [hD,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by have := p.two_le_d; omega : 1 ≤ p.d),
      Nat.cast_one]
    field_simp
    rw [hq]
    ring
  rw [hs,sum_sub_distrib,T.sum_phi _ hD,sum_const,nsmul_eq_mul]
  have hpos : (0 : ℚ) < D.card := by rw [hD]; positivity
  have h1 := mul_lt_mul_of_pos_left ha hpos
  have h2 := mul_le_mul_of_nonneg_left hI hpos.le
  unfold B at hb'
  unfold D at *
  linarith only [hb',h1,h2]

end
end FranklWangUniform
