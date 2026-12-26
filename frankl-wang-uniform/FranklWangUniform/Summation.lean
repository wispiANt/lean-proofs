module

public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

variable {p : EndpointParameters} (T : TailData p)

def TailData.surplus (x : Finset (Fin p.n)) : ℚ :=
  T.phi (T.tail \ x) - 2 * p.d / (p.q : ℚ)

/-- The budget inequality for the sections of the shifted family. -/
def SectionBudget : Prop :=
  ∀ {p} (T : TailData p),
    (T.H.card : ℚ) + (T.forbidden p.d).card ≤
      ((p.n - 2).choose p.d : ℚ) + 2 * T.single.card + T.double.card

/-- The surplus after summing over double-point tails, before the factor `q/d`. -/
def SummedSurplus : Prop :=
  ∀ {p} (T : TailData p),
    (p.d : ℚ) / p.q * T.double.card ≤ ∑ x ∈ T.single, T.surplus x

/-- The deficit and surplus bounds give the shifted endpoint bound. -/
theorem shifted_endpoint_bound (budget : SectionBudget) (count : MissingSetCount)
    (surplus : SummedSurplus) : T.H.card ≤ (p.n - 2).choose p.d := by
  have hd : (0 : ℚ) < p.d := by exact_mod_cast (show 0 < p.d from by have := p.two_le_d; omega)
  have hq : (0 : ℚ) < p.q := by
    exact_mod_cast (show 0 < p.q from by unfold EndpointParameters.q; have := p.two_le_d; omega)
  have hqd : (0 : ℚ) ≤ (p.q : ℚ) / p.d := (div_pos hq hd).le
  have hscale : ((p.q : ℚ) / p.d) * (p.d / (p.q : ℚ)) = 1 := by
    field_simp
  have hscale₂ : ((p.q : ℚ) / p.d) * (2 * p.d / (p.q : ℚ)) = 2 := by
    field_simp
  have hs := mul_le_mul_of_nonneg_left (surplus T) hqd
  rw [← mul_assoc, hscale, one_mul] at hs
  have hcount := (count T).1
  have hsum :
      ((p.q : ℚ) / p.d) * (∑ x ∈ T.single, T.surplus x) =
      ((p.q : ℚ) / p.d) * (∑ x ∈ T.single, T.phi (T.tail \ x)) -
        2 * T.single.card := by
    simp only [TailData.surplus, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
    congr 1
    rw [mul_left_comm, hscale₂, mul_comm]
  rw [hsum] at hs
  have hb := budget T
  exact_mod_cast (show (T.H.card : ℚ) ≤ ((p.n - 2).choose p.d : ℚ) by linarith)

end

end FranklWangUniform
