module

public import Chord.IIDSmallCutoffsFull
public import Chord.IIDCommonLaw

@[expose] public section

/-! The finite challenge below quota one, including zero and negative
quota and the stated equality implication. -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

theorem iid_bound_quota_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l) (Y : Fin d → Ω → ℝ)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hquota : (d : ℝ)*μ/c-l < 1) :
    let b := (d : ℝ)*μ/c-l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ j : ℕ, b = j ∧ c*(j+l) ≤ d ∧ candidate d c l j = V d c l) := by
  apply iid_bound_of_remaining_interior P hd hc hl Y hmeas hind hlaw hrange hmean
  intro b hd₃ hb₀ _ _ _
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨hρp,hρ,hμ,hP,_⟩ := iid_commonLaw P j Y hmeas hind (fun i => hlaw i j)
    (hrange j) (hmean j)
  let := hρp
  rw [hP]
  apply iid_bound_small_cutoff_strict hd₃ (P.map (Y j)) hρ hμ ⟨hb₀,hquota⟩ hc hl
  have he : b+l = (d : ℝ)*μ/c := by dsimp [b]; ring
  rw [he, mul_div_cancel₀ _ (zero_lt_one.trans_le hc).ne']

end Chord
