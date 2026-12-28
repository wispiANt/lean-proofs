module

public import Chord.IndependentSmallAssembly
public import Chord.FiniteReduction

@[expose] public section

/-! Apply the heterogeneous small-dimensional bound to the common-law
product in the exact finite challenge statement. -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

theorem iid_bound_of_independentSharp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    (hsharp : IndependentSharp d) {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (d : ℝ)*μ/c-l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c*(k+l) ≤ d ∧ candidate d c l k = V d c l) := by
  apply iid_bound_of_remaining_interior P hd hc hl Y hmeas hind hlaw hrange hmean
  intro b _ hb _ _ hnBern
  let ν (i : Fin d) := P.map (Y i)
  let Q : ∀ _ : Fin d, UnitLaw μ := fun i =>
    ⟨ν i,(Measure.isProbabilityMeasure_map_iff (hmeas i).aemeasurable).mpr inferInstance,
      (ae_map_iff (hmeas i).aemeasurable measurableSet_Icc).mpr (hrange i),
      by
        change (∫ w, id w ∂P.map (Y i)) = μ
        rw [integral_map (hmeas i).aemeasurable aestronglyMeasurable_id]
        exact hmean i⟩
  have hν : MeasurePreserving (fun ω i => Y i ω) P (Measure.pi ν) :=
    ⟨Measurable.of_eval hmeas,hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)⟩
  have hA : MeasurableSet {y : Fin d → ℝ | ∑ i, y i ≤ b} :=
    measurableSet_le (measurable_iidSum d) measurable_const
  have hprob : P.real {ω | ∑ i, Y i ω ≤ b} = independentLowerTail Q b := by
    change P.real ((fun ω i => Y i ω) ⁻¹' {y : Fin d → ℝ | ∑ i, y i ≤ b}) = _
    rw [← map_measureReal_apply hν.measurable hA,hν.map_eq]
    rfl
  have hc₀ := zero_lt_one.trans_le hc
  have hμ := (Q ⟨0,by omega⟩).mean_mem.2
  have hD : c*b = (d : ℝ)*μ-c*l := by
    dsimp [b]
    rw [mul_sub,mul_div_cancel₀ _ hc₀.ne']
  have hMu : (d : ℝ)*μ ≤ d := by simpa using mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
  have hx : c*l ∈ Ioo 0 (d : ℝ) :=
    ⟨mul_pos hc₀ hl,by linarith only [hD,hMu,mul_pos hc₀ hb]⟩
  have hdef : c*l ≤ (∑ _i : Fin d, μ)-c*b := by
    rw [hD,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  obtain ⟨hB,hE⟩ := hsharp hc hx hb.le Q hdef
  rw [mul_div_cancel_left₀ _ hc₀.ne'] at hB hE
  rw [hprob]
  apply hB.lt_of_ne
  intro he
  apply hnBern
  intro i
  exact (ae_map_iff (hmeas i).aemeasurable ((measurableSet_singleton 1).insert 0)).mp (hE he i)

end Chord

namespace Chord

theorem iid_bound_through_six {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) (hd₆ : d ≤ 6)
    {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l) (Y : Fin d → Ω → ℝ)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (d : ℝ)*μ/c-l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c*(k+l) ≤ d ∧ candidate d c l k = V d c l) := by
  have hsharp : IndependentSharp d := by
    have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact @independentSharp_one
    · exact @independentSharp_two
    · exact @independentSharp_three
    · exact @independentSharp_four
    · exact @independentSharp_five
    · exact @independentSharp_six
  exact iid_bound_of_independentSharp P hd hsharp hc hl Y hmeas hind hlaw hrange hmean

end Chord
