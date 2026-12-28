module

public import BoundProof.Bounded45.Setup
public import BoundProof.Bounded45.Subsequence
public import BoundProof.First45.Main
public import BoundProof.First45.Large

@[expose] public section

/-! Section 8, using the two sequence conclusions of Proposition 6.1. -/

namespace Bounded45

open Filter FranklLarge
open scoped Topology

/-- A subsequence carries the families on their original ground sets. -/
def FamilySequence.subseq (s : FamilySequence) (φ : ℕ → ℕ) : FamilySequence where
  r := s.r ∘ φ
  n := s.n ∘ φ
  k := s.k ∘ φ
  t := s.t ∘ φ
  F i := s.F (φ i)

/-- Every feasible index occurs in the definition of `best` when the arity is positive. -/
theorem benchmark_le_best {r t k n K : ℕ} (hr : 0 < r) (hK : t + r * K ≤ n) :
    (frankl k K (initial n (t + r * K))).card ≤ best r t k n := by
  have hKn : K ≤ n := calc
    K = 1 * K := by simp
    _ ≤ r * K := Nat.mul_le_mul_right K hr
    _ ≤ n := by omega
  exact Finset.le_sup (f := fun j => (frankl k j (initial n (t + r * j))).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hK⟩)

/-- The inequality in the original variables implies the following facts in
the complement variables. -/
theorem complement_range {r k n : ℕ} (hr : 0 < r) (hk : r * k ≤ (r - 1) * n) :
    k ≤ n ∧ n ≤ r * (n - k) := by
  have he : (r - 1) * n + n = r * n := calc
    (r - 1) * n + n = (r - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ = r * n := by rw [show r - 1 + 1 = r by omega]
  have hkn : k ≤ n := by
    apply (Nat.mul_le_mul_left_iff hr).mp
    omega
  rw [Nat.mul_sub_left_distrib]
  exact ⟨hkn, by omega⟩

/-- The version of the fixed-deficit result required by §8. -/
def FixedDeficit : Prop :=
  ∀ (s : FamilySequence) (θ T₁ lambda₀ : ℝ), 0 < θ → 1 / 100 ≤ lambda₀ →
    Tendsto s.r atTop atTop → Tendsto s.lambdaRatio atTop (𝓝 lambda₀) →
    (∀ᶠ i in atTop, s.Eligible θ T₁ i) →
    ∀ d : ℕ, (∀ᶠ i in atTop, s.d i = d) → ∀ᶠ i in atTop, s.InitialModel i

/-- The version of the diverging-deficit result required by §8. -/
def DivergingDeficit : Prop :=
  ∀ (s : FamilySequence) (θ T₁ lambda₀ : ℝ), 0 < θ → 1 / 100 ≤ lambda₀ →
    Tendsto s.r atTop atTop → Tendsto s.lambdaRatio atTop (𝓝 lambda₀) →
    (∀ᶠ i in atTop, s.Eligible θ T₁ i) →
    Tendsto s.d atTop atTop → ∀ᶠ i in atTop, s.InitialModel i

/-- Under the conclusions of the two deficit cases, a sequence of
counterexamples with bounded t/r is impossible. -/
theorem noBoundedCounterexamples (fixed : FixedDeficit) (diverging : DivergingDeficit)
    (s : FamilySequence) (θ T₁ Λ : ℝ) (hθ : 0 < θ)
    (hr : Tendsto s.r atTop atTop)
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T₁ i)
    (hlambda : ∀ᶠ i in atTop, s.lambdaRatio i ∈ Set.Icc (1 / 100 : ℝ) Λ)
    (hbad : ∀ i : ℕ, ¬ IsFrankl (s.r i) (s.t i) (s.k i) (s.F i))
    (hInit : ∀ i (K : ℕ), s.t i + s.r i * K ≤ s.n i →
      (initial (s.n i) (s.t i + s.r i * K)).card = s.t i + s.r i * K) : False := by
  obtain ⟨lambda₀, hlambda₀, φ, hm, hlambdalim⟩ := ratioSubsequence hlambda
  let u := s.subseq φ
  have hum := hm.tendsto_atTop
  have hr' : Tendsto u.r atTop atTop := hr.comp hum
  have hlambda' : Tendsto u.lambdaRatio atTop (𝓝 lambda₀) := hlambdalim
  have hdata' : ∀ᶠ i in atTop, u.Eligible θ T₁ i := hum.eventually hdata
  have forbid : ∀ i, ¬ s.InitialModel i := by
    intro i h
    obtain ⟨K, hK, hF⟩ := h
    exact hbad i ⟨K, _, hInit i K hK, hF⟩
  rcases deficitSubsequence u.d with hd | ⟨D, ψ, hψ, hD⟩
  · obtain ⟨i, hi⟩ := (diverging u θ T₁ lambda₀ hθ hlambda₀.1 hr' hlambda' hdata' hd).exists
    exact forbid (φ i) hi
  · let v := u.subseq ψ
    have hv := hψ.tendsto_atTop
    have hdata'' : ∀ᶠ i in atTop, v.Eligible θ T₁ i := hv.eventually hdata'
    obtain ⟨i, hi⟩ :=
      (fixed v θ T₁ lambda₀ hθ hlambda₀.1 (hr'.comp hv) (hlambda'.comp hv) hdata'' D
        (Eventually.of_forall hD)).exists
    exact forbid (φ (ψ i)) hi

/-- The §8 assembly. The two inputs here are proof arguments for the two
cases of Proposition 6.1. The large-ratio and large-t/r cases are First45's. -/
theorem assembleTheoremA (fixed : FixedDeficit) (diverging : DivergingDeficit)
    (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℕ, ∀ r t k n : ℕ, C ≤ r → r ≤ 100 * t → t ≤ k →
      r * k ≤ (r - 1) * n → (n : ℝ) - t ≤ (1 - σ) * r * ((n : ℝ) - k) →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  classical
  obtain ⟨T₁, r₁, largeRatio⟩ := First45.large_ratio
  obtain ⟨Λ, largeT⟩ := First45.large_t σ hσ hσ'
  have hσ₀ : 0 < 1 - σ := sub_pos.mpr hσ'
  let θ : ℝ := 1 / (1 - σ) - 1
  have hθ : 0 < θ := by
    dsimp [θ]
    rw [sub_pos, lt_div_iff₀ hσ₀]
    linarith
  suffices shifted :
      ∃ C : ℕ, ∀ r t k n : ℕ, C ≤ r → r ≤ 100 * t → t ≤ k →
        r * k ≤ (r - 1) * n → (n : ℝ) - t ≤ (1 - σ) * r * ((n : ℝ) - k) →
        n + t + r - 3 < 2 * k →
        ∀ F : Finset (Finset (Fin n)), Admissible r t k F → Shifted F →
          best r t k n ≤ F.card → IsFrankl r t k F by
    obtain ⟨C, hC⟩ := shifted
    refine ⟨max C 3, fun r t k n hr ht htk hk hwin => ?_⟩
    exact LargeR.conjecture (by omega) (by omega) htk hk
      (hC r t k n (by omega) ht htk hk hwin)
  by_contra hf
  push Not at hf
  choose r t k n hr ht htk hk hwin hshift F hF hSh hbest hbad using
    fun i : ℕ => hf (max i (max 3 (max r₁ Λ)))
  let s : FamilySequence := ⟨r, n, k, t, F⟩
  have hrpos (i : ℕ) : 0 < r i := by have := hr i; omega
  have hcomp (i : ℕ) : k i ≤ n i ∧ n i ≤ r i * (n i - k i) :=
    complement_range (hrpos i) (hk i)
  have hnt (i : ℕ) : t i < n i := by
    have := hshift i
    have := (hcomp i).1
    have := htk i
    have := hr i
    omega
  have hrat (i : ℕ) : r i * (n i - k i) < T₁ * (n i - t i) := by
    by_contra! h
    obtain ⟨_, H⟩ :=
      largeRatio (r i) (t i) (k i) (n i) (by have := hr i; omega) (ht i) (htk i) (hk i) h
    have hMax := H (F i) (hF i)
    obtain ⟨K, M, hM, heq, _⟩ := hMax.2.mp (le_antisymm hMax.1 (hbest i))
    exact hbad i ⟨K, M, hM, heq⟩
  have htlt (i : ℕ) : t i < Λ * r i := by
    by_contra! h
    obtain ⟨_, H⟩ :=
      largeT (r i) (t i) (k i) (n i) (by have := hr i; omega) h (htk i) (hk i) (hwin i)
    have hMax := H (F i) (hF i)
    obtain ⟨K, M, hM, heq, _⟩ := hMax.2.mp (le_antisymm hMax.1 (hbest i))
    exact hbad i ⟨K, M, hM, heq⟩
  have hrs : Tendsto s.r atTop atTop :=
    tendsto_atTop.2 fun j => eventually_atTop.2 ⟨j, fun i hi => by change j ≤ r i; have := hr i; omega⟩
  have hdata : ∀ᶠ i in atTop, s.Eligible θ T₁ i := Eventually.of_forall fun i => by
    have hN : 0 < (n i : ℝ) - t i := sub_pos.mpr (by exact_mod_cast hnt i)
    have hd : ((n i - k i : ℕ) : ℝ) = (n i : ℝ) - k i := Nat.cast_sub (hcomp i).1
    have hlo : 1 + θ ≤ s.ratio i := by
      change 1 + θ ≤ (r i : ℝ) * ((n i - k i : ℕ) : ℝ) / ((n i : ℝ) - t i)
      rw [show 1 + θ = 1 / (1 - σ) by dsimp [θ]; ring, hd, le_div_iff₀ hN,
        div_mul_eq_mul_div, div_le_iff₀ hσ₀, one_mul]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hwin i
    have hhi : s.ratio i ≤ T₁ := by
      change (r i : ℝ) * ((n i - k i : ℕ) : ℝ) / ((n i : ℝ) - t i) ≤ T₁
      rw [div_le_iff₀ hN, ← Nat.cast_sub (hnt i).le]
      exact_mod_cast (hrat i).le
    exact ⟨ht i, (hcomp i).2, (hcomp i).1, hshift i, hlo, hhi, hF i, hSh i,
      fun K hK => (benchmark_le_best (hrpos i) hK).trans (hbest i)⟩
  have hlambda : ∀ᶠ i in atTop, s.lambdaRatio i ∈ Set.Icc (1 / 100 : ℝ) Λ :=
    Eventually.of_forall fun i => by
      change 1 / 100 ≤ (t i : ℝ) / r i ∧ (t i : ℝ) / r i ≤ Λ
      have hp : 0 < (r i : ℝ) := by exact_mod_cast hrpos i
      constructor
      · rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 100),
          one_mul, mul_comm]
        exact_mod_cast ht i
      · rw [div_le_iff₀ hp]
        exact_mod_cast (htlt i).le
  exact noBoundedCounterexamples fixed diverging s θ T₁ Λ hθ hrs hdata hlambda hbad
    (fun i K hK => Ma.card_seg hK)

end Bounded45
