module

public import Joined.SmoothPartsTransfer

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem expect_pi_cons {q : ℕ} {Ω : Fin (q + 1) → Type*}
    (S : ∀ i, Finset (Ω i)) (g : (∀ i, Ω i) → ℝ) :
    (𝔼 X ∈ Fintype.piFinset S, g X) =
      𝔼 x ∈ S 0, 𝔼 X ∈ Fintype.piFinset (Fin.tail S), g (Fin.cons x X) := by
  classical
  rw [← expect_product']
  apply expect_equiv (Fin.consEquiv Ω).symm
  · intro X
    rw [Fin.mem_piFinset_iff_zero_tail, mem_product]
    rfl
  · intro X _
    change g X = g ((Fin.consEquiv Ω) ((Fin.consEquiv Ω).symm X))
    rw [Equiv.apply_symm_apply]

theorem trial_two_smooth_slices :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m k l : ℕ), k ≤ n → l ≤ m →
    ∀ (b : Fin n → ℝ) (d : Fin m → ℝ), Centered b → Centered d →
    ∀ (f : ℝ → ℝ), SmoothTest f → LipschitzWith 1 f →
    ∀ μ ν τ : ℝ, 0 ≤ τ →
      let V := sliceVariance k (score b)
      let W := sliceVariance l (score d)
      |(𝔼 X ∈ slice n k, 𝔼 Y ∈ slice m l, f (μ + (score b X + score d Y))) -
        gaussianMean τ (fun x => f (ν+x))| ≤
        C * ((((min k (n-k) : ℕ) : ℝ) / n * (∑ i, |b i|^3) + V/n) +
          (((min l (m-l) : ℕ) : ℝ) / m * (∑ i, |d i|^3) + W/m)) +
          |μ-ν| + |V+W-τ^2|/2 := by
  obtain ⟨C,hC,h⟩ := conditional_smooth_parts_transfer
  refine ⟨C,hC,?_⟩
  intro n m k l hk hl b d hb hd f hf hlip μ ν τ hτ V W
  let N : Fin 2 → ℕ := Fin.cases n (fun _ => m)
  let K : Fin 2 → ℕ := Fin.cases k (fun _ => l)
  let B : (i : Fin 2) → Fin (N i) → ℝ :=
    Fin.cases (motive := fun i => Fin (N i) → ℝ) b (fun _ => d)
  have hK (i : Fin 2) : K i ≤ N i := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact hk
    · exact hl
  have hB (i : Fin 2) : Centered (B i) := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact hb
    · exact hd
  have hs := h 2 N K hK B hB f hf hlip μ ν τ hτ
  let S (i : Fin 2) := slice (N i) (K i)
  have hn : (Fintype.piFinset (Fin.tail (Fin.tail S))).Nonempty := by
    exact ⟨fun i => Fin.elim0 i,Fintype.mem_piFinset.mpr fun i => Fin.elim0 i⟩
  have he :
      expectation (Fintype.piFinset S) (fun X => f (μ + ∑ i, score (B i) (X i))) =
      (𝔼 X ∈ slice n k, 𝔼 Y ∈ slice m l, f (μ + (score b X + score d Y))) := by
    unfold expectation
    rw [← expect_eq_sum_div_card,expect_pi_cons]
    refine expect_congr rfl fun x _ => ?_
    rw [expect_pi_cons]
    refine expect_congr rfl fun y _ => ?_
    refine Eq.trans (expect_congr rfl fun z _ => ?_) (expect_const hn _)
    rw [Fin.sum_univ_two]
    rfl
  dsimp only at hs
  rw [he,Fin.sum_univ_two,Fin.sum_univ_two] at hs
  exact hs

end Window.Pairs
