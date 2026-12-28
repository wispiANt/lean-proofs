module

public import Joined.NodeOuterEstimate
public import Joined.NodeStripTail

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_strip_input {m N n k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K : ℕ) (h₀ lo hi P A C B s : ℝ) (D : Family n) (i : ℤ)
    (hk : k ≤ m) (hl : l ≤ N) (hoff : (k:ℝ) = K+(i:ℝ))
    (hc : ∑ x, c (σ x) = 0) (hd : ∑ x, c (τ x) = 0) (hB : ∀ x, |c x| ≤ B)
    (hP : 0 < P) (hA : 1 ≤ A) (hC : 1 ≤ C) (hs : |s*i| * B ≤ 1) (hs' : 0 ≤ s)
    (hlo : h₀-5*P ≤ lo) (hhi : hi ≤ h₀+5*P)
    (hV : s*((k:ℝ)/m*(∑ x, c (σ x)^2) + (l:ℝ)/N*(∑ x, c (τ x)^2)) ≤ 1/4) :
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    let d := density (productSlice m N k l) (· ∈ H)
    (|(i:ℝ)| ≤ P*Real.sqrt (Real.log P) → d ≤ A/P*Real.exp (C*(i/P)^2)) →
    0 ≤ d ∧ d ≤ 1 ∧ d ≤ A/P*Real.exp (C*(i/P)^2) ∧
      (10*P ≤ |(i:ℝ)| → d ≤ Real.exp (-s*(i:ℝ)^2/4)) := by
  intro H d hstrip
  have hd' : d ≤ 1 := by
    unfold d density
    by_cases h : (productSlice m N k l).card = 0
    · simp [h]
    rw [div_le_one (by positivity)]
    exact_mod_cast card_filter_le _ _
  refine ⟨by unfold d density;positivity,hd',?_,?_⟩
  · rcases le_total |(i:ℝ)| (P*Real.sqrt (Real.log P)) with h|h
    · exact hstrip h
    have he : P ≤ Real.exp (C*(i/P)^2) := by
      rw [← Real.log_le_iff_le_exp hP]
      have hg : Real.sqrt (Real.log P) ≤ |(i:ℝ)/P| := by
        rw [abs_div,abs_of_pos hP,le_div_iff₀ hP,mul_comm];exact h
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
      rw [sq_abs] at hh
      have hlog : Real.log P ≤ Real.sqrt (Real.log P)^2 := by
        rcases le_total 0 (Real.log P) with h|h
        · exact (Real.sq_sqrt h).symm.le
        · exact h.trans (sq_nonneg _)
      exact hlog.trans (hh.trans (le_mul_of_one_le_left (sq_nonneg _) hC))
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A/P)))
    rwa [div_mul_cancel₀ _ hP.ne']
  · intro hi'
    refine node_strip_tail hk hl (fun x => c (σ x)) (fun x => c (τ x)) B P i s hc hd
      (fun _ => hB _) (fun _ => hB _) hs hs' hi' hV H ?_
    intro X hx
    obtain ⟨hX,_,h₁,h₂⟩ := mem_filter.mp hx
    unfold nodeResidual at h₁ h₂
    rw [(node_embedded_counts σ τ I hin hout X hX).2,node_embedded_sum σ τ I hin hout c X,
      Nat.cast_one] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hoff,hlo,hhi]

end Window.Pairs
