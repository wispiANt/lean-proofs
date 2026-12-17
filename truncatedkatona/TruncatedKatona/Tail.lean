module
public import TruncatedKatona.Scaling
public import TruncatedKatona.EntropyLimit
public import TruncatedKatona.ExchangeGain

@[expose] public section
open Finset Real CubeEntropy
namespace Exchange
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

theorem residual {W R : Finset (Finset α)} (hr : R.Nonempty) (hs : R ⊆ W)
    (σ : Equiv.Perm ↥R) (hm : ∀ x : ↥R, Disjoint x.val (σ x).val)
    (hw : (intervals W).card ≤ 2 * W.card) :
    (R.card : ℝ) ≤ 2 * W.card * exp (-2 *
      ((Fintype.card α : ℝ)/2 - (∑ z ∈ R, (z.card : ℝ))/R.card)^2 / Fintype.card α) := by
  have hn := Fintype.card_pos (α := α)
  have hb : (intervals R).Nonempty := by
    obtain ⟨x,hx⟩ := hr
    exact ⟨x,mem_intervals.mpr ⟨x,hx,_,(σ ⟨x,hx⟩).property,Subset.refl _,
      subset_compl_iff_disjoint_right.mpr (hm ⟨x,hx⟩)⟩⟩
  have hi : intervals R ⊆ intervals W := by
    intro z hz
    obtain ⟨x,hx,y,hy,h⟩ := mem_intervals.mp hz
    exact mem_intervals.mpr ⟨x,hs hx,y,hs hy,h⟩
  obtain ⟨a,ha,hl⟩ := scaling σ hm
  have h := intervals_entropy hr hn hb ha hl
  have hp : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr hr
  have hq : (0:ℝ) < (intervals R).card := by exact_mod_cast card_pos.mpr hb
  have hi' : ((intervals R).card : ℝ) ≤ 2 * W.card := by
    exact_mod_cast (card_le_card hi).trans hw
  apply le_trans _ (mul_le_mul_of_nonneg_right hi' (exp_pos _).le)
  rw [← log_le_log_iff hp (by positivity), log_mul hq.ne' (exp_pos _).ne', log_exp]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  apply le_sub_iff_add_le.mpr h |>.trans
  apply le_of_eq
  field_simp
  ring

theorem tail_gain {s p t L : ℕ} {n d : ℝ}
    (hp : 2 * p = s + t) (hs : p ≤ s) (ht : 2 ≤ t)
    (hn : n = (Fintype.card α : ℝ) + s + 1) (hd : 0 < d) (hl : n ≤ 2*d^2)
    (hL : (Fintype.card α : ℝ)/2 + d ≤ L)
    (htest : n * exp (-2*d^2/n) / (exp 1*d) < ((t : ℝ)-1)/2)
    (W : Finset (Finset α)) (hw : W.Nonempty)
    (hr : ∀ X ∈ W, X.card ≤ L)
    (hpair : ∀ X ∈ W, ∃ Y ∈ W, Disjoint X Y)
    (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset α, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ W) :
    ∃ H, H ⊆ W ∧ Meets H ∧ s.choose p * W.card <
        (s.choose p + s.choose (p - 1)) * H.card := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := α))
  have hL' : Fintype.card α ≤ 2 * L := by
    exact_mod_cast (show (Fintype.card α : ℝ) ≤ 2*L by linarith)
  obtain ⟨hb,R,H,hrw,hshort,hh,hmeet,⟨σ,hσ⟩,hstar⟩ := tailReduction W L hL' hr hpair hc
  refine ⟨H,hh,hmeet,?_⟩
  have e : N * W.card + 2 * (∑ X ∈ R, (X.card : ℝ)) ≤
      2 * N * H.card + N * R.card := by unfold N; exact_mod_cast hstar
  rcases R.eq_empty_or_nonempty with h|h
  · subst R
    simp at e
    apply exchangeGain (r := 0) hp hs ht (card_pos.mpr hw) hN hn hd hl le_rfl _ _ htest
    · rw [mul_zero]
      apply le_of_mul_le_mul_left _ hN
      linarith
    · positivity
  let δ := N/2 - (∑ X ∈ R, (X.card : ℝ))/R.card
  have hR : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr h
  have hδ : d ≤ δ := by
    have hh' : ∑ X ∈ R, (X.card : ℝ) ≤ ∑ _X ∈ R, (N/2-d) := by
      apply sum_le_sum
      intro X hx
      have hh'' : (X.card:ℝ) + L < N := by unfold N; exact_mod_cast hshort X hx
      unfold N at *
      linarith
    rw [sum_const, nsmul_eq_mul, mul_comm] at hh'
    exact le_sub_comm.mpr ((div_le_iff₀ hR).mpr hh')
  apply exchangeGain hp hs ht (card_pos.mpr hw) hN hn hd hl hδ _ (residual h hrw σ hσ hb) htest
  unfold δ
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, sub_mul, sub_mul, div_mul_cancel₀ _ hR.ne']
  linarith
end Exchange
