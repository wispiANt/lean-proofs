module

public import Joined.TripleCutoffParts
public import Joined.TripleCutoffUpper
public import Joined.TriplePartitionLower

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_partition_moment {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbdL : ∀ y, |d y| ≤ L)
    (V b : ℝ) (hP : 1 ≤ P) (hV : 0 ≤ V)
    (hv : ((((A ∪ C).card:ℤ)+(h+h)).toNat:ℝ)/Fintype.card α * (∑ x, c x^2) +
      ((((B ∪ D).card:ℤ)-(l+l)).toNat:ℝ)/Fintype.card β * (∑ y, d y^2) ≤ V*P^2) :
    let j := triplePartitionTest A C B D l h f g
    let m (i : ℤ) := (i.natAbs:ℝ)^16
    (∀ i ∈ Ioc (l+l) (h+h), 0 < i → ∀ (X : Finset α) (U : Finset β),
      j i X U = true → (i:ℝ)/P ≤ trialPartScore c d P X U + b) →
    trialCutoffAverage (A ∪ C) (B ∪ D) (l+l) (h+h) j m ≤
      2^16*(trialCutoffAverage A B l h f m + trialCutoffAverage C D l h g m) +
        (Nat.factorial 16:ℝ)*(1+Real.exp (2*b+4*V*Real.exp (2*L)))*P^16 := by
  intro j m hp
  let ψ (i : ℤ) := ((-i).toNat:ℝ)^16
  have hψ : Antitone ψ := by
    intro i k hik
    unfold ψ
    gcongr <;> omega
  have hz (i : ℤ) (hi : 0 ≤ i) : ψ i = 0 := by
    unfold ψ
    rw [Int.toNat_of_nonpos (by omega)]
    norm_num
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  have fit := (triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb).2 0 (mem_Icc.mpr ⟨hl',hh'⟩)
  obtain ⟨hj,hfit,_⟩ := triple_partition_law A C B D l h hl hh n₁ n₂ η P ha hb hac hbd f g hf hg
  have hu := triple_cutoff_upper _ _ _ _ _ _ hl' hh' hfit j hj c d hc hd L hL hbc hbdL P V b hP hV hv
    (fun i hi hi' X U _ _ => hp i hi hi' X U)
  have hd' := triple_partition_lower A C B D l h hl hh n₁ n₂ η P ha hb hac hbd f g hf hg ψ hψ hz
  have h₁ := (triple_cutoff_parts A B l h _ _ hl hh fit.1 f hf).2
  have h₂ := (triple_cutoff_parts C D l h _ _ hl hh fit.2.1 g hg).2
  have he := (triple_cutoff_parts _ _ _ _ _ _ hl' hh' hfit j hj).1
  rw [he,mul_add]
  exact add_le_add (hd'.trans (add_le_add h₁ h₂)) hu

end Window.Pairs
