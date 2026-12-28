module

public import Joined.Tree.BoundedReservedAgreement
public import Joined.Tree.PrivateCompletionGeometry

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Pointwise Topology

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Start with two orders conditioned on the same central union.
Keep the unordered set in each half and independently sample its
internal order and unread complement in each of the four rows. -/
noncomputable def privateDisagreementProbability {m N n : ℕ} (A : CompletedOrderData m N n) : ℝ :=
  letI : CharZero ℝ := Last.Lev.averagingCharZero
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
  let R := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = I)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = O))
  let S := privateTrialFixers m N A.K A.g false
  let T := privateTrialFixers m N A.K A.g true
  let X := privateTrialCutoff A false
  let Y := privateTrialCutoff A true
  𝔼 p : OrderPair m N, 𝔼 r ∈ R, 𝔼 s ∈ S, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
    cutoffMismatch (X (p*s)+Y (p*t)) (X (p*r*s')+Y (p*r*t'))

set_option maxHeartbeats 650000 in
/-- The actual independent continuations agree with probability
controlled by the actual frozen pair gain and a cubic clip error. -/
theorem actual_private_agreement_rate {m N n : ℕ} (A : CompletedOrderData m N n)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) (hM : 1 ≤ A.M) (hclip : A.L ≤ A.M)
    (hK : 8*A.M ≤ A.K) (hg : 8*A.M ≤ A.g) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N)
    (hδ : (1/2 : ℝ)*m ≤ (m : ℝ)-(A.K+A.M : ℕ))
    (hε : (1/2 : ℝ)*N ≤ (N : ℝ)-(A.g+A.M : ℕ)) :
    privateDisagreementProbability A ≤
      1900*(A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g)+4*A.pairGain := by
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
  let R := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = I)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = O))
  let S := privateTrialFixers m N A.K A.g false
  let T := privateTrialFixers m N A.K A.g true
  let X := privateTrialCutoff A false
  let Y := privateTrialCutoff A true
  let u := 2*Real.sqrt 2/((1/2 : ℝ)*Real.sqrt (A.K-A.M : ℕ))+
    2*Real.sqrt 2/((1/2 : ℝ)*Real.sqrt (A.g-A.M : ℕ))
  let e := 2*(A.M : ℝ)^2*u
  have hR : R.Nonempty := ⟨(1,1),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩,
    mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩⟩
  have hS : S.Nonempty := private_trial_fixers_nonempty m N A.K A.g false
  have hT : T.Nonempty := private_trial_fixers_nonempty m N A.K A.g true
  have htest (b : Bool) (ρ : OrderPair m N) (hρ : ρ ∈ privateTrialFixers m N A.K A.g b) :
      (𝔼 p : OrderPair m N, cutoffMismatch (privateTrialCutoff A b p) (privateTrialCutoff A b (p*ρ))) ≤ e :=
    actual_private_completion_cost A hσ hτ hd hsep hF hclip (by omega) (by omega) hm hN hroomI hroomO
      (1/2) (1/2) (by norm_num) (by norm_num) hδ hε b ρ hρ
  have htransfer := private_completion_transfer R S T hR hS hT X Y e e (htest false) (htest true)
  change privateDisagreementProbability A ≤ _ at htransfer
  simp only [X,Y,← reserved_sum_eq_private_trial_cutoffs] at htransfer
  have hI : I ∈ slice m (2*A.K) :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hO : O ∈ slice N (2*A.g) :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hreserve : (𝔼 p : OrderPair m N, 𝔼 r ∈ R, cutoffMismatch (reservedCutoffSum A p) (reservedCutoffSum A (p*r))) =
      reservedDisagreementProbability A :=
    private_two_part_frame_pair_disintegration I O hI hO (fun p q => cutoffMismatch (reservedCutoffSum A p) (reservedCutoffSum A q))
  rw [hreserve] at htransfer
  have hrate := actual_reserved_agreement_rate A hσ hτ hd hsep hF hM hclip hK hg hm hN hroomI hroomO hδ hε
  change reservedDisagreementProbability A ≤ _ at hrate
  have hu : u ≤ 8*(1/Real.sqrt A.K+1/Real.sqrt A.g) := by
    dsimp only [u]
    calc
      _ ≤ 8/Real.sqrt A.K+8/Real.sqrt A.g := add_le_add
        (reserve_cutoff_inverse_sqrt_bound A.K A.M hM hK) (reserve_cutoff_inverse_sqrt_bound A.g A.M hM hg)
      _ = _ := by ring
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(A.M : ℝ)^2 by positivity)
  change e ≤ _ at he
  have hpow : (A.M : ℝ)^2 ≤ (A.M : ℝ)^3 :=
    pow_le_pow_right₀ (by exact_mod_cast hM) (by decide : (2 : ℕ) ≤ 3)
  have he' := mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ 1/Real.sqrt A.K+1/Real.sqrt A.g by positivity)
  have he'' : 0 ≤ (A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g) := by positivity
  nlinarith only [htransfer,hrate,he,he',he'']

/-- On a common slowly growing width, two independent private
continuations of the same union agree with probability tending to one. -/
theorem bounded_private_agreement (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧ (∀ i, Even (q i)) ∧
          ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε ∧
              privateDisagreementProbability A ≤ ε := by
  exact bounded_cutoff_agreement_of_rate @privateDisagreementProbability @actual_private_agreement_rate c₁ hc₁

end WindowTree
