module

public import Joined.TrialMarginReads
public import Joined.TrialSignedFourth
public import Joined.TrialWeightedPair

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 4000000

theorem trial_calibrated_pair (M decay : ℝ) :
    ∃ J H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ J ∧ 0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) (hac : Disjoint A₁ A₂) (hbd : Disjoint B₁ B₂)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (f g₀ : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A₁ B₁ f) (hg : TrialRankTest l h A₂ B₂ g₀)
    (c₁ : α → ℝ) (c₂ : β → ℝ) (hc : ∑ x : α, c₁ x = 0) (hd : ∑ y : β, c₂ y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c₁ x| ≤ L) (hbd' : ∀ y, |c₂ y| ≤ L)
    (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (n₁ n₂ : ℕ)
    (ha : TrialMargins (Fintype.card α) n₁ A₁.card A₂.card l h η P)
    (hb : TrialMargins (Fintype.card β) n₂ B₁.card B₂.card (-h) (-l) η P)
    (S A : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (ε C₂ E₀ : ℝ) (hε : 0 ≤ ε) (h₂ : 0 ≤ C₂)
    (hbase : (𝔼 o : TrialPairOrders A₁ A₂ B₁ B₂,
      trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c₁ c₂ P weight 0) o) ≤ E₀),
    let K := P^2
    let C₀ := 8*L*J/η + 4*M*L^2 + 800*J/η^2
    let C₁ := 10*L*J/η
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
    let a := l+l
    let b := h+h
    let s (z : ℤ) := (A₁.card : ℤ)+A₂.card+z
    let t (z : ℤ) := (B₁.card : ℤ)+B₂.card-z
    let orders (z : ℤ) (_ : TrialOrders α β) := trialOrdersAt α β (s z) (t z)
    let aggregates (_ : ℤ) := (univ : Finset (TrialOrders α β))
    let d := trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P weight
    let L₀ := max 1 M
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    let C := 1 + R
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, ((𝔼 x ∈ orders z c, d z c x 0)-1)^2) ≤
      (C₂ * (S/K + (ε + (1 + z.natAbs)/K)*S/P))^2) →
    2^16 * (trialCutoffAverage A₁ B₁ l h f (fun x => (x.natAbs : ℝ)^16) +
      trialCutoffAverage A₂ B₂ l h g₀ (fun x => (x.natAbs : ℝ)^16)) ≤ A^4*S^16 →
    (∀ z ∈ Icc a b, (𝔼 p : TrialOrders α β, trialPartitionBit A₁ A₂ B₁ B₂ l h z f g₀
      ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding)) ≤ upper z) →
    ∃ T U : TrialPairOrders A₁ A₂ B₁ B₂ → ℤ,
      (∀ o, T o ∈ Icc l h) ∧ (∀ o, U o ∈ Icc l h) ∧
      (∀ (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ),
      let φ (o : TrialPairOrders A₁ A₂ B₁ B₂) (z : ℤ) :=
        trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c d P F z) o
      let step (o) (i : ℤ) := φ o i - φ o (i-1)
      let W := trialRankWeight c d P F
      (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * step o i) =
        trialCentral A₁ A₂ B₁ B₂ (trialPrior f i) (fun _ _ => 1) (W i)) ∧
      (∀ j ∈ Icc l h, (𝔼 o, cutoffDifference (U o) j * step o j) =
        trialCentral A₁ A₂ B₁ B₂ (fun _ _ => 1) (trialPrior g₀ j) (W j)) ∧
      (∀ i ∈ Icc l h, ∀ j ∈ Icc l h,
        (𝔼 o, cutoffDifference (T o) i * cutoffDifference (U o) j *
          (step o (i+j) - step o (i+j-1))) =
          trialCentral A₁ A₂ B₁ B₂ (trialPrior f i) (trialPrior g₀ j)
            (fun x y u v => W (i+j) x y u v - W (i+j-1) x y u v))) ∧
    let law := (univ : Finset (TrialPairOrders A₁ A₂ B₁ B₂))
    let φ (o : TrialPairOrders A₁ A₂ B₁ B₂) (z : ℤ) :=
      trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c₁ c₂ P weight z) o
    ∃ X₀ Y₀ : ℤ → TrialOrders α β → ℤ,
      (∀ z ∈ Icc a b, TrialReads A₁ B₁ true l h (s z) (t z) f (X₀ z)) ∧
      (∀ z ∈ Icc a b, TrialReads A₂ B₂ false l h (s z) (t z) g₀ (Y₀ z)) ∧
    let stop (z : ℤ) (p o : TrialOrders α β) := X₀ z (p*o)
    let back (z : ℤ) (p o : TrialOrders α β) := Y₀ z (p*o)
    let g (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) (j : ℤ) := decide (j ≤ back z c x)
    let mass (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) := d z c x (stop z c x)
    let pass (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) := g z c x (z-stop z c x)
    let p (z : ℤ) (c : TrialOrders α β) :=
      ∑ x ∈ orders z c, if pass z c x then trialMass (orders z c) (mass z c) x else 0
    let gain := ∑ z ∈ Icc a b, 𝔼 c ∈ aggregates z, p z c * (1 - p z c)
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper z) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
        (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (192*(4*L₀*A))^(h/3)*S^h) ∧
      (𝔼 w ∈ law, φ w (T w + U w)) + gain -
        128*A*L₀*(C₂+64*A*C)*(S^2/K + ε*S^2/P + S^3/(K*P)) -
        (64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
          2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) + E₀) ≤
        ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  obtain ⟨J,H,h⟩ := trial_weighted_pair M decay
  refine ⟨J,H,?_⟩
  intro weight v hw
  obtain ⟨hj,hh₀,hmain⟩ := h weight v hw
  refine ⟨hj,hh₀,?_⟩
  intro α β _ _ _ _ A₁ A₂ B₁ B₂ hac hbd l h hl hh upper hupper f g₀ hf hg
    c₁ c₂ hc hd L hL hbc hbd' P η hP hη n₁ n₂ ha hb S A hS hA
    ε C₂ E₀ hε h₂ hbase K C₀ C₁ B a b s t orders aggregates d L₀ Q R C hcenter hmom ht
  obtain ⟨hlayout,hfit⟩ := trial_margin_reads A₁ A₂ B₁ B₂ l h hl hh n₁ n₂ η P ha hb
  have hR : 0 ≤ R := by unfold R Q; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right hR
  let drift := trialSignedDrift A₁ A₂ B₁ B₂ c₁ c₂ P weight
  obtain ⟨T,U,hT,hU,hend,X₀,Y₀,hX,hY,hr⟩ := hmain A₁ A₂ B₁ B₂ hac hbd l h hl hh
    upper hupper f g₀ hf hg c₁ c₂ hc hd L hL hbc hbd' P η hP hη n₁ n₂ hlayout drift
    S A C hS hA (zero_le_one.trans hC) ε C₂ E₀ hε h₂ hbase
    (fun z hz => (hfit z hz).1) (fun z hz => (hfit z hz).2.1) hmom ht
  refine ⟨T,U,hT,hU,hend,X₀,Y₀,hX,hY,hr ?_ ?_ hcenter⟩
  · intro z hz i hi
    have hi' : i ∈ Icc l h := mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
    obtain ⟨hx,hv⟩ := (hfit z hz).2.2 i hi'
    refine (trial_signed_fourth A₁ A₂ B₁ B₂ c₁ c₂ hc hd L P η hL hP hη hbc hbd'
      weight v M decay hw z i l h hi' hx hv (hfit z hz).1).trans ?_
    change R/P^8 ≤ (C/P^2)^4
    rw [div_pow,← pow_mul]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left zero_le_one : R ≤ C).trans
      (le_self_pow₀ hC (by decide : (4 : ℕ) ≠ 0))) (by positivity)
  · intro z hz i hi p _
    exact trial_signed_exchange A₁ A₂ B₁ B₂ l h f (X₀ z) c₁ c₂ P weight z i hi p
      (hfit z hz).1 (hX z hz)

end Window.Pairs
