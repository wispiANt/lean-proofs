module

public import Joined.TrialCalibratedPair
public import Joined.TrialSamplingCalibration

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem trial_sample_pair (M decay L B₀ D : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B₀) (hD : 1 ≤ D) :
    ∃ J H C₂ : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ J ∧ 0 ≤ H ∧ 0 ≤ C₂ ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) (hac : Disjoint A₁ A₂) (hbd : Disjoint B₁ B₂)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (f g₀ : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A₁ B₁ f) (hg : TrialRankTest l h A₂ B₂ g₀)
    (c₁ : α → ℝ) (c₂ : β → ℝ) (hc : ∑ x : α, c₁ x = 0) (hd : ∑ y : β, c₂ y = 0)
    (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (n₁ n₂ : ℕ)
    (ha : TrialMargins (Fintype.card α) n₁ A₁.card A₂.card l h η P)
    (hb : TrialMargins (Fintype.card β) n₂ B₁.card B₂.card (-h) (-l) η P)
    (S A : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (r ε : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hSP : S ≤ P),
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
    let E₀ := 4*C₂*(S/K+(ε+1/K)*S/P)*S
    let ρ (z : ℤ) := D*(ε+(1+z.natAbs)/K)
    |(2/r)*(∑ x, c₁ x^2)/P^2 + (2/r)*(∑ y, c₂ y^2)/P^2 - v| ≤ S/K+ρ 0*S/P →
    (∀ z ∈ Icc a b, ρ z ≤ 1/2 ∧
      TrialSampling c₁ A₁.card ((A₂.card : ℤ)+z).toNat r (ρ z) P L S B₀ ∧
      TrialSampling c₂ B₁.card ((B₂.card : ℤ)-z).toNat r (ρ z) P L S B₀) →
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
  obtain ⟨J,H,hw⟩ := trial_calibrated_pair M decay
  obtain ⟨N,hN,hsamp⟩ := trial_sampling_calibration M L B₀ hL hB
  have hd₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨J,H,N*D,?_⟩
  intro weight v hweight
  obtain ⟨hj,hh₀,hmain⟩ := hw weight v hweight
  refine ⟨hj,hh₀,mul_nonneg hN hd₀,?_⟩
  intro α β _ _ _ _ A₁ A₂ B₁ B₂ hac hbd l h hl hh upper hupper f g₀ hf hg
    c₁ c₂ hc hd P η hP hη n₁ n₂ ha hb S A hS hA r ε hr hε hSP K C₀ C₁ B a b
    s t orders aggregates d L₀ Q R C E₀ ρ hδ hs hmom ht
  have hp : 0 < P := by linarith
  have hK : 0 < K := by unfold K; positivity
  have hS' : 0 ≤ S := zero_le_one.trans hS
  have hz : 0 ∈ Icc a b := mem_Icc.mpr ⟨add_nonpos hl hl,add_nonneg hh hh⟩
  obtain ⟨_,hfit⟩ := trial_margin_reads A₁ A₂ B₁ B₂ l h hl hh n₁ n₂ η P ha hb
  have hcal (z : ℤ) (hz' : z ∈ Icc a b) :
      (𝔼 p : TrialOrders α β, ((𝔼 o ∈ orders z p, d z p o 0)-1)^2) ≤ (N*(S/K+ρ z*S/P))^2 ∧
      (z = 0 → (𝔼 o, trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c₁ c₂ P weight 0) o) ≤ 4*N*(S/K+ρ z*S/P)*S) := by
    have hρ : 0 ≤ ρ z := by unfold ρ; positivity
    have hρ' : ρ 0 ≤ ρ z := by
      unfold ρ
      simp only [Int.natAbs_zero,Nat.cast_zero]
      gcongr
      exact Nat.cast_nonneg _
    obtain ⟨he,hx,hy⟩ := hs z hz'
    have h0 : TrialReadFits A₁ B₁ 0 0 (s z) (t z) := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hfit z hz').1
      unfold TrialReadFits s t
      repeat' constructor <;> omega
    exact hsamp A₁ A₂ B₁ B₂ hac hbd c₁ c₂ hc hd r (ρ z) P S hr hρ he hP hS hSP
      weight v decay hweight z h0 hx hy (hδ.trans (by change S/K+ρ 0*S/P ≤ S/K+ρ z*S/P; gcongr))
  have hscale (z : ℤ) : N*(S/K+ρ z*S/P) ≤ N*D*(S/K+(ε+(1+z.natAbs)/K)*S/P) := by
    unfold ρ
    have hx := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (by positivity : 0 ≤ S/K) hD) hN
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx]
  have hbase : (𝔼 o, trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c₁ c₂ P weight 0) o) ≤ E₀ := by
    refine ((hcal 0 hz).2 rfl).trans ?_
    have hx := hscale 0
    simp only [Int.natAbs_zero,Nat.cast_zero,add_zero] at hx
    unfold E₀
    linarith only [mul_le_mul_of_nonneg_right hx hS']
  refine hmain A₁ A₂ B₁ B₂ hac hbd l h hl hh upper hupper f g₀ hf hg c₁ c₂ hc hd L hL
    (hs 0 hz).2.1.2.2.1 (hs 0 hz).2.2.2.2.1 P η hP hη n₁ n₂ ha hb S A hS hA
    ε (N*D) E₀ hε (by positivity) hbase ?_ hmom ht
  intro z hz'
  exact (hcal z hz').1.trans (pow_le_pow_left₀ (by unfold ρ; positivity) (hscale z) 2)

end Window.Pairs
