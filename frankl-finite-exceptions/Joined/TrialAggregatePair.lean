module

public import Joined.TrialClippedPair
public import Joined.TrialRankBounds
public import Joined.TrialSplitLaws

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialSplitWeight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ) (z : ℤ)
    (p o : TrialOrders α β) (i : ℤ) : ℝ :=
  let s := (A.card : ℤ)+C.card+z
  let t := (B.card : ℤ)+D.card-z
  let X := trialRead A B true s t (p*o) i
  let Y := trialRead C D false s t (p*o) (z-i)
  trialRankWeight c d P F z X.1 Y.1 X.2 Y.2

noncomputable def trialPartitionBit {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h z : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (R : Finset α) (S : Finset β) : ℝ :=
  @ite ℝ (TrialPartition A C B D l h z f g R S) (Classical.propDecidable _) 1 0

theorem trial_aggregate_pair {α β Δ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A₁ A₂ : Finset α) (B₁ B₂ : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (f g₀ : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A₁ B₁ f) (hg : TrialRankTest l h A₂ B₂ g₀)
    (c₁ : α → ℝ) (c₂ : β → ℝ) (weight : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ)
    (hweight : AllowedWeight weight v M decay)
    (drift : ℤ → ℤ → TrialOrders α β → TrialOrders α β → ℝ) (H : ℤ → ℤ → ℝ)
    (S A C K : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 < K)
    (P B C₀ C₁ : ℝ) (hP : 0 < P) (hB : 0 ≤ B) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (law : Finset Δ) (T U : Δ → ℤ) (φ : Δ → ℤ → ℝ)
    (hT : ∀ w ∈ law, T w ∈ Icc l h) (hU : ∀ w ∈ law, U w ∈ Icc l h)
    (ε C₂ E₀ : ℝ) (hε : 0 ≤ ε) (h₂ : 0 ≤ C₂)
    (hbase : (𝔼 w ∈ law, φ w 0) ≤ E₀) :
    let a := l+l
    let b := h+h
    let I := Ioc l h
    let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (A*S^4/(i.natAbs : ℝ)^4)
    let s (z : ℤ) := (A₁.card : ℤ)+A₂.card+z
    let t (z : ℤ) := (B₁.card : ℤ)+B₂.card-z
    let orders (z : ℤ) (_ : TrialOrders α β) := trialOrdersAt α β (s z) (t z)
    let aggregates (_ : ℤ) := (univ : Finset (TrialOrders α β))
    let d := trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P weight
    let L₀ := max 1 M
    (∀ z ∈ Icc a b, TrialReadFits A₁ B₁ l h (s z) (t z)) →
    (∀ z ∈ Icc a b, TrialReadFits A₂ B₂ l h (s z) (t z)) →
    2^16 * (trialCutoffAverage A₁ B₁ l h f (fun x => (x.natAbs : ℝ)^16) +
      trialCutoffAverage A₂ B₂ l h g₀ (fun x => (x.natAbs : ℝ)^16)) ≤ A^4*S^16 →
    (∀ z ∈ Icc a b, (𝔼 p : TrialOrders α β, trialPartitionBit A₁ A₂ B₁ B₂ l h z f g₀
      ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding)) ≤ upper z) →
    ∃ X₀ Y₀ : ℤ → TrialOrders α β → ℤ,
      (∀ z ∈ Icc a b, TrialReads A₁ B₁ true l h (s z) (t z) f (X₀ z)) ∧
      (∀ z ∈ Icc a b, TrialReads A₂ B₂ false l h (s z) (t z) g₀ (Y₀ z)) ∧
    let stop (z : ℤ) (p o : TrialOrders α β) := X₀ z (p*o)
    let back (z : ℤ) (p o : TrialOrders α β) := Y₀ z (p*o)
    let g (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) (j : ℤ) := decide (j ≤ back z c x)
    let mask (z i : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) := decide (i ≤ stop z c x) != decide (i ≤ 0)
    (∀ z ∈ Icc a b, ∀ i ∈ I, (𝔼 c ∈ aggregates z, 𝔼 x ∈ orders z c, drift z i c x ^ 4) ≤ (C/K)^4) →
    (∀ z ∈ Icc a b, ∀ i ∈ I, ∀ c ∈ aggregates z,
      (𝔼 x ∈ orders z c, cutoffDifference (stop z c x) i * (d z c x i - d z c x (i-1))) =
      (𝔼 x ∈ orders z c, if mask z i c x then drift z i c x else 0)) →
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, ((𝔼 x ∈ orders z c, d z c x 0)-1)^2) ≤
      (C₂ * (S/K + (ε + (1 + z.natAbs)/K)*S/P))^2) →
    let mass (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) := d z c x (stop z c x)
    let pass (z : ℤ) (c : TrialOrders α β) (x : TrialOrders α β) := g z c x (z-stop z c x)
    let p (z : ℤ) (c : TrialOrders α β) :=
      ∑ x ∈ orders z c, if pass z c x then trialMass (orders z c) (mass z c) x else 0
    let gain := ∑ z ∈ Icc a b, 𝔼 c ∈ aggregates z, p z c * (1 - p z c)
    let E (z : ℤ) (F : TrialOrders α β → TrialOrders α β → ℝ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, F a x
    let F (z i : ℤ) (a : TrialOrders α β) (x : TrialOrders α β) := cutoffDifference (stop z a x) i
    let L (z j : ℤ) (a : TrialOrders α β) (x : TrialOrders α β) := centeredSurvival (g z a x) j
    let X (i : ℤ) := E i (fun a x => F i i a x * d i a x i)
    let Y (j : ℤ) := E j (fun a x => d j a x 0 * L j j a x)
    let W (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x i * L z j a x))
    let V (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x (i-1) * L z j a x))
    (∀ i ∈ I, ∀ j ∈ I, |V (i+j-1) i j - H i j| ≤
      C₀ / K * (q i ^ 2 * q j ^ 2) + C₁ / K * (q i * q j)) →
    let D (w : Δ) (i : ℤ) := φ w i - φ w (i-1)
    (∀ i ∈ I, |X i - (𝔼 w ∈ law, cutoffDifference (T w) i * D w i)| ≤
      B * (i.natAbs * q i / K)) →
    (∀ j ∈ I, |Y j - (𝔼 w ∈ law, cutoffDifference (U w) j * D w j)| ≤
      B * (j.natAbs * q j / K)) →
    (∀ i ∈ I, ∀ j ∈ I, |W (i+j) i j - H i j -
      (𝔼 w ∈ law, cutoffDifference (T w) i * cutoffDifference (U w) j *
        (D w (i+j) - D w (i+j-1)))| ≤
      B * (((i.natAbs : ℝ) + j.natAbs) * q i * q j / (K * P))) →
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
  intro a b I q s t orders aggregates d L₀ hfit hfit' hmom ht
  obtain ⟨X₀,Y₀,hread⟩ := trial_split_laws A₁ A₂ B₁ B₂ l h hl hh f g₀ hf hg hfit hfit'
  refine ⟨X₀,Y₀,fun z hz => (hread z hz).1,fun z hz => (hread z hz).2.1,?_⟩
  intro stop back g mask hd hr hcenter mass pass p gain E F L X Y W V hv step hx hy hw
  refine trial_clipped_pair l h hl hh upper hupper aggregates orders stop back d drift H
    S A C K hS hA hC hK P B C₀ C₁ hP hB h₀ h₁ law T U φ hT hU
    ε L₀ C₂ E₀ hε (le_max_left _ _) h₂ hbase (fun _ _ => univ_nonempty)
    (fun z _ _ _ => (trial_order_preserves (s z) (t z)).1) ?_ ?_ ?_ hd hr hcenter ?_ hv hx hy hw
  · intro z hz p _ o _
    exact ⟨((hread z hz).1 (p*o)).1,((hread z hz).2.1 (p*o)).1⟩
  · intro z hz
    have he := (hread z hz).2.2.2 (fun x => (x.natAbs : ℝ)^16)
    exact (congrArg (fun x : ℝ => 2^16 * x) he).trans_le hmom
  · intro z hz
    refine le_trans (expect_le_expect fun p _ => ?_) (ht z hz)
    unfold trialPartitionBit
    split
    · rename_i he
      obtain ⟨o,ho,i,_,_,hi,hj⟩ := of_decide_eq_true he
      have hp : z ≤ X₀ z (p*o) + Y₀ z (p*o) := by
        unfold stop at hi
        unfold back at hj
        omega
      rw [if_pos ((hread z hz).2.2.1 p o ho hp)]
    · split <;> norm_num
  · intro z hz p _ o _
    have he := trial_rank_weight_bounds c₁ c₂ P hP weight v M decay hweight z
      (trialRead A₁ B₁ true (s z) (t z) (p*o) (stop z p o)).1
      (trialRead A₂ B₂ false (s z) (t z) (p*o) (z-stop z p o)).1
      (trialRead A₁ B₁ true (s z) (t z) (p*o) (stop z p o)).2
      (trialRead A₂ B₂ false (s z) (t z) (p*o) (z-stop z p o)).2
    exact ⟨he.1,he.2.trans (le_max_right _ _)⟩

end Window.Pairs
