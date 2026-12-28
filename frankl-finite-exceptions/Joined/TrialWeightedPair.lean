module

public import Joined.TrialAggregatePair
public import Joined.TrialCollectedCost
public import Joined.TrialFittedSupport
public import Joined.TrialPrivateTargets
public import Joined.TrialStoppedTransport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

theorem trial_weighted_pair (M decay : ℝ) :
    ∃ J H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ J ∧ 0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) (hac : Disjoint A₁ A₂) (hbd : Disjoint B₁ B₂)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (f g₀ : ℤ → Finset α → Finset β → Bool)
    (hf : TrialRankTest l h A₁ B₁ f) (hg : TrialRankTest l h A₂ B₂ g₀)
    (c₁ : α → ℝ) (c₂ : β → ℝ) (hc : ∑ x : α, c₁ x = 0) (hd : ∑ y : β, c₂ y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c₁ x| ≤ L) (hbd' : ∀ y, |c₂ y| ≤ L)
    (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (n₁ n₂ : ℕ)
    (hlayout : TrialLayout A₁ A₂ B₁ B₂ l h n₁ n₂ η P)
    (drift : ℤ → ℤ → TrialOrders α β → TrialOrders α β → ℝ)
    (S A C : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (ε C₂ E₀ : ℝ) (hε : 0 ≤ ε) (h₂ : 0 ≤ C₂)
    (hbase : (𝔼 o : TrialPairOrders A₁ A₂ B₁ B₂,
      trialCentralWeight A₁ A₂ B₁ B₂ (trialPotential c₁ c₂ P weight 0) o) ≤ E₀),
    let K := P^2
    let C₀ := 8*L*J/η + 4*M*L^2 + 800*J/η^2
    let C₁ := 10*L*J/η
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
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
  obtain ⟨J,hJ⟩ := trial_earlier_bound.{0,0} M decay
  obtain ⟨H,hH⟩ := trial_stopped_transport M decay
  refine ⟨J,H,?_⟩
  intro weight v hw
  obtain ⟨hj,hE⟩ := hJ weight v hw
  obtain ⟨hh₀,hR⟩ := hH weight v hw
  refine ⟨hj,hh₀,?_⟩
  intro α β _ _ _ _ A₁ A₂ B₁ B₂ hac hbd l h hl hh upper hupper f g₀ hf hg
    c₁ c₂ hc hd L hL hbc hbd' P η hP hη n₁ n₂ hlayout drift S A C hS hA hC
    ε C₂ E₀ hε h₂ hbase K C₀ C₁ B a b I q s t orders aggregates d L₀ hfit hfit' hmom ht
  have hp : 0 < P := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨u,w⟩ := trial_rank_weight_bounds c₁ c₂ P hp weight v M decay hw 0 A₁ A₂ B₁ B₂
    exact u.trans w
  have hz0 : 0 ∈ Icc a b := mem_Icc.mpr ⟨add_nonpos hl hl,add_nonneg hh hh⟩
  have hz : 0 ∈ Icc l h := mem_Icc.mpr ⟨hl,hh⟩
  obtain ⟨T,U,hT,hU,hend⟩ := trial_private_targets l h hl hh A₁ A₂ B₁ B₂ hac hbd f g₀
    (trial_fitted_support A₁ B₁ l h _ _ (hfit 0 hz0))
    (trial_fitted_support A₂ B₂ l h _ _ (hfit' 0 hz0)) hf hg
  refine ⟨T,U,hT,hU,hend,?_⟩
  intro law φ
  obtain ⟨hTX,hUY,hTU⟩ := hend c₁ c₂ P weight
  have hf0 := trial_cutoff_nonneg A₁ B₁ l h _ _ hl hh (hfit 0 hz0) f hf
  have hg0 := trial_cutoff_nonneg A₂ B₂ l h _ _ hl hh (hfit' 0 hz0) g₀ hg
  have hf16 : trialCutoffAverage A₁ B₁ l h f (fun x => (x.natAbs : ℝ)^16) ≤ A^4*S^16 :=
    by linarith only [hmom,hf0,hg0]
  have hg16 : trialCutoffAverage A₂ B₂ l h g₀ (fun x => (x.natAbs : ℝ)^16) ≤ A^4*S^16 :=
    by linarith only [hmom,hf0,hg0]
  obtain ⟨X₀,Y₀,hX,hY,hresult⟩ := trial_aggregate_pair A₁ A₂ B₁ B₂ l h hl hh upper hupper
    f g₀ hf hg c₁ c₂ weight v M decay hw drift (trialEarlier A₁ A₂ B₁ B₂ f g₀ c₁ c₂ P weight)
    S A C K hS hA hC (by unfold K; positivity) P B C₀ C₁ hp
    (by unfold B; positivity) (by unfold C₀; positivity) (by unfold C₁; positivity)
    law T U φ (fun o _ => hT o) (fun o _ => hU o) ε C₂ E₀ hε h₂ hbase hfit hfit' hmom ht
  refine ⟨X₀,Y₀,hX,hY,?_⟩
  intro stop back g mask hd4 hr hcenter mass pass p gain
  have sub (i : ℤ) (hi : i ∈ I) : i ∈ Icc l h :=
    mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  have sum (i j : ℤ) (hi : i ∈ Icc l h) (hj : j ∈ Icc l h) : i+j ∈ Icc a b :=
    mem_Icc.mpr ⟨add_le_add (mem_Icc.mp hi).1 (mem_Icc.mp hj).1,
      add_le_add (mem_Icc.mp hi).2 (mem_Icc.mp hj).2⟩
  have move (i j : ℤ) (hi : i ∈ Icc l h) (hj : j ∈ Icc l h) (e r u : Bool)
      (he : e = false → i = 0) (hr' : r = false → j = 0) (hu : u = true → e = true ∧ r = true) :=
    hR A₁ A₂ B₁ B₂ l h hl hh f g₀ (X₀ (i+j)) (Y₀ (i+j)) c₁ c₂ hc hd L hL hbc hbd'
      P η S A hP hη hS hA hf16 hg16 i j hi hj e r u he hr' n₁ n₂
      (hfit _ (sum i j hi hj)) (hfit' _ (sum i j hi hj)) (hX _ (sum i j hi hj))
      (hY _ (sum i j hi hj)) hlayout hu
  refine hresult hd4 hr hcenter ?_ ?_ ?_ ?_
  · intro i hi j hj'
    have hi' := sub i hi
    have hj'' := sub j hj'
    have hz' : i+j-1 ∈ Icc a b := by
      have := mem_Ioc.mp hi
      have := mem_Ioc.mp hj'
      rw [mem_Icc]
      unfold a b
      omega
    obtain ⟨hk,hm,hroom⟩ := trial_layout_room A₁ A₂ B₁ B₂ l h n₁ n₂ η P hlayout i j hi' hj''
    have hV := hE A₁ A₂ B₁ B₂ l h hl hh f g₀ (X₀ (i+j-1)) (Y₀ (i+j-1))
      c₁ c₂ hc hd L hL hbc hbd' P η S A hP hη hS hA hf16 hg16 i j hi hj'
      (hfit _ hz') (hfit' _ hz') (hX _ hz') (hY _ hz') hk hm hroom
    simpa only [C₀,C₁,K,g,back,stop,centeredSurvival,cutoffDifference,decide_eq_true_eq,
      d,mul_comm,mul_assoc,mul_left_comm] using! hV
  · intro i hi
    have hi' := sub i hi
    have hx := move i 0 hi' hz true false false (by simp) (fun _ => rfl) (by simp)
    have cost := (trial_collected_cost M H L P η (q i) 1 i.natAbs 0).1
    refine le_trans ?_ cost.le
    simp only [add_zero,trialObserved,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      Int.natAbs_zero,Nat.cast_zero,mul_one,sub_zero,trial_continue_unit] at hx
    rw [hTX i hi']
    exact hx
  · intro j hj'
    have hj'' := sub j hj'
    have hy := move 0 j hz hj'' false true false (fun _ => rfl) (by simp) (by simp)
    have cost := (trial_collected_cost M H L P η 1 (q j) 0 j.natAbs).2.1
    refine le_trans ?_ cost.le
    simp only [zero_add,trialObserved,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      Int.natAbs_zero,Nat.cast_zero,one_mul,sub_zero,trial_continue_unit] at hy
    rw [hUY j hj'']
    simpa only [g,back,centeredSurvival,decide_eq_true_eq,d,mul_comm] using! hy
  · intro i hi j hj'
    have hi' := sub i hi
    have hj'' := sub j hj'
    have hw' := move i j hi' hj'' true true true (by simp) (by simp) (by simp)
    have cost := (trial_collected_cost M H L P η (q i) (q j) i.natAbs j.natAbs).2.2
    refine le_trans ?_ cost.le
    rw [hTU i hi' j hj'']
    simpa only [g,back,stop,trialObserved,↓reduceIte,centeredSurvival,cutoffDifference,
      decide_eq_true_eq,d,mul_comm,mul_assoc,mul_left_comm] using! hw'

end Window.Pairs
