module

public import Joined.TrialClippedPair
public import Joined.TrialFittedSupport
public import Joined.TripleMarginReads
public import Joined.TripleMixedExchange
public import Joined.TriplePrivateMeans
public import Joined.TripleSignedFourth
public import Joined.TripleSplitAxes
public import Joined.TripleStoppedMerger

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 850000

theorem triple_product_comparison (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u₁ v₁ : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (hac : Disjoint A C) (hbd₀ : Disjoint B D)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x : α, c x = 0) (hd : ∑ y : β, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (n₁ n₂ : ℕ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hmom : 2^16 * (trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) +
      trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16)) ≤ R^4*S^16) :
    let Z := Icc (l+l) (h+h)
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let O (z : ℤ) := trialOrdersAt α β (s z) (t z)
    let W := tripleProductWeight p₁ p₂ N u₁ v₁
    let split := tripleSplitWeight A C B D c d P W
    let x := trialPartScore c d P
    let row (I J : Finset α) (K L : Finset β) (b : ℤ → Finset α → Finset β → Bool) (r s : ℝ × ℝ) :=
      𝔼 X ∈ (univ : Finset α).powersetCard I.card, 𝔼 R ∈ (univ : Finset β).powersetCard K.card,
        trialConditionalCutoff l h b (fun i => (i : ℝ)) X R *
          (𝔼 Y ∈ (univ \ X).powersetCard J.card, 𝔼 V ∈ (univ \ R).powersetCard L.card,
            tripleProductWeight p₁ p₂ N r s (x X R) (x Y V))
    let energy (u : ℝ × ℝ) := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let m := N*(1+2*(((u₁.1-v₁.1)/2)^2*(p₁:ℝ)+((u₁.2-v₁.2)/2)^2*(p₂:ℝ)))
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let J := 8 * (m * (4*L)^2)^4 + 128 * (m*2)^4 * Q / η^4
    let C₀ (u : ℝ × ℝ) := 8*L*(N*(1+energy u))/η + 4*(N*energy u)*L^2 + 800*N/η^2
    let C₁ (u : ℝ × ℝ) := 10*L*(N*(1+energy u))/η
    let H := C₀ u₁+C₁ u₁+C₀ v₁+C₁ v₁
    ∃ X Y : ℤ → TrialOrders α β → ℤ,
      (∀ z ∈ Z, TrialReads A B true l h (s z) (t z) f (X z) ∧
        TrialReads C D false l h (s z) (t z) g (Y z) ∧
        (∀ p, ∀ o ∈ O z, z ≤ X z (p*o) + Y z (p*o) →
          TrialPartition A C B D l h z f g ((trialFront α (s z)).map p.1.toEmbedding)
            ((trialFront β (t z)).map p.2.toEmbedding)) ∧
        ∀ ψ : ℤ → ℝ,
          (𝔼 p : TrialOrders α β, 𝔼 o ∈ O z, (ψ (X z (p*o)) + ψ (Y z (p*o)))) =
            trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ) ∧
      |(∑ z ∈ Z, 𝔼 p : TrialOrders α β, 𝔼 o ∈ O z,
          split z p o (X z (p*o)) * cutoffDifference (X z (p*o) + Y z (p*o)) z) -
        (row A C B D f u₁ v₁ + row C A D B g v₁ u₁)| ≤
        64*R*(1+J)*S^2/P^2 + (C₀ u₁+C₁ u₁)*(64*R)^2*S^2/P^2 +
          2*H*(64*R)*S^2/P^2 + 2*H*(64*R)^2*S^3/(P^2*P) := by
  intro Z s t O W split x row energy m Q J C₀ C₁ H
  obtain ⟨layout,fit⟩ := triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb
  obtain ⟨X,Y,hread⟩ := trial_split_laws A C B D l h hl hh f g hf hg
    (fun z hz => (fit z hz).1) (fun z hz => (fit z hz).2.1)
  refine ⟨X,Y,hread,?_⟩
  have hz : 0 ∈ Z := mem_Icc.mpr ⟨add_nonpos hl hl,add_nonneg hh hh⟩
  have hf₀ := trial_cutoff_nonneg A B l h _ _ hl hh (fit 0 hz).1 f hf
  have hg₀ := trial_cutoff_nonneg C D l h _ _ hl hh (fit 0 hz).2.1 g hg
  have hf₁ : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16 := by
    linarith only [hf₀,hg₀,hmom]
  have hg₁ : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16 := by
    linarith only [hf₀,hg₀,hmom]
  obtain ⟨T,U,hT,hU,hend⟩ := trial_private_signed_endpoint l h hl hh A C B D hac hbd₀ f g
    (trial_fitted_support A B l h _ _ (fit 0 hz).1)
    (trial_fitted_support C D l h _ _ (fit 0 hz).2.1) hf hg
  let w := fun X Y R V => W (x X R) (x Y V)
  obtain ⟨h₁,h₂,_⟩ := hend w
  have hmean := triple_private_means p₁ p₂ N u₁ v₁ A C B D hac hbd₀ l h hl hh f g c d P T U hT hU h₁ h₂
  let I := Ioc l h
  let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs : ℝ)^4)
  let stop (z : ℤ) (p o : TrialOrders α β) := X z (p*o)
  let back (z : ℤ) (p o : TrialOrders α β) := Y z (p*o)
  let test (z : ℤ) (p o : TrialOrders α β) (j : ℤ) := decide (j ≤ back z p o)
  let mask (z i : ℤ) (p o : TrialOrders α β) := decide (i ≤ stop z p o) != decide (i ≤ 0)
  let drift := tripleSignedDrift A C B D c d P W
  have hI : I ⊆ Z := by
    intro i hi
    simp only [I,Z,mem_Ioc,mem_Icc] at hi ⊢
    omega
  have hi' : I ⊆ Icc l h := Ioc_subset_Icc_self
  have hsum (i) (hi : i ∈ I) (j) (hj : j ∈ I) : i+j ∈ Z ∧ i+j-1 ∈ Z := by
    simp only [I,Z,mem_Ioc,mem_Icc] at hi hj ⊢
    omega
  have hp : 0 < P := by linarith
  have hJ : 0 ≤ J := by unfold J Q; positivity
  have hc₀ (u) : 0 ≤ C₀ u := by unfold C₀ energy; positivity
  have hc₁ (u) : 0 ≤ C₁ u := by unfold C₁ energy; positivity
  have hH : 0 ≤ H := by unfold H; linarith only [hc₀ u₁,hc₀ v₁,hc₁ u₁,hc₁ v₁]
  have haxis (i) (hi : i ∈ I) := triple_split_axes p₁ p₂ N hN u₁ v₁ A C B D l h hl hh f g
    (X i) (Y i) c d hc hd L hL hbc hbd P η S R hP hη hS hR hf₁ hg₁ i (hi' hi) n₁ n₂ layout
    (fit i (hI hi)).1 (fit i (hI hi)).2.1 (hread i (hI hi)).1 (hread i (hI hi)).2.1
  obtain ⟨hq,hM,hprof⟩ := trial_split_profile (Γ := TrialOrders α β) (Ω := TrialOrders α β) S R hS hR
  have hfront (z) (hz : z ∈ Z) (i : ℤ) :
      (𝔼 p, 𝔼 o ∈ O z, |cutoffDifference (stop z p o) i|) ≤ q i ^ 4 := by
    apply hprof univ (fun _ => O z) (stop z) (back z) univ_nonempty
      (fun _ _ => (trial_order_preserves _ _).1) _ i _ (by simp)
    exact (congrArg (fun x : ℝ => 2^16*x) ((hread z hz).2.2.2 (fun i => (i.natAbs:ℝ)^16))).trans_le hmom
  have hbound := triple_stopped_merger Z I I hI hI (fun _ => univ) (fun z _ => O z) stop test split
    (fun z hz p _ o _ => clipped_support hl hh (((hread z hz).1 (p*o)).1))
    (fun z hz p _ o _ => clipped_survival hl hh (((hread z hz).2.1 (p*o)).1))
    drift mask S R (1+J) (P^2) q q hS hR (by positivity) (by positivity)
    (fun i _ => hq i) (fun i _ => hM i) (fun z _ _ _ => (trial_order_preserves _ _).1)
    (by
      intro z hz i hi _
      obtain ⟨hX,hV⟩ := (fit z hz).2.2 i (hi' hi)
      refine (triple_signed_fourth A C B D c d hc hd L P η hL hP hη hbc hbd p₁ p₂ N hN u₁ v₁
        z i l h (hi' hi) hX hV (fit z hz).1).trans ?_
      change J/P^8 ≤ ((1+J)/P^2)^4
      rw [div_pow,← pow_mul]
      exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left zero_le_one : J ≤ 1+J).trans
        (le_self_pow₀ (by linarith only [hJ] : 1 ≤ 1+J) (by decide : (4 : ℕ) ≠ 0))) (by positivity))
    (by
      intro z hz i _ _
      simpa only [mask,deviation_indicator] using hfront z hz i)
    P H (C₀ u₁) (C₁ u₁) hp hH (hc₀ _) (hc₁ _) (fun i _ => hq i) (fun i _ => hM i)
    (fun i hi j hj => (hsum i hi j hj).1) (fun i hi j hj => (hsum i hi j hj).2)
    univ T U (trialCentralWeight A C B D w)
    (fun o _ => clipped_support hl hh (hT o)) (fun o _ => clipped_support hl hh (hU o))
    (by
      intro z hz i hi _
      exact expect_congr rfl fun p _ => triple_signed_exchange A C B D l h f (X z) c d P W z i hi p
        (fit z hz).1 (hread z hz).1)
    (by
      intro i hi j hj
      obtain ⟨hk,hm,hr⟩ := triple_layout_room A C B D l h n₁ n₂ η P layout i j (hi' hi) (hi' hj)
      have he := triple_mixed_exchange p₁ p₂ N hN u₁ v₁ A C B D l h hl hh f g X Y c d hc hd
        L hL hbc hbd P η S R hP hη hS hR hf₁ hg₁ i j hi hj
        (fun z hz => ⟨(fit z hz).1,(fit z hz).2.1⟩)
        (fun z hz => (hread z hz).1) (fun z hz => (hread z hz).2.1) hk hm hr
      simpa only [C₀,C₁,energy,q,O,s,t,test,back,stop,split,W,centeredSurvival,cutoffDifference,decide_eq_true_eq,
        mul_comm,mul_assoc,mul_left_comm] using! he)
    (by
      intro i hi
      rw [h₁ i (hi' hi)]
      refine (haxis i hi).1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · change C₀ u₁ + C₁ u₁ ≤ H
        unfold H
        linarith only [hc₀ v₁,hc₁ v₁]
      · have hqi : 0 ≤ q i := (hq i).1
        positivity)
    (by
      intro i hi
      rw [h₂ i (hi' hi)]
      simp only [centeredSurvival,test,back,decide_eq_true_eq]
      refine (haxis i hi).2.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · change C₀ v₁ + C₁ v₁ ≤ H
        unfold H
        linarith only [hc₀ u₁,hc₁ u₁]
      · have hqi : 0 ≤ q i := (hq i).1
        positivity)
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ hmean.symm))) hbound
  refine sum_congr rfl fun z _ => expect_congr rfl fun p _ => expect_congr rfl fun o _ => ?_
  simp only [test,stop,back,cutoffDifference,decide_eq_true_eq,sub_le_iff_le_add,add_comm]

end Window.Pairs
