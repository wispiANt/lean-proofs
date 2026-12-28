module

public import Joined.TripleFixedCalibration
public import Joined.TripleGroupFactor
public import Joined.TriplePartnerRow
public import Joined.TripleProductComparison
public import Joined.TripleWeightedSuccess

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

private theorem merger_add {a b x y w v t e i j : ℝ}
    (ha : |x-a| ≤ e) (hb : |y-b| ≤ e) (hw : |w-(x+y)| ≤ i)
    (he : w = v) (hv : v-j ≤ t) : a+b-(2*e+i+j) ≤ t := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp hw).1]

theorem triple_merger (L T M : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hM : 1 ≤ M) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ (p₁ p₂ : ℝ≥0) (a N H₀ : ℝ)
    (_ : 0 ≤ H₀) (_ : N ≤ M) (_ : N*H₀ ≤ M)
    (_ : p₁ + (p₂:ℝ) ≤ T) (_ : p₁*(a-1)^2 + (p₂:ℝ) ≤ T)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (hac : Disjoint A C) (hbd₀ : Disjoint B D)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x : α, c x = 0) (hd : ∑ y : β, d y = 0)
    (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hR : 1 ≤ R)
    (n₁ n₂ : ℕ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (hmom : 2^16 * (trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) +
      trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16)) ≤ R^4*P^16)
    (ε K b₁ b₂ τ τ₁ τ₂ : ℝ) (_ : 0 ≤ ε) (_ : 0 ≤ K)
    (_ : N = Real.sqrt (1+p₁*τ^2))
    (truth : ℤ → TrialOrders α β → Bool),
    let Z := Icc (l+l) (h+h)
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let x := trialPartScore c d P
    let parent (z) (p : TrialOrders α β) :=
      H₀ * Real.exp (-((p₂:ℝ)*(trialAggregateScore c d P (s z) (t z) p)^2)/2)
    let u₁ : ℝ × ℝ := (a-1,1)
    let v₁ : ℝ × ℝ := (-1,1)
    let row (I : Finset α) (U : Finset β) (f : ℤ → Finset α → Finset β → Bool)
        (u v : ℝ × ℝ) (b τ : ℝ) :=
      𝔼 X ∈ (univ : Finset α).powersetCard I.card, 𝔼 Y ∈ (univ : Finset β).powersetCard U.card,
        trialConditionalCutoff l h f (fun i => (i : ℝ)) X Y *
          gaussianMean τ (fun z => tripleProductWeight p₁ p₂ (N*H₀) u v (x X Y) (-b*x X Y+z))
    let energy (u : ℝ × ℝ) := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let m := (N*H₀)*(1+2*(((u₁.1-v₁.1)/2)^2*(p₁:ℝ)+((u₁.2-v₁.2)/2)^2*(p₂:ℝ)))
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let J := 8 * (m * (4*L)^2)^4 + 128 * (m*2)^4 * Q / η^4
    let C₀ (u : ℝ × ℝ) := 8*L*((N*H₀)*(1+energy u))/η + 4*((N*H₀)*energy u)*L^2 + 800*(N*H₀)/η^2
    let C₁ (u : ℝ × ℝ) := 10*L*((N*H₀)*(1+energy u))/η
    let H := C₀ u₁+C₁ u₁+C₀ v₁+C₁ v₁
    let m₀ := N*(1+2*((((a-1)-(-1))/2)^2*(p₁:ℝ)+(((0:ℝ)-0)/2)^2*(0:ℝ)))
    let J₀ := 8 * (m₀ * (4*L)^2)^4 + 128 * (m₀*2)^4 * Q / η^4
    let e (z : ℤ) := P/P^2 + (ε+(1+z.natAbs)/P^2)*P/P
    (∀ z ∈ Z, ∀ p : TrialOrders α β, TrialPartition A C B D l h z f g
      ((trialFront α (s z)).map p.1.toEmbedding) ((trialFront β (t z)).map p.2.toEmbedding) →
      truth z p = true) →
    (∀ z ∈ Z, TripleSampleScale univ univ c d (s z).toNat (t z).toNat A.card B.card
      a 1 P T (K*e z) τ) →
    TripleSampleScale univ univ c d (Fintype.card α-A.card) (Fintype.card β-B.card)
      C.card D.card 1 b₁ P T (K/P) τ₁ →
    TripleSampleScale univ univ c d (Fintype.card α-C.card) (Fintype.card β-D.card)
      A.card B.card 1 b₂ P T (K/P) τ₂ →
    row A B f u₁ v₁ b₁ τ₁ + row C D g v₁ u₁ b₂ τ₂ -
      (2*((1+R^2)*P*(G*(K/P))) +
        (64*R*(1+J)*P^2/P^2 + (C₀ u₁+C₁ u₁)*(64*R)^2*P^2/P^2 +
          2*H*(64*R)*P^2/P^2 + 2*H*(64*R)^2*P^3/(P^2*P)) +
        H₀*(128*R*(max 1 N)*(F*K+64*R*(1+J₀))*(P^2/P^2+ε*P^2/P+P^3/(P^2*P)))) ≤
    ∑ z ∈ Z, 𝔼 p, parent z p * ((if truth z p then 1 else 0) - baseline z) := by
  obtain ⟨F,hF,hfix⟩ := triple_fixed_calibration L T M hL hT hM
  obtain ⟨G,hG,hrow⟩ := triple_partner_row L T M hL hT hM
  refine ⟨F,G,hF,hG,?_⟩
  intro p₁ p₂ a N H₀ hH hNM hNH hq hq' α β _ _ _ _ A C B D l h hl hh f g hac hbd₀
    hf hg c d hc hd hbc hbd P η R hP hη hR n₁ n₂ ha hb hmom ε K b₁ b₂ τ τ₁ τ₂ hε hK hn truth
    Z s t x parent u₁ v₁ row energy m Q J C₀ C₁ H m₀ J₀ e htruth hscale hs₁ hs₂
  have hN : 0 ≤ N := hn.symm ▸ Real.sqrt_nonneg _
  have hNH' := mul_nonneg hN hH
  obtain ⟨X,Y,hread,hprod⟩ := triple_product_comparison p₁ p₂ (N*H₀) hNH' u₁ v₁ A C B D l h hl hh
    f g hac hbd₀ hf hg c d hc hd L hL hbc hbd P η P R hP hη hP hR n₁ n₂ ha hb hmom
  have fit := (triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb).2
  have subfit (z) (hz : z ∈ Z) (i) (hi : i ∈ Icc l h) : TrialReadFits A B i i (s z) (t z) := by
    have hf' : TrialReadFits A B l h (s z) (t z) := (fit z hz).1
    unfold TrialReadFits at *
    rw [mem_Icc] at hi
    omega
  have hsuccess := triple_weighted_success p₁ 0 N hN (a-1,0) (-1,0) A C B D l h hl hh f X Y
    c d hc hd L hL hbc hbd P η R (F*K) hP hη hR (by positivity) ε H₀ hε hH n₁ n₂ ha hb parent truth
    (fun z hz => (hread z hz).1)
    (fun z hz => by
      have hm := (hread z hz).2.2.2 (fun i => (i.natAbs:ℝ)^16)
      dsimp only at hm
      rw [hm]
      exact hmom)
    (fun z hz p => by
      unfold parent
      refine ⟨by positivity,mul_le_of_le_one_right hH (Real.exp_le_one_iff.mpr ?_)⟩
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    (fun z hz p o ho he => htruth z hz p ((hread z hz).2.2.1 p o ho he))
    (fun z hz => by
      rw [mul_assoc F]
      exact hfix A C B D c d hc hd hbc hbd P a (K*e z) τ p₁ N
        (by linarith [p₂.coe_nonneg]) hn hNM z (subfit z hz 0 (mem_Icc.mpr ⟨hl,hh⟩)) (hscale z hz))
  have hz : 0 ∈ Z := mem_Icc.mpr ⟨add_nonpos hl hl,add_nonneg hh hh⟩
  have hf₀ := trial_cutoff_nonneg A B l h _ _ hl hh (fit 0 hz).1 f hf
  have hg₀ := trial_cutoff_nonneg C D l h _ _ hl hh (fit 0 hz).2.1 g hg
  have hf₁ : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*P^16 := by
    linarith only [hf₀,hg₀,hmom]
  have hg₁ : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*P^16 := by
    linarith only [hf₀,hg₀,hmom]
  have hf₂ := hrow A C B D c d hc hd hbc hbd P b₁ (K/P) τ₁ p₁ p₂ (N*H₀) u₁ v₁
    (by simpa [v₁] using hq) hNH' hNH hs₁ l h hl hh f
    (trial_fitted_support A B l h _ _ (fit 0 hz).1) hf R hf₁
  have hg₂ := hrow C A D B c d hc hd hbc hbd P b₂ (K/P) τ₂ p₁ p₂ (N*H₀) v₁ u₁
    (by simpa [u₁] using hq') hNH' hNH hs₂ l h hl hh g
    (trial_fitted_support C D l h _ _ (fit 0 hz).2.1) hg R hg₁
  refine merger_add hf₂ hg₂ hprod ?_ hsuccess
  apply sum_congr rfl
  intro z hz
  apply expect_congr rfl
  intro p _
  apply expect_congr rfl
  intro o ho
  exact congrArg (fun w : ℝ => w * cutoffDifference (X z (p*o)+Y z (p*o)) z)
    (triple_group_factor p₁ p₂ a N H₀ A C B D c d P z _ p o
      (subfit z hz _ ((hread z hz).1 (p*o)).1) ho)

end Window.Pairs
