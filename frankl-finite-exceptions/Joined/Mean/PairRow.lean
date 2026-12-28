module

public import Joined.Mean.PartnerTransfer
public import Joined.Mean.RowBound

@[expose] public section

/-! The part of one row in the primitive of a pair, for one outcome of the design: the partner is
replaced by its Gaussian mean, for the tilted weight and for the compensated weight. -/

open Finset Window Window.Pairs WindowLong
open scoped NNReal BigOperators

namespace WindowMean

/-- The tests of a row, as used for the cutoff. -/
structure RowTests {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) : Prop where
  low : l ≤ 0
  high : 0 ≤ h
  fits : ∀ i ∈ Icc l h, TrialFits A B i
  test : TrialRankTest l h A B f

/-- The bias of the partner and all smooth functions of it cost this multiple of `P·e`. -/
noncomputable def meanSquare {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (c : α → ℝ)
    (d : β → ℝ) (P : ℝ) : ℝ := rowMean A B l h f c d P fun i x => ((i:ℝ)/P-x)^2

theorem young {x y ω : ℝ} (hω : 0 < ω) : -(ω/2*x^2)-1/(2*ω)*y^2 ≤ x*y := by
  have : x*y-(-(ω/2*x^2)-1/(2*ω)*y^2) = (ω*x+y)^2/(2*ω) := by field_simp; ring
  have h : 0 ≤ (ω*x+y)^2/(2*ω) := by positivity
  linarith

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem average_mul (k n : ℕ) (c : α → ℝ) (d : β → ℝ) (P : ℝ) (X : Finset α) (U : Finset β)
    (s : ℝ) (φ : ℝ → ℝ) : partnerAverage k n c d P X U (fun y => s*φ y) =
      s*partnerAverage k n c d P X U φ := by
  unfold partnerAverage; simp only [mul_expect]

theorem average_add (k n : ℕ) (c : α → ℝ) (d : β → ℝ) (P : ℝ) (X : Finset α) (U : Finset β)
    (φ χ : ℝ → ℝ) : partnerAverage k n c d P X U (fun y => φ y+χ y) =
      partnerAverage k n c d P X U φ+partnerAverage k n c d P X U χ := by
  unfold partnerAverage; simp only [expect_add_distrib]

theorem average_const {k n : ℕ} {c : α → ℝ} {d : β → ℝ} {P : ℝ} {X : Finset α} {U : Finset β}
    (hX : k ≤ (univ \ X).card) (hU : n ≤ (univ \ U).card) (s : ℝ) :
    partnerAverage k n c d P X U (fun _ => s) = s := by
  change (𝔼 Y ∈ (univ \ X).powersetCard k, 𝔼 V ∈ (univ \ U).powersetCard n, s) = s
  rw [expect_const (powersetCard_nonempty.mpr hU),expect_const (powersetCard_nonempty.mpr hX)]

end

/-- The mean of an odd function of the score, with an absolute constant. -/
theorem odd_terms (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {c : α → ℝ} {d : β → ℝ} {k l m n : ℕ} {r ε P S : ℝ} {v : ℝ≥0},
    PairSample c d k l m n r ε P S L B v → 24*(v:ℝ) ≤ 1/32 →
    (∀ q, 1 ≤ q → q ≤ 24 → |𝔼 X ∈ (univ : Finset α).powersetCard k,
      𝔼 U ∈ (univ : Finset β).powersetCard m, trialPartScore c d P X U*
        normalizedTilt q v (trialPartScore c d P X U)| ≤ C*sampleError ε P S) ∧
    ∀ q, 1 ≤ q → q ≤ 6 → |𝔼 X ∈ (univ : Finset α).powersetCard k,
      𝔼 U ∈ (univ : Finset β).powersetCard m, gaussPrim q (trialPartScore c d P X U)| ≤
        C*sampleError ε P S := by
  obtain ⟨C,hC,h⟩ := row_odd L B hL hB
  obtain ⟨K₀,hK₀⟩ : ∃ K₀ : ℝ, K₀ = 10^4*24^3 := ⟨_,rfl⟩
  have hK₁ : 0 < K₀ := by rw [hK₀]; norm_num
  refine ⟨K₀*C,by positivity,?_⟩
  intro α β _ _ _ _ c d k l m n r ε P S v hs hv
  obtain ⟨hP,hS,hSP⟩ := hs.sizes
  have he : C*S/P^2 ≤ C*sampleError ε P S := by
    have : 0 ≤ ε*S/P := by have := hs.err.1; positivity
    unfold sampleError
    rw [mul_div_assoc]; gcongr; linarith
  have key (f : ℝ → ℝ) (K : ℝ) (hK : 0 < K) (hK' : K ≤ K₀) (hf : SmoothTest (fun x => f x/K) ∧
      LipschitzWith 1 (fun x => f x/K) ∧ Function.Odd (fun x => f x/K)) :
      |𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
        f (trialPartScore c d P X U)| ≤ K₀*C*sampleError ε P S := by
    have h₁ := h c d hs.centered hs.centered' k l m n r ε P S (by linarith [hs.rows]) hs.err.2 hP hS
      hSP hs.inner hs.outer _ hf.1 hf.2.1 hf.2.2
    simp only [← expect_div] at h₁
    rw [abs_div,abs_of_pos hK,div_le_iff₀ hK] at h₁
    have h₀ : 0 ≤ C*sampleError ε P S := (by positivity : 0 ≤ C*S/P^2).trans he
    calc _ ≤ C*S/P^2*K := h₁
      _ ≤ C*sampleError ε P S*K₀ := by gcongr
      _ = _ := by ring
  have hv₀ := v.coe_nonneg
  exact ⟨fun q hq hq' => key (fun x => x*normalizedTilt q v x) (10^4*24^3) (by norm_num) hK₀.ge
      (score_test hq hq' (by nlinarith)),
    fun q hq hq' => key (gaussPrim q) (100*6^3) (by norm_num) (by rw [hK₀]; norm_num)
      (prim_test hq hq')⟩

/-- **One row with the tilted weight.** -/
theorem tilt_row (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {c : α → ℝ} {d : β → ℝ} {l n : ℕ} {r ε P S : ℝ} {v : ℝ≥0} {A : Finset α} {B' : Finset β}
    {lo hi : ℤ} {f : ℤ → Finset α → Finset β → Bool},
    PairSample c d A.card l B'.card n r ε P S L B v → 24*(v:ℝ) ≤ 1/32 → RowTests A B' lo hi f →
    ∀ q, 1 ≤ q → q ≤ 24 →
    rowMean A B' lo hi f c d P (fun i x => (i:ℝ)*normalizedTilt q v x) -
        C*(P*sampleError ε P S)*(1+meanSquare A B' lo hi f c d P) ≤
      𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B'.card,
        trialConditionalCutoff lo hi f (fun i => partnerAverage l n c d P X U (fun y =>
          P*(contrastWeight (1/(r-1)) q v (trialPartScore c d P X U-y)*
            ((i:ℝ)/P-trialPartScore c d P X U)))) X U := by
  obtain ⟨C₁,hC₁,htr⟩ := partner_transfer L B hL hB
  obtain ⟨C₂,hC₂,hodd⟩ := odd_terms L B hL hB
  refine ⟨200*25^3*C₁+C₂,by positivity,?_⟩
  intro α β _ _ _ _ c d l n r ε P S v A B' lo hi f hs hv ht q hq hq'
  obtain ⟨hP,hS,hSP⟩ := hs.sizes
  have hr := hs.rows
  have hP₀ : 0 < P := by linarith
  have he : 0 < sampleError ε P S := by have := hs.err.1; unfold sampleError; positivity
  have hv₀ := v.coe_nonneg
  have hqv : q*(v:ℝ) ≤ 1/32 := by nlinarith
  have ha : (0:ℝ) ≤ 1/(r-1) ∧ 1/(r-1) ≤ 1/12 := by
    refine ⟨by have : 0 < r-1 := by linarith
               positivity,?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  set a := 1/(r-1)
  have hj (x : ℝ) : Jet (200*25^3) (fun _ => 1) (fun y => contrastWeight a q v (x-y)) := by
    have h := (contrast_jet ha.1 ha.2 hq hq' hqv).affine (-1) x le_rfl (by norm_num)
    have e : (fun y => contrastWeight a q v (-1*y+x)) = fun y => contrastWeight a q v (x-y) := by
      funext y; congr 1; ring
    rw [e] at h
    refine h.mono fun y => ?_
    have h₃ : Real.exp (-(q*(-1*y+x)^2/5)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_nonneg (by linarith : 0 ≤ q) (sq_nonneg (-1*y+x)); linarith
    linarith
  have h₁ := (htr hs (200*25^3) (by norm_num) (fun x y => contrastWeight a q v (x-y)) hj).1
  set ω := 200*25^3*C₁*sampleError ε P S with hω
  have hω₀ : 0 < ω := by positivity
  have hB₀ := (pairDenominator_bounds ha.1 ha.2 (by linarith : 0 ≤ q) hqv).1
  let E (X : Finset α) (U : Finset β) := partnerAverage l n c d P X U
    (fun y => contrastWeight a q v (trialPartScore c d P X U-y))-
      partnerMean (partnerScale a v) a (trialPartScore c d P X U)
        (fun y => contrastWeight a q v (trialPartScore c d P X U-y))
  have h₂ := row_compare (c := c) (d := d) (P := P) ht.low ht.high ht.fits ht.test
    (Φ := fun i x => (i:ℝ)*normalizedTilt q v x+(-P*(x*normalizedTilt q v x)+
      (-(P*ω/2))*((i:ℝ)/P-x)^2)) (E := fun X U => P/(2*ω)*(E X U)^2)
    (Ψ := fun i X U => partnerAverage l n c d P X U (fun y =>
          P*(contrastWeight a q v (trialPartScore c d P X U-y)*
            ((i:ℝ)/P-trialPartScore c d P X U)))) (by
      intro i X U _ _
      set x := trialPartScore c d P X U
      have e₁ : (fun y => P*(contrastWeight a q v (x-y)*((i:ℝ)/P-x))) =
          fun y => (P*((i:ℝ)/P-x))*contrastWeight a q v (x-y) := by funext y; ring
      rw [e₁,average_mul]
      have e₂ : partnerAverage l n c d P X U (fun y => contrastWeight a q v (x-y)) =
          normalizedTilt q v x+E X U := by
        rw [← partner_contrast ha.1 ha.2 (by linarith) (by linarith) x]
        change _ = _+(_-_); ring
      rw [e₂]
      have h₃ := mul_le_mul_of_nonneg_left (young (x := (i:ℝ)/P-x) (y := E X U) hω₀) hP₀.le
      have e₃ : P*((i:ℝ)/P-x)*(normalizedTilt q v x+E X U) =
          i*normalizedTilt q v x-P*(x*normalizedTilt q v x)+P*(((i:ℝ)/P-x)*E X U) := by
        field_simp
      have e₄ : P*(-(ω/2*((i:ℝ)/P-x)^2)-1/(2*ω)*(E X U)^2) =
          -(P*ω/2)*((i:ℝ)/P-x)^2-P/(2*ω)*(E X U)^2 := by ring
      rw [e₄] at h₃
      rw [e₃]
      linarith)
  refine le_trans ?_ h₂
  rw [row_add,row_add,row_mul,row_mul,row_score]
  simp only [← mul_expect]
  have h₃ := (abs_le.mp ((hodd hs hv).1 q hq hq')).2
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ P/(2*ω))
  have h₅ : P/(2*ω)*ω^2 = P*ω/2 := by field_simp
  have h₆ := mul_le_mul_of_nonneg_left h₃ hP₀.le
  have hm : 0 ≤ meanSquare A B' lo hi f c d P := by
    have h₇ := row_mono (c := c) (d := d) (P := P) ht.low ht.high ht.fits ht.test
      (Φ := fun _ _ => 0*1) (Ψ := fun i x => ((i:ℝ)/P-x)^2) fun i x => by rw [zero_mul]; positivity
    rw [row_mul,zero_mul] at h₇; exact h₇
  change _ ≤ _+(-P*_+-(P*ω/2)*meanSquare A B' lo hi f c d P)-_
  rw [h₅] at h₄
  have h₇ : 0 ≤ P*ω/2*(1+meanSquare A B' lo hi f c d P) := by positivity
  have h₈ : 0 ≤ P*(C₂*sampleError ε P S)*meanSquare A B' lo hi f c d P := by positivity
  have h₉ : (200*25^3*C₁+C₂)*(P*sampleError ε P S)*(1+meanSquare A B' lo hi f c d P) =
      2*(P*ω/2*(1+meanSquare A B' lo hi f c d P))+P*(C₂*sampleError ε P S)+
        P*(C₂*sampleError ε P S)*meanSquare A B' lo hi f c d P := by rw [hω]; ring
  rw [h₉]
  linarith

end WindowMean
