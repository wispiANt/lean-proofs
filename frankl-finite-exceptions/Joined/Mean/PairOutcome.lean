module

public import Joined.CompactContrastUniformAllowed
public import Joined.Mean.ContrastFacts
public import Joined.Mean.PairMain

@[expose] public section

/-! The primitive of a pair for one outcome of the design, for the tilted weight and for the
compensated weight, with an allowed weight that has uniform constants. -/

open Finset Window Window.Pairs WindowLong MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace WindowMean

/-- One pair with its sampling and test facts. -/
structure PairFacts {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (lo hi : ℤ) (f g : ℤ → Finset α → Finset β → Bool)
    (c : α → ℝ) (d : β → ℝ) (r ε P S L J : ℝ) (v : ℝ≥0) : Prop where
  inner : Disjoint A C
  outer : Disjoint B D
  sample : PairSample c d A.card C.card B.card D.card r ε P S L J v
  first : RowTests A B lo hi f
  second : RowTests C D lo hi g

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {A C : Finset α} {B D : Finset β} {lo hi : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
  {c : α → ℝ} {d : β → ℝ} {P : ℝ}

theorem pair_mul (k : ℝ) (Φ : ℤ → ℤ → ℝ → ℝ → ℝ) :
    pairMean A C B D lo hi f g c d P (fun i j x y => k*Φ i j x y) =
      k*pairMean A C B D lo hi f g c d P Φ := by
  unfold pairMean; simp only [cutoff_const_mul,mul_expect]

/-- A sum of two terms, each with one cutoff. -/
theorem pair_split (hac : Disjoint A C) (hbd : Disjoint B D) (Ψ : ℤ → ℝ → ℝ → ℝ) :
    pairMean A C B D lo hi f g c d P (fun i j x y => Ψ i x y+Ψ j y x) =
      (𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        trialConditionalCutoff lo hi f (fun i => partnerAverage C.card D.card c d P X U
          (Ψ i (trialPartScore c d P X U))) X U)+
      𝔼 X ∈ (univ : Finset α).powersetCard C.card, 𝔼 U ∈ (univ : Finset β).powersetCard D.card,
        trialConditionalCutoff lo hi g (fun j => partnerAverage A.card B.card c d P X U
          (Ψ j (trialPartScore c d P X U))) X U := by
  rw [← pair_first (g := g),← pair_second (f := f) hac hbd,← pair_add]
end

/-- **33.2 for the tilted weight** at one outcome. -/
theorem tilt_pair (L J : ℝ) (hL : 0 ≤ L) (hJ : 0 ≤ J) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A C : Finset α} {B D : Finset β} {lo hi : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
    {c : α → ℝ} {d : β → ℝ} {r ε P S : ℝ} {v : ℝ≥0},
    PairFacts A C B D lo hi f g c d r ε P S L J v → 24*(v:ℝ) ≤ 1/32 → ∀ q, 1 ≤ q → q ≤ 24 →
    rowMean A B lo hi f c d P (fun i x => (i:ℝ)*normalizedTilt q v x)+
      rowMean C D lo hi g c d P (fun i x => (i:ℝ)*normalizedTilt q v x)-
        C₀*(P*sampleError ε P S)*(2+(meanSquare A B lo hi f c d P+meanSquare C D lo hi g c d P)) ≤
      trialCentralPrimitive A C B D lo hi f g c d P
        (fun t w => contrastWeight (1/(r-1)) q v t*w) := by
  obtain ⟨C₀,hC₀,h⟩ := tilt_row L J hL hJ
  refine ⟨C₀,hC₀,?_⟩
  intro α β _ _ _ _ A C B D lo hi f g c d r ε P S v hp hv q hq hq'
  have h₁ := h hp.sample hv hp.first q hq hq'
  have h₂ := h hp.sample.swap hv hp.second q hq hq'
  rw [pair_base]
  have e : (fun (i j : ℤ) (x y : ℝ) => P*(contrastWeight (1/(r-1)) q v (x-y)*(((i+j:ℤ):ℝ)/P-x-y))) =
      fun (i j : ℤ) (x y : ℝ) => P*(contrastWeight (1/(r-1)) q v (x-y)*((i:ℝ)/P-x))+
        P*(contrastWeight (1/(r-1)) q v (y-x)*((j:ℝ)/P-y)) := by
    funext i j x y
    have : contrastWeight (1/(r-1)) q v (y-x) = contrastWeight (1/(r-1)) q v (x-y) := by
      unfold contrastWeight; rw [show (y-x)^2 = (x-y)^2 by ring]
    rw [this]; push_cast; ring
  rw [e,pair_split hp.inner hp.outer
    (fun i x y => P*(contrastWeight (1/(r-1)) q v (x-y)*((i:ℝ)/P-x)))]
  linarith

/-- **33.2 for the compensated weight** at one outcome, without the gain. `κ` is absolute. -/
theorem main_pair : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∀ L J : ℝ, 0 ≤ L → 0 ≤ J →
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ v₀ C₀ K₄ M : ℝ, 0 < v₀ ∧ 0 < C₀ ∧ 0 ≤ K₄ ∧
    ∃ F : ℝ → ℝ → ℝ≥0 → ℝ → ℝ → ℝ,
    (∀ (a q : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/2 → 1 ≤ q → q ≤ 6 → (v:ℝ) ≤ v₀ →
      AllowedWeight (F a q v) ((contrastVariance a v).toNNReal) M (1/10)) ∧
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A C : Finset α} {B D : Finset β} {lo hi : ℤ} {f g : ℤ → Finset α → Finset β → Bool}
    {c : α → ℝ} {d : β → ℝ} {r ε P S : ℝ} {v : ℝ≥0},
    PairFacts A C B D lo hi f g c d r ε P S L J v → (v:ℝ) ≤ v₀ → ∀ q, 1 ≤ q → q ≤ 6 →
    rowMean A B lo hi f c d P (rowTarget q κ δ K₄ P v)+rowMean C D lo hi g c d P (rowTarget q κ δ K₄ P v)-
        C₀*(P*sampleError ε P S)*(2+(meanSquare A B lo hi f c d P+meanSquare C D lo hi g c d P)) ≤
      (1-κ)*trialCentralPrimitive A C B D lo hi f g c d P (F (1/(r-1)) q v) := by
  obtain ⟨κ₀,hκ₀,hch⟩ := kappa_choice (C := 4) (c' := 7/16) (C' := 22) (c₀ := 1) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨θ,D₀,hD₀,hθ,h1,h0,hj₁,hj₂⟩ := exists_profile
  have hκ : 0 < min κ₀ (1/4) := by positivity
  have hκ' : min κ₀ (1/4) ≤ 1/4 := min_le_right _ _
  have hchoice := hch (min κ₀ (1/4)) hκ.le (min_le_left _ _)
  set κ := min κ₀ (1/4)
  refine ⟨κ,hκ,hκ',?_⟩
  intro L J hL hJ δ hδ hδ'
  let bb : ContDiffBump (0:ℝ) := ⟨δ/2,δ,by positivity,by linarith⟩
  let lb : ContDiffBump (0:ℝ) := ⟨δ,2*δ,by positivity,by linarith⟩
  let eb : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have one (u : ContDiffBump (0:ℝ)) {x : ℝ} (hx : |x| ≤ u.rIn) : u x = 1 :=
    u.one_of_mem_closedBall (by simpa using hx)
  have zero (u : ContDiffBump (0:ℝ)) {x : ℝ} (hx : u.rOut ≤ |x|) : u x = 0 :=
    u.zero_of_le_dist (by simpa using hx)
  have mem (u : ContDiffBump (0:ℝ)) (x : ℝ) : 0 ≤ u x ∧ u x ≤ 1 := ⟨u.nonneg,u.le_one⟩
  set K : ℝ := 400*25^3 with hK
  have hK₀ : 0 ≤ K := by rw [hK]; norm_num
  set K₃ := 2*K*Real.exp 6000 with hK₃
  have hK₃₀ : 0 ≤ K₃ := by positivity
  obtain ⟨M,v₁,hM,hv₁,hall⟩ := compact_contrast_weight_allowed_uniform 1 6 κ 32 δ (fun x => 1-lb x) bb eb
    one_pos (by norm_num) hκ.le hκ' (by norm_num) hδ (contDiff_const.sub lb.contDiff) bb.contDiff
    eb.contDiff (fun t => ⟨by linarith [(mem lb t).2],by linarith [(mem lb t).1]⟩) (mem bb) (mem eb)
    (fun t ht => one bb ht) (fun t ht => by rw [one lb ht,sub_self])
    (fun t ht => by rw [zero lb ht,sub_zero]) (fun t ht => zero bb ht.le) (fun w hw => zero eb hw)
  obtain ⟨v₂,C₀,K₄,hv₂,hC₀,hK₄,hrow⟩ := main_row L J hL hJ hD₀ hθ h1 hj₁ hj₂ hκ.le hκ' hchoice hδ hδ'
    hK₀ (by positivity : 0 ≤ 2*K₃+2*K*Real.exp 1700)
  refine ⟨min (min v₁ v₂) (min (1/800) (min (δ^3/(3*(K₃+1))) (δ^2/24))),C₀,K₄,M,by positivity,hC₀,hK₄,
    fun a q v => compensatedWeight (gaussianReal 0 (contrastVariance a v).toNNReal) (mixture a q κ v)
      (fun x => 1-lb x) bb contrastRate eb κ,?_,?_⟩
  · intro a q v ha ha' hq hq' hv
    exact hall q hq hq' a v ha ha' (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))
  intro α β _ _ _ _ A C B D lo hi f g c d r ε P S v hp hv q hq hq'
  have hr := hp.sample.rows
  have hP : 0 < P := by linarith [hp.sample.sizes.1]
  have hv₀ := v.coe_nonneg
  have w₂ : (v:ℝ) ≤ v₂ := hv.trans ((min_le_left _ _).trans (min_le_right _ _))
  have w₃ : (v:ℝ) ≤ 1/800 := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w₄ : (v:ℝ) ≤ δ^3/(3*(K₃+1)) :=
    hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have w₅ : (v:ℝ) ≤ δ^2/24 :=
    hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha : (0:ℝ) ≤ 1/(r-1) ∧ 1/(r-1) ≤ 1/12 := by
    refine ⟨by have : 0 < r-1 := by linarith
               positivity,?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h₁ := hrow hp.sample w₂ hp.first q hq hq'
  have h₂ := hrow hp.sample.swap w₂ hp.second q hq hq'
  set a := 1/(r-1)
  set H := mixture a q κ v
  set V := (contrastVariance a v).toNNReal
  have hV : (V:ℝ) ≤ 3*v := by
    have : 0 ≤ contrastVariance a v := by unfold contrastVariance; have := ha.1; positivity
    rw [Real.coe_toNNReal _ this]
    unfold contrastVariance; nlinarith [ha.2]
  have hHj : Jet K (fun t => Real.exp (-(q*t^2/5))) H :=
    mixture_jet ha.1 ha.2 hq hq' hκ.le hκ' (by linarith)
  have hH₀ (t : ℝ) : 0 ≤ H t := by
    obtain ⟨-,h,-,-⟩ := contrast_mixture_bounds a q κ δ v ha.1 (by linarith [ha.2]) (by linarith) hκ.le
      hκ' (by nlinarith)
    exact (h t).2.1
  have hH (t : ℝ) : 0 ≤ H t ∧ H t ≤ K*Real.exp (-(q*t^2/5)) :=
    ⟨hH₀ t,(le_abs_self _).trans (hHj.bound t)⟩
  have he₁ (s : ℝ) (hs : |s| ≤ 1) : eb s = 1 := one eb hs
  have he₀ (s : ℝ) (hs : 2 ≤ |s|) : eb s = 0 := zero eb hs
  have hprim (t : ℝ) := contrastPrimitive_facts (mem eb) eb.continuous he₁ he₀ t
  obtain ⟨c₁,c₂⟩ := compensation (ε := δ) (l := fun x => 1-lb x) (mem eb) eb.continuous he₁ he₀ hδ hq
    hK₀ hH (fun t => ⟨by linarith [(mem lb t).2],by linarith [(mem lb t).1]⟩)
    (fun t ht => by rw [one lb ht,sub_self]) V (by
      rw [← hK₃,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      calc K₃*(V:ℝ) ≤ (K₃+1)*(3*(δ^3/(3*(K₃+1)))) := by gcongr; linarith; linarith
        _ = δ*δ^2 := by field_simp)
  have hmass := bump_mass (mem bb) bb.continuous hδ (fun t ht => one bb ht) V (by linarith)
  set m := ∫ t, bb t ∂gaussianReal 0 V
  have hm : 0 < m := by linarith
  have hpt := pair_pointwise (g := fun t => bb t/m) (M := fun w => ∫ t, rawPart (fun x => 1-lb x) H eb t w
      ∂gaussianReal 0 V) (l := fun x => 1-lb x) (χ := contrastPrimitive contrastRate eb) hq hq' hδ hδ' hθ h0
    hK₀ hH (fun t => by
      change contrastWeight a q v (-t)-κ*contrastWeight a (4*q) v (-t) =
        contrastWeight a q v t-κ*contrastWeight a (4*q) v t
      unfold contrastWeight; rw [neg_sq])
    (fun t => by linarith [(mem lb t).2]) (fun t ht => by rw [zero lb ht,sub_zero])
    (fun t => ⟨div_nonneg (mem bb t).1 hm.le,by
      rw [div_le_iff₀ hm]; linarith [(mem bb t).2]⟩)
    (fun t ht => by rw [zero bb ht.le,zero_div]) (fun t w => (hprim t).1 w) (fun t w hw => (hprim t).2.1 w hw)
    hδ.le hK₃₀ (fun w hw => c₂ w (by linarith)) c₁
  have h₃ := pair_mono (c := c) (d := d) (P := P) hp.first.low hp.first.high hp.first.fits hp.first.test
    hp.second.fits hp.second.test
    (Φ := fun i j x y => P*(H (x-y)*((i:ℝ)/P-x)+rowTake θ H q δ K δ (2*K₃+2*K*Real.exp 1700) x ((i:ℝ)/P-x) y)+
      P*(H (y-x)*((j:ℝ)/P-y)+rowTake θ H q δ K δ (2*K₃+2*K*Real.exp 1700) y ((j:ℝ)/P-y) x))
    (Ψ := fun i j x y => (1-κ)*(P*compensatedWeight (gaussianReal 0 V) H (fun x => 1-lb x) bb contrastRate
      eb κ (x-y) (((i+j:ℤ):ℝ)/P-x-y))) (by
      intro i j x y
      have h₄ := hpt x y ((i:ℝ)/P-x) ((j:ℝ)/P-y)
      have h₅ : H (y-x) = H (x-y) := by
        change contrastWeight a q v (y-x)-κ*contrastWeight a (4*q) v (y-x) =
          contrastWeight a q v (x-y)-κ*contrastWeight a (4*q) v (x-y)
        unfold contrastWeight; rw [show (y-x)^2 = (x-y)^2 by ring]
      have h₆ : ((i+j:ℤ):ℝ)/P-x-y = ((i:ℝ)/P-x)+((j:ℝ)/P-y) := by push_cast; ring
      have h₇ : 1-κ ≠ 0 := by linarith
      rw [h₆,h₅]
      have h₈ : (1-κ)*(P*compensatedWeight (gaussianReal 0 V) H (fun x => 1-lb x) bb contrastRate
          eb κ (x-y) (((i:ℝ)/P-x)+((j:ℝ)/P-y))) = P*(H (x-y)*(((i:ℝ)/P-x)+((j:ℝ)/P-y))+
          ((1-lb (x-y))*H (x-y)*contrastPrimitive contrastRate eb (x-y) (((i:ℝ)/P-x)+((j:ℝ)/P-y))-
            bb (x-y)/m*∫ t, rawPart (fun x => 1-lb x) H eb t (((i:ℝ)/P-x)+((j:ℝ)/P-y))
              ∂gaussianReal 0 V)) := by
        have h₉ (u : ℝ) : (1-κ)*(P*(u/(1-κ))) = P*u := by field_simp
        exact h₉ _
      rw [h₈,← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hP.le
      linarith)
  rw [pair_split hp.inner hp.outer (fun i x y => P*(H (x-y)*((i:ℝ)/P-x)+
    rowTake θ H q δ K δ (2*K₃+2*K*Real.exp 1700) x ((i:ℝ)/P-x) y)),pair_mul,← pair_base] at h₃
  linarith

end WindowMean
