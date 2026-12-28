module

public import Joined.WindowMerge.StartConditionalMeasure
public import Joined.WindowPair.TrialStep

@[expose] public section

/-! One cell of the mesh in the claim of 17.1, with the private variables. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable
attribute [local irreducible] pathAt pathMid readA readB markLaw

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {T U : Type*}

/-- `φ` is a bounded function of the count, the private variable of `A` and the row `A` at the
times in `I`. -/
def Sees (P : Measure (Trial d k N l)) (I : Set ℝ) (φ : Trial d k N l → ℝ) : Prop :=
  ∃ F : Fin (⌊l+l⌋₊+1) → ℝ × (I → Finset (Fin N)) → ℝ, (∀ n, Measurable (F n)) ∧
    (∃ D : ℝ, ∀ n y, |F n y| ≤ D) ∧
      ∀ᵐ ω ∂P, φ ω = F ω.1.1.1 (ω.2.1,pathA (fun t : I => (t:ℝ)) ω.1)

/-- `G s` is one bounded function of the count, the private variable of `B` and the relative path
of `B` started at `s`. -/
def Relative (P : Measure (Trial d k N l)) (R : ℝ) (G : ℝ → Trial d k N l → ℝ) : Prop :=
  ∃ F : Fin (⌊l+l⌋₊+1) → ℝ × (Set.Icc (-R) R → Finset (Fin N)) → ℝ, (∀ n, Measurable (F n)) ∧
    (∃ D : ℝ, ∀ n y, |F n y| ≤ D) ∧ ∀ s ∈ Set.Icc (-R) R,
      ∀ᵐ ω ∂P, G s ω = F ω.1.1.1 (ω.2.2,pathB (fun t : Set.Icc (-R) R => (t:ℝ)) s ω.1)

section Closure
variable {P : Measure (Trial d k N l)} {I : Set ℝ} {φ ψ : Trial d k N l → ℝ}

theorem Sees.congr (h : Sees P I φ) (e : ψ =ᵐ[P] φ) : Sees P I ψ := by
  obtain ⟨F,h₁,h₂,h₃⟩ := h
  exact ⟨F,h₁,h₂,by filter_upwards [h₃,e] with ω a b; rw [b,a]⟩

theorem Sees.const (c : ℝ) : Sees P I fun _ => c :=
  ⟨fun _ _ => c,fun _ => measurable_const,⟨|c|,fun _ _ => le_rfl⟩,Filter.Eventually.of_forall fun _ => rfl⟩

theorem Sees.mul (h : Sees P I φ) (h' : Sees P I ψ) : Sees P I fun ω => φ ω*ψ ω := by
  obtain ⟨F,h₁,⟨D,h₂⟩,h₃⟩ := h
  obtain ⟨F',h₁',⟨D',h₂'⟩,h₃'⟩ := h'
  exact ⟨fun n y => F n y*F' n y,fun n => (h₁ n).mul (h₁' n),
    ⟨D*D',fun n y => by
      rw [abs_mul]
      exact mul_le_mul (h₂ n y) (h₂' n y) (abs_nonneg _) ((abs_nonneg _).trans (h₂ n y))⟩,
    by filter_upwards [h₃,h₃'] with ω a b; rw [a,b]⟩

theorem Sees.sub (h : Sees P I φ) (h' : Sees P I ψ) : Sees P I fun ω => φ ω-ψ ω := by
  obtain ⟨F,h₁,⟨D,h₂⟩,h₃⟩ := h
  obtain ⟨F',h₁',⟨D',h₂'⟩,h₃'⟩ := h'
  exact ⟨fun n y => F n y-F' n y,fun n => (h₁ n).sub (h₁' n),
    ⟨D+D',fun n y => (abs_sub _ _).trans (add_le_add (h₂ n y) (h₂' n y))⟩,
    by filter_upwards [h₃,h₃'] with ω a b; rw [a,b]⟩
end Closure

/-- The mean over the private variables is taken last. -/
theorem trial_swap (h : PairWindow d k N v κ τ l R u) {F : Trial d k N l → ℝ}
    (hF : Measurable F) {D : ℝ} (hD : ∀ ω, |F ω| ≤ D) :
    (∫ ω, F ω ∂trialLaw d k v κ l u) =
      ∫ θ, ∫ x, F (x,θ) ∂continuousResetMergeLaw v κ l u ∂coinLaw.prod coinLaw := by
  have := h.probState
  have := h.prob
  exact integral_prod_symm F (integrable_of_abs_le (μ := trialLaw d k v κ l u) hF hD)

theorem seen_measurable {V : Type*} [MeasurableSpace V] {F : Fin (⌊l+l⌋₊+1) → ℝ × V → ℝ}
    (hF : ∀ n, Measurable (F n)) {p : PState d k N l → V} (hp : Measurable p)
    {c : ℝ × ℝ → ℝ} (hc : Measurable c) :
    Measurable fun ω : Trial d k N l => F ω.1.1.1 (c ω.2,p ω.1) :=
  sigma_prod_measurable fun r => (hF r.1).comp ((hc.comp measurable_snd).prodMk
    ((hp.comp (measurable_sigma_mk_path r)).comp measurable_fst))

theorem coin_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a b c : X → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) {D : ℝ}
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (haD : ∀ x, a x ≤ D) (hbD : ∀ x, b x ≤ D)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |c x| ≤ C*Real.sqrt (a x)*Real.sqrt (b x)) :
    |∫ x, c x ∂μ| ≤ C*Real.sqrt (∫ x, a x ∂μ)*Real.sqrt (∫ x, b x ∂μ) := by
  have m {f : X → ℝ} (hf : Measurable f) (hD : ∀ x, f x ≤ D) :
      MemLp (fun x => Real.sqrt (f x)) 2 μ :=
    MemLp.of_bound hf.sqrt.aestronglyMeasurable (Real.sqrt D) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hD x))
  have hi : Integrable c μ := Integrable.of_bound hc.aestronglyMeasurable
    (C*Real.sqrt D*Real.sqrt D) (Filter.Eventually.of_forall fun x => (h x).trans (by
      have := Real.sqrt_le_sqrt (haD x)
      have := Real.sqrt_le_sqrt (hbD x)
      gcongr))
  have := continuous_start_conditional_average μ _ _ c C hC (m ha haD) (m hb hbD) hi
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _) (Filter.Eventually.of_forall h)
  simpa only [Real.sq_sqrt (ha₀ _),Real.sq_sqrt (hb₀ _)] using this

/-- The law of the relative path does not depend on the start. -/
theorem Relative.mean (h : PairWindow d k N v κ τ l R u) {G : ℝ → Trial d k N l → ℝ}
    (hG : Relative (trialLaw d k v κ l u) R G) {s : ℝ} (hs : s ∈ Set.Icc (-R) R) :
    (∫ ω, G s ω ∂trialLaw d k v κ l u) = ∫ ω, G 0 ω ∂trialLaw d k v κ l u := by
  obtain ⟨F,h₁,⟨D,h₂⟩,h₃⟩ := hG
  have hR := h.R0
  have hu := h.Ru
  have h0 : (0:ℝ) ∈ Set.Icc (-R) R := ⟨by linarith,hR⟩
  haveI : Nonempty (Set.Icc (-R) R) := ⟨⟨0,h0⟩⟩
  have key {lo hi : ℝ} (hl : -R ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ R) :
      (∫ ω, G hi ω ∂trialLaw d k v κ l u) = ∫ ω, G lo ω ∂trialLaw d k v κ l u := by
    rw [integral_congr_ae (h₃ hi ⟨by linarith,hh⟩),integral_congr_ae (h₃ lo ⟨hl,by linarith⟩),
      trial_swap h (seen_measurable h₁ (pathB_measurable _ hi) measurable_snd) fun ω => h₂ _ _,
      trial_swap h (seen_measurable h₁ (pathB_measurable _ lo) measurable_snd) fun ω => h₂ _ _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    exact state_marginal h (fun t : Set.Icc (-R) R => (t:ℝ)) (by linarith) hlh
      (by linarith) (fun t => by have := t.2.1; linarith) (fun t => by have := t.2.2; linarith)
      (γ := fun n y => F n (θ.2,y)) (fun n => (h₁ n).comp measurable_prodMk_left) fun n y => h₂ _ _
  rcases le_total 0 s with h'|h'
  · exact key (by linarith) h' hs.2
  · exact (key hs.1 h' hR).symm

theorem Relative.sq {P : Measure (Trial d k N l)} {G : ℝ → Trial d k N l → ℝ}
    (hG : Relative P R G) : Relative P R fun s ω => G s ω^2 := by
  obtain ⟨F,h₁,⟨D,h₂⟩,h₃⟩ := hG
  exact ⟨fun n y => F n y^2,fun n => (h₁ n).pow_const 2,⟨D*D,fun n y => abs_sq_le (h₂ n y)⟩,
    fun s hs => by filter_upwards [h₃ s hs] with ω a; rw [a]⟩

theorem coin_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b₁ b₀ : X × Y → ℝ}
    (ma : Measurable a) (m₁ : Measurable b₁) (m₀ : Measurable b₀) {D : ℝ} (ha : ∀ ω, |a ω| ≤ D)
    (h₁ : ∀ ω, |b₁ ω| ≤ D) (h₀ : ∀ ω, |b₀ ω| ≤ D) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ θ, |(∫ x, a (x,θ)*b₁ (x,θ) ∂μ)-∫ x, a (x,θ)*b₀ (x,θ) ∂μ| ≤
      C*Real.sqrt (∫ x, a (x,θ)^2 ∂μ)*Real.sqrt (∫ x, b₀ (x,θ)^2 ∂μ)) :
    |(∫ ω, a ω*b₁ ω ∂μ.prod ν)-∫ ω, a ω*b₀ ω ∂μ.prod ν| ≤
      C*Real.sqrt (∫ ω, a ω^2 ∂μ.prod ν)*Real.sqrt (∫ ω, b₀ ω^2 ∂μ.prod ν) := by
  have ms {f : X × Y → ℝ} (hf : Measurable f) : Measurable fun θ => ∫ x, f (x,θ) ∂μ :=
    hf.stronglyMeasurable.integral_prod_left'.measurable
  have sw {f : X × Y → ℝ} (hf : Measurable f) {E : ℝ} (hE : ∀ ω, |f ω| ≤ E) :
      (∫ ω, f ω ∂μ.prod ν) = ∫ θ, ∫ x, f (x,θ) ∂μ ∂ν :=
    integral_prod_symm f (integrable_of_abs_le hf hE)
  have mi {f : X × Y → ℝ} (hf : Measurable f) {E : ℝ} (hE : ∀ ω, |f ω| ≤ E) :
      Integrable (fun θ => ∫ x, f (x,θ) ∂μ) ν :=
    integrable_of_abs_le (ms hf) fun θ => mean_le_of_abs fun x => hE (x,θ)
  have hD {f : X × Y → ℝ} (hf : ∀ ω, |f ω| ≤ D) (θ : Y) : ∫ x, f (x,θ)^2 ∂μ ≤ D*D :=
    (le_abs_self _).trans (mean_le_of_abs fun x => abs_sq_le (hf (x,θ)))
  have m₁' : Measurable fun ω => a ω*b₁ ω := ma.mul m₁
  have m₀' : Measurable fun ω => a ω*b₀ ω := ma.mul m₀
  have d₁ (ω) : |a ω*b₁ ω| ≤ D*D := abs_mul_le_mul (ha ω) (h₁ ω)
  have d₀ (ω) : |a ω*b₀ ω| ≤ D*D := abs_mul_le_mul (ha ω) (h₀ ω)
  rw [sw m₁' d₁,sw m₀' d₀,sw (ma.pow_const 2) fun ω => abs_sq_le (ha ω),
    sw (m₀.pow_const 2) fun ω => abs_sq_le (h₀ ω),← integral_sub (mi m₁' d₁) (mi m₀' d₀)]
  exact coin_cauchy (ms (ma.pow_const 2)) (ms (m₀.pow_const 2)) ((ms m₁').sub (ms m₀'))
    (fun θ => integral_nonneg fun _ => sq_nonneg _)
    (fun θ => integral_nonneg fun _ => sq_nonneg _) (hD ha) (hD h₀) hC hs

theorem read_step (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096) {I : Set ℝ}
    {lo hi : ℝ} (hl : -R ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ R) (hI : I ⊆ Set.Icc (-R) R)
    [Nonempty I] [Nonempty (Set.Icc (-R) R)] (side : Bool)
    (hside : if side then ∀ t : I, (t:ℝ) ≤ lo else ∀ t : I, hi ≤ (t:ℝ))
    {F : Fin (⌊l+l⌋₊+1) → ℝ × (I → Finset (Fin N)) → ℝ}
    {F' : Fin (⌊l+l⌋₊+1) → ℝ × (Set.Icc (-R) R → Finset (Fin N)) → ℝ}
    (h₁ : ∀ n, Measurable (F n)) (h₁' : ∀ n, Measurable (F' n)) {D : ℝ}
    (h₂ : ∀ n y, |F n y| ≤ D) (h₂' : ∀ n y, |F' n y| ≤ D) :
    |(∫ ω, F ω.1.1.1 (ω.2.1,pathA (fun t : I => (t:ℝ)) ω.1)*
        F' ω.1.1.1 (ω.2.2,pathB (fun t : Set.Icc (-R) R => (t:ℝ)) hi ω.1) ∂trialLaw d k v κ l u)-
      ∫ ω, F ω.1.1.1 (ω.2.1,pathA (fun t : I => (t:ℝ)) ω.1)*
        F' ω.1.1.1 (ω.2.2,pathB (fun t : Set.Icc (-R) R => (t:ℝ)) lo ω.1) ∂trialLaw d k v κ l u| ≤
      stepRate κ τ lo hi*
        Real.sqrt (∫ ω, F ω.1.1.1 (ω.2.1,pathA (fun t : I => (t:ℝ)) ω.1)^2 ∂trialLaw d k v κ l u)*
        Real.sqrt (∫ ω, F' ω.1.1.1 (ω.2.2,pathB (fun t : Set.Icc (-R) R => (t:ℝ)) lo ω.1)^2
          ∂trialLaw d k v κ l u) := by
  have hR := h.R0
  have hu := h.Ru
  have hc : 0 ≤ stepRate κ τ lo hi := by
    have := h.κ0; have := h.τ0; have : 0 ≤ hi-lo := by linarith
    unfold stepRate; positivity
  have := h.probState
  unfold trialLaw
  refine coin_step (seen_measurable h₁ (pathA_measurable _) measurable_fst)
    (seen_measurable h₁' (pathB_measurable _ hi) measurable_snd)
    (seen_measurable h₁' (pathB_measurable _ lo) measurable_snd) (fun ω => h₂ _ _)
    (fun ω => h₂' _ _) (fun ω => h₂' _ _) hc fun θ => ?_
  exact state_step h hs (fun t : I => (t:ℝ)) (fun t : Set.Icc (-R) R => (t:ℝ)) (by linarith) hlh
    (by linarith) (fun t => (abs_le.mpr (hI t.2)).trans (by linarith))
    (fun t => by have := t.2.1; linarith) (fun t => by have := t.2.2; linarith) side hside
    (φ := fun n y => F n (θ.1,y)) (γ := fun n y => F' n (θ.2,y))
    (fun n => (h₁ n).comp measurable_prodMk_left) (fun n => (h₁' n).comp measurable_prodMk_left)
    (fun n y => h₂ _ _) fun n y => h₂' _ _

/-- 13.4 for a trial: the start of `B` moves from `lo` to `hi`, against a function of `A` that
sees only times on one side of the cell. -/
theorem cell (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096) {I : Set ℝ} {lo hi : ℝ}
    (hl : -R ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ R) (hI : I ⊆ Set.Icc (-R) R) (hI₀ : I.Nonempty)
    (hside : (∀ t ∈ I, t ≤ lo) ∨ ∀ t ∈ I, hi ≤ t) {φ : Trial d k N l → ℝ}
    (hφ : Sees (trialLaw d k v κ l u) I φ) {G : ℝ → Trial d k N l → ℝ}
    (hG : Relative (trialLaw d k v κ l u) R G) :
    |(∫ ω, φ ω*G hi ω ∂trialLaw d k v κ l u)-∫ ω, φ ω*G lo ω ∂trialLaw d k v κ l u| ≤
      stepRate κ τ lo hi*Real.sqrt (∫ ω, φ ω^2 ∂trialLaw d k v κ l u)*
        Real.sqrt (∫ ω, G 0 ω^2 ∂trialLaw d k v κ l u) := by
  rw [← hG.sq.mean h (s := lo) ⟨hl,by linarith⟩]
  obtain ⟨F,h₁,⟨D,h₂⟩,h₃⟩ := hφ
  obtain ⟨F',h₁',⟨D',h₂'⟩,h₃'⟩ := hG
  have hR := h.R0
  have hu := h.Ru
  haveI : Nonempty (Set.Icc (-R) R) := ⟨⟨0,by linarith,hR⟩⟩
  haveI : Nonempty I := hI₀.to_subtype
  have hhi : hi ∈ Set.Icc (-R) R := ⟨by linarith,hh⟩
  have hlo : lo ∈ Set.Icc (-R) R := ⟨hl,by linarith⟩
  obtain ⟨side,hs'⟩ : ∃ s : Bool, if s then ∀ t : I, (t:ℝ) ≤ lo else ∀ t : I, hi ≤ (t:ℝ) :=
    hside.elim (fun h => ⟨true,fun t => h t t.2⟩) fun h => ⟨false,fun t => h t t.2⟩
  have := read_step h hs hl hlh hh hI side hs' h₁ h₁'
    (fun n y => (h₂ n y).trans (le_max_left D D')) fun n y => (h₂' n y).trans (le_max_right D D')
  refine Eq.trans_le ?_ (this.trans_eq ?_)
  · congr 2
    · exact integral_congr_ae (by filter_upwards [h₃,h₃' hi hhi] with ω x y; rw [x,y])
    · exact integral_congr_ae (by filter_upwards [h₃,h₃' lo hlo] with ω x y; rw [x,y])
  · congr 2
    · congr 1
      exact integral_congr_ae (by filter_upwards [h₃] with ω x; rw [x])
    · exact integral_congr_ae (by filter_upwards [h₃' lo hlo] with ω x; rw [x])

end WindowPair
