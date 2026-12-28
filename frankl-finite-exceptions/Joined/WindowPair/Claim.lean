module

public import Joined.WindowPair.Sides

@[expose] public section

/-! The claim of 17.1 for general multipliers: a mean of `ψ(G^T-G⁰)` over the mesh. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology ENNReal

attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ}

theorem seen_bound (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096) {I : Set ℝ} {a b : ℝ}
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) (hI : I ⊆ Set.Icc (-R) R) (hI₀ : I.Nonempty)
    (hside : (∀ t ∈ I, t ≤ a) ∨ ∀ t ∈ I, b ≤ t) {φ : Trial d k N l → ℝ} (mφ : Measurable φ)
    {B : ℝ} (bφ : ∀ ω, |φ ω| ≤ B) (hφ : Sees (trialLaw d k v κ l u) I φ)
    {G : ℝ → Trial d k N l → ℝ} (mG : ∀ s, Measurable (G s)) {D : ℝ} (bG : ∀ s ω, |G s ω| ≤ D)
    (hG : Relative (trialLaw d k v κ l u) R G) {q : ℝ} (hq : 0 ≤ q)
    (hn : ∫ ω, φ ω^2 ∂trialLaw d k v κ l u ≤ q^2) :
    |∫ ω, φ ω*(G b ω-G a ω) ∂trialLaw d k v κ l u| ≤
      80*κ*τ*(b-a)*q*Real.sqrt (∫ ω, G 0 ω^2 ∂trialLaw d k v κ l u) := by
  have := h.prob
  have iG (s : ℝ) : Integrable (fun ω => φ ω*G s ω) (trialLaw d k v κ l u) :=
    integrable_of_abs_le (B := B*D) (mφ.mul (mG s)) fun ω => by
      change |φ ω*G s ω| ≤ _; rw [abs_mul]
      exact mul_le_mul (bφ ω) (bG s ω) (abs_nonneg _) ((abs_nonneg _).trans (bφ ω))
  have e : (∫ ω, φ ω*(G b ω-G a ω) ∂trialLaw d k v κ l u) =
      (∫ ω, φ ω*G b ω ∂trialLaw d k v κ l u)-∫ ω, φ ω*G a ω ∂trialLaw d k v κ l u := by
    rw [← integral_sub (iG b) (iG a)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [e]
  refine (cell h hs ha hab hb hI hI₀ hside hφ hG).trans ?_
  have h₁ : Real.sqrt (∫ ω, φ ω^2 ∂trialLaw d k v κ l u) ≤ q := Real.sqrt_le_iff.mpr ⟨hq,hn⟩
  have h₂ : 0 ≤ 80*κ*τ*(b-a) := mul_nonneg (by have := h.κ0; have := h.τ0; positivity)
    (by linarith)
  change 80*κ*τ*(b-a)*_*_ ≤ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h₂) (Real.sqrt_nonneg _)

variable {T : Trial d k N l → ℝ} {G : ℝ → Trial d k N l → ℝ} {D : ℝ}

theorem ite_mul_eq (p : Prop) [Decidable p] (x y : ℝ) :
    x*(if p then y else 0) = x*(if p then 1 else 0)*y := by split_ifs <;> ring

theorem integral_neg_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (e : ∀ ω, F ω = -(f₁ ω+f₂ ω+f₃ ω)) :
    ∫ ω, F ω ∂μ = -((∫ ω, f₁ ω ∂μ)+(∫ ω, f₂ ω ∂μ)+∫ ω, f₃ ω ∂μ) := by
  have h₁₂ : Integrable (fun ω => f₁ ω+f₂ ω) μ := h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_add h₁₂ h₃,← integral_neg]
  exact integral_congr_ae (Eventually.of_forall e)

theorem ind_le {x B : ℝ} (hx : |x| ≤ B) (p : Prop) [Decidable p] :
    |x*(if p then 1 else 0)| ≤ B := by
  split_ifs
  · rwa [mul_one]
  · rw [mul_zero,abs_zero]; exact (abs_nonneg _).trans hx

/-- The claim on `{T ≥ 0}`. -/
theorem pos_claim (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096)
    (hm : MeshData (trialLaw d k v κ l u) T G R D) (hG : Relative (trialLaw d k v κ l u) R G)
    {ψ : Trial d k N l → ℝ} (mψ : Measurable ψ) {B : ℝ} (bψ : ∀ ω, |ψ ω| ≤ B) {M : ℝ} (hM : 0 ≤ M)
    (hsee : ∀ b, 0 < b → b ≤ R → Sees (trialLaw d k v κ l u) (Set.Icc b R)
      fun ω => ψ ω*(if b ≤ T ω then 1 else 0))
    (hn : ∀ b, 0 < b → b ≤ R →
      ∫ ω, (ψ ω*(if b ≤ T ω then 1 else 0))^2 ∂trialLaw d k v κ l u ≤ (M/(1+b)^2)^2) :
    |∫ ω, ψ ω*(if 0 ≤ T ω then G (T ω) ω-G 0 ω else 0) ∂trialLaw d k v κ l u| ≤
      80*κ*τ*M*Real.sqrt (∫ ω, G 0 ω^2 ∂trialLaw d k v κ l u) := by
  have := h.prob
  have hκ := h.κ0; have hτ := h.τ0; have hR := hm.R0
  refine hm.pos_bound mψ bψ (by positivity) fun a b ha hab hb => ?_
  have hb₀ : 0 < b := by linarith
  rw [integral_congr_ae (Eventually.of_forall fun ω => ite_mul_eq (b ≤ T ω) (ψ ω) (G b ω-G a ω))]
  refine (seen_bound h hs (I := Set.Icc b R) (by linarith) hab.le hb
    (Set.Icc_subset_Icc (by linarith) le_rfl) ⟨b,le_rfl,hb⟩ (.inr fun t ht => ht.1)
    (mψ.mul (Measurable.ite (measurableSet_le measurable_const hm.mT) measurable_const
      measurable_const)) (fun ω => ind_le (bψ ω) _) (hsee b hb₀ hb) hm.mG hm.bG hG
    (q := M/(1+b)^2) (by positivity) (hn b hb₀ hb)).trans (le_of_eq ?_)
  ring

/-- The claim on `{T < 0}`: `ψ1{T<b}` is a function of `A` before the cell, one of `A` after it
and a remainder on the cell. -/
theorem neg_claim (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096)
    (hm : MeshData (trialLaw d k v κ l u) T G R D) (hG : Relative (trialLaw d k v κ l u) R G)
    {ψ : Trial d k N l → ℝ} (mψ : Measurable ψ) {B : ℝ} (bψ : ∀ ω, |ψ ω| ≤ B) {M : ℝ} (hM : 0 ≤ M)
    {φ φ' : ℝ → ℝ → Trial d k N l → ℝ} (mφ : ∀ a b, Measurable (φ a b))
    (mφ' : ∀ a b, Measurable (φ' a b)) {B' : ℝ → ℝ → ℝ}
    (bφ : ∀ a b ω, |φ a b ω| ≤ B' a b) (bφ' : ∀ a b ω, |φ' a b ω| ≤ B' a b)
    (hsee : ∀ a b, -R ≤ a → a < b → b ≤ 0 →
      Sees (trialLaw d k v κ l u) (Set.Icc (-R) a) (φ a b) ∧
        Sees (trialLaw d k v κ l u) (Set.Icc b R) (φ' a b))
    (hn : ∀ a b, -R ≤ a → a < b → b ≤ 0 →
      ∫ ω, φ a b ω^2 ∂trialLaw d k v κ l u ≤ (M/(1+|b|)^2)^2 ∧
        ∫ ω, φ' a b ω^2 ∂trialLaw d k v κ l u ≤ (M/(1+|b|)^2)^2)
    (hr : ∀ a b, a < b → ∀ ω, |ψ ω*(if T ω < b then 1 else 0)-φ a b ω-φ' a b ω| ≤
      (b-a)*(if a ≤ T ω ∧ T ω < b then 1 else 0)) :
    |∫ ω, ψ ω*(if T ω < 0 then G (T ω) ω-G 0 ω else 0) ∂trialLaw d k v κ l u| ≤
      160*κ*τ*M*Real.sqrt (∫ ω, G 0 ω^2 ∂trialLaw d k v κ l u) := by
  classical
  have := h.prob
  have hκ := h.κ0; have hτ := h.τ0; have hR := hm.R0
  obtain ⟨ω₀⟩ : Nonempty (Trial d k N l) := (trialLaw d k v κ l u).nonempty_of_neZero
  have hD : 0 ≤ D := (abs_nonneg _).trans (hm.bG 0 ω₀)
  refine hm.neg_bound mψ bψ (C := 2*D) (by positivity) (by positivity) fun a b ha hab hb => ?_
  obtain ⟨s₁,s₂⟩ := hsee a b ha hab hb
  obtain ⟨n₁,n₂⟩ := hn a b ha hab hb
  have q₁ := seen_bound h hs (I := Set.Icc (-R) a) ha hab.le (by linarith)
    (Set.Icc_subset_Icc le_rfl (by linarith)) ⟨a,ha,le_rfl⟩ (.inl fun t ht => ht.2)
    (mφ a b) (bφ a b) s₁ hm.mG hm.bG hG (q := M/(1+|b|)^2) (by positivity) n₁
  have q₂ := seen_bound h hs (I := Set.Icc b R) ha hab.le (by linarith)
    (Set.Icc_subset_Icc (by linarith) le_rfl) ⟨b,le_rfl,by linarith⟩ (.inr fun t ht => ht.1)
    (mφ' a b) (bφ' a b) s₂ hm.mG hm.bG hG (q := M/(1+|b|)^2) (by positivity) n₂
  set ρ : Trial d k N l → ℝ := fun ω => ψ ω*(if T ω < b then 1 else 0)-φ a b ω-φ' a b ω with hρ
  have mI : Measurable fun ω => if T ω < b then (1:ℝ) else 0 :=
    Measurable.ite (measurableSet_lt hm.mT measurable_const) measurable_const measurable_const
  have mρ : Measurable ρ := ((mψ.mul mI).sub (mφ a b)).sub (mφ' a b)
  have hΔ (ω) : |G b ω-G a ω| ≤ 2*D :=
    (abs_sub _ _).trans (by linarith [hm.bG b ω,hm.bG a ω])
  have mΔ : Measurable fun ω => G b ω-G a ω := (hm.mG b).sub (hm.mG a)
  have mE : MeasurableSet {ω | a ≤ T ω ∧ T ω < b} :=
    (measurableSet_le measurable_const hm.mT).inter (measurableSet_lt hm.mT measurable_const)
  have int {X : Trial d k N l → ℝ} (mX : Measurable X) {B₁ : ℝ} (hX : ∀ ω, |X ω| ≤ B₁) :
      Integrable (fun ω => X ω*(G b ω-G a ω)) (trialLaw d k v κ l u) :=
    integrable_of_abs_le (B := B₁*(2*D)) (mX.mul mΔ) fun ω => by
      change |X ω*(G b ω-G a ω)| ≤ _; rw [abs_mul]; exact mul_le_mul (hX ω) (hΔ ω) (abs_nonneg _) ((abs_nonneg _).trans (hX ω))
  have bρ (ω) : |ρ ω| ≤ b-a := (hr a b hab ω).trans (by
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; linarith)
  have q₃ : |∫ ω, ρ ω*(G b ω-G a ω) ∂trialLaw d k v κ l u| ≤
      2*D*(b-a)*(trialLaw d k v κ l u).real {ω | a ≤ T ω ∧ T ω < b} := by
    refine abs_integral_le_integral_abs.trans ?_
    have e : (∫ ω, 2*D*(b-a)*(if a ≤ T ω ∧ T ω < b then (1:ℝ) else 0) ∂trialLaw d k v κ l u) =
        2*D*(b-a)*(trialLaw d k v κ l u).real {ω | a ≤ T ω ∧ T ω < b} := by
      rw [integral_const_mul]; congr 1
      rw [← integral_indicator_one mE]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply])
    rw [← e]
    refine integral_mono (int mρ bρ).abs (integrable_of_abs_le (B := |2*D*(b-a)|)
      (measurable_const.mul (Measurable.ite mE measurable_const measurable_const))
      fun ω => ind_le le_rfl _) fun ω => ?_
    change |ρ ω*(G b ω-G a ω)| ≤ _
    rw [abs_mul]
    refine (mul_le_mul (hr a b hab ω) (hΔ ω) (abs_nonneg _) ?_).trans (le_of_eq (by ring))
    split_ifs <;> linarith
  have e : (∫ ω, ψ ω*(if T ω < b then G a ω-G b ω else 0) ∂trialLaw d k v κ l u) =
      -((∫ ω, φ a b ω*(G b ω-G a ω) ∂trialLaw d k v κ l u)+
        (∫ ω, φ' a b ω*(G b ω-G a ω) ∂trialLaw d k v κ l u)+
          ∫ ω, ρ ω*(G b ω-G a ω) ∂trialLaw d k v κ l u) := by
    refine integral_neg_three (int (mφ a b) (bφ a b)) (int (mφ' a b) (bφ' a b)) (int mρ bρ) fun ω => ?_
    simp only [hρ]
    split_ifs <;> ring
  rw [e,abs_neg]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add q₁ q₂) q₃).trans (le_of_eq ?_))
  ring

end WindowPair
