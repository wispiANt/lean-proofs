module

public import Joined.WindowPair.Exclusive

@[expose] public section

/-! The maximal correlation of a product of independent pairs is the largest one. -/

namespace WindowPair

open MeasureTheory Set

section Prod
variable {Ω Ω' X X' Y Y' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y']

/-- The conditional means and variances of a function of two independent variables. -/
private theorem split_var {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : Ω × Ω' → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) :
    (∫ x, var2 ν (fun y => F (x,y)) ∂μ)+var2 μ (fun x => ∫ y, F (x,y) ∂ν) =
      var2 (μ.prod ν) F := by
  have hF₂ : Measurable (fun x => F x^2) := hF.pow_const 2
  have i₁ : Integrable F (μ.prod ν) := integrable_of_abs_le hF hB
  have i₂ : Integrable (fun x => F x^2) (μ.prod ν) :=
    integrable_of_abs_le hF₂ fun x => abs_sq_le (hB x)
  have m₁ : Measurable (fun x => ∫ y, F (x,y) ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have b₁ (x) : |∫ y, F (x,y) ∂ν| ≤ B := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const B) (Filter.Eventually.of_forall fun y => hB _)).trans (by simp)
  have i₃ : Integrable (fun x => (∫ y, F (x,y) ∂ν)^2) μ :=
    integrable_of_abs_le (m₁.pow_const 2) fun x => abs_sq_le (b₁ x)
  unfold var2
  rw [integral_sub i₂.integral_prod_left i₃,integral_prod _ i₂,integral_prod _ i₁]
  ring

theorem CorrLe.prod {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π₁ : Ω → X} {π₂ : Ω → Y} {π₁' : Ω' → X'} {π₂' : Ω' → Y'} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (m₁ : Measurable π₁) (m₂ : Measurable π₂) (m₁' : Measurable π₁')
    (m₂' : Measurable π₂') (h : CorrLe μ π₁ π₂ ρ) (h' : CorrLe ν π₁' π₂' ρ) :
    CorrLe (μ.prod ν) (Prod.map π₁ π₁') (Prod.map π₂ π₂') ρ := by
  intro f g B hf hg hfB hgB
  have hBn : ∀ ω : Ω × Ω', 0 ≤ B := fun ω => (abs_nonneg _).trans (hfB (Prod.map π₁ π₁' ω))
  let F (ω : Ω × Ω') := f (Prod.map π₁ π₁' ω)
  let G (ω : Ω × Ω') := g (Prod.map π₂ π₂' ω)
  have hF : Measurable F := hf.comp (m₁.prodMap m₁')
  have hG : Measurable G := hg.comp (m₂.prodMap m₂')
  have hFB (ω) : |F ω| ≤ B := hfB _
  have hGB (ω) : |G ω| ≤ B := hgB _
  -- the conditional means are functions of `π₁`, `π₂`
  let fb (x : X) := ∫ ω', f (x,π₁' ω') ∂ν
  let gb (y : Y) := ∫ ω', g (y,π₂' ω') ∂ν
  have mf : Measurable fb := by
    have : Measurable (fun z : X × Ω' => f (z.1,π₁' z.2)) :=
      hf.comp (measurable_fst.prodMk (m₁'.comp measurable_snd))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have mg : Measurable gb := by
    have : Measurable (fun z : Y × Ω' => g (z.1,π₂' z.2)) :=
      hg.comp (measurable_fst.prodMk (m₂'.comp measurable_snd))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hmean {b : Ω' → ℝ} (hb : ∀ y, |b y| ≤ B) : |∫ y, b y ∂ν| ≤ B := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const B) (Filter.Eventually.of_forall hb)).trans (by simp)
  have bf (x) : |fb x| ≤ B := hmean fun y => hfB _
  have bg (y) : |gb y| ≤ B := hmean fun z => hgB _
  have hx := h fb gb B mf mg bf bg
  have iFG : Integrable (fun ω => F ω*G ω) (μ.prod ν) :=
    integrable_of_abs_le (hF.mul hG) fun ω => abs_mul_le_mul (hFB ω) (hGB ω)
  have iF : Integrable F (μ.prod ν) := integrable_of_abs_le hF hFB
  have iG : Integrable G (μ.prod ν) := integrable_of_abs_le hG hGB
  let c (ω : Ω) := (∫ ω', F (ω,ω')*G (ω,ω') ∂ν)-fb (π₁ ω)*gb (π₂ ω)
  let vF (ω : Ω) := var2 ν (fun ω' => F (ω,ω'))
  let vG (ω : Ω) := var2 ν (fun ω' => G (ω,ω'))
  have hFs (ω) : Measurable (fun ω' => F (ω,ω')) := hF.comp measurable_prodMk_left
  have hGs (ω) : Measurable (fun ω' => G (ω,ω')) := hG.comp measurable_prodMk_left
  have hvF (ω) : 0 ≤ vF ω := var2_nonneg (hFs ω) fun ω' => hFB _
  have hvG (ω) : 0 ≤ vG ω := var2_nonneg (hGs ω) fun ω' => hGB _
  have hc (ω) : |c ω| ≤ ρ*(Real.sqrt (vF ω)*Real.sqrt (vG ω)) :=
    h' (fun x' => f (π₁ ω,x')) (fun y' => g (π₂ ω,y')) B (hf.comp measurable_prodMk_left)
      (hg.comp measurable_prodMk_left) (fun _ => hfB _) (fun _ => hgB _)
  have mvar {H : Ω × Ω' → ℝ} (hH : Measurable H) :
      Measurable (fun ω => var2 ν (fun ω' => H (ω,ω'))) :=
    ((hH.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable).sub
      (hH.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2)
  have bvar {H : Ω × Ω' → ℝ} (hH : Measurable H) (hHB : ∀ ω, |H ω| ≤ B) (ω : Ω) :
      var2 ν (fun ω' => H (ω,ω')) ≤ B*B := by
    refine (var2_le _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (B*B)) (Filter.Eventually.of_forall fun y => ?_)).trans (by simp)
    exact (le_abs_self _).trans (abs_sq_le (hHB _))
  have l₂ {v : Ω → ℝ} (hv : Measurable v) (h₀ : ∀ ω, 0 ≤ v ω) (hB : ∀ ω, v ω ≤ B*B) :
      MemLp (fun ω => Real.sqrt (v ω)) 2 μ := by
    refine MemLp.of_bound hv.sqrt.aestronglyMeasurable (Real.sqrt (B*B))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hB ω)
  have lF : MemLp (fun ω => Real.sqrt (vF ω)) 2 μ := l₂ (mvar hF) hvF (bvar hF hFB)
  have lG : MemLp (fun ω => Real.sqrt (vG ω)) 2 μ := l₂ (mvar hG) hvG (bvar hG hGB)
  have hcs : (∫ ω, Real.sqrt (vF ω)*Real.sqrt (vG ω) ∂μ) ≤
      Real.sqrt (∫ ω, vF ω ∂μ)*Real.sqrt (∫ ω, vG ω ∂μ) := by
    refine ((le_abs_self _).trans (abs_integral_mul_le lF lG)).trans_eq ?_
    have eF (ω) : Real.sqrt (vF ω)^2 = vF ω := Real.sq_sqrt (hvF ω)
    have eG (ω) : Real.sqrt (vG ω)^2 = vG ω := Real.sq_sqrt (hvG ω)
    simp only [eF,eG]
  have i₁ : Integrable (fun ω => ∫ ω', F (ω,ω')*G (ω,ω') ∂ν) μ := iFG.integral_prod_left
  have i₂ : Integrable (fun ω => fb (π₁ ω)*gb (π₂ ω)) μ :=
    integrable_of_abs_le ((mf.comp m₁).mul (mg.comp m₂)) fun ω => abs_mul_le_mul (bf _) (bg _)
  have hci : |∫ ω, c ω ∂μ| ≤
      ρ*(Real.sqrt (∫ ω, vF ω ∂μ)*Real.sqrt (∫ ω, vG ω ∂μ)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      ((lF.integrable_mul lG).const_mul ρ) (Filter.Eventually.of_forall hc)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcs hρ
  have e₁ : (∫ ω, F ω*G ω ∂μ.prod ν) = (∫ ω, c ω ∂μ)+∫ ω, fb (π₁ ω)*gb (π₂ ω) ∂μ := by
    rw [integral_prod _ iFG,integral_sub i₁ i₂]; ring
  have e₂ : (∫ ω, F ω ∂μ.prod ν) = ∫ ω, fb (π₁ ω) ∂μ := integral_prod _ iF
  have e₃ : (∫ ω, G ω ∂μ.prod ν) = ∫ ω, gb (π₂ ω) ∂μ := integral_prod _ iG
  change |(∫ ω, F ω*G ω ∂μ.prod ν)-(∫ ω, F ω ∂μ.prod ν)*∫ ω, G ω ∂μ.prod ν| ≤
    ρ*(Real.sqrt (var2 (μ.prod ν) F)*Real.sqrt (var2 (μ.prod ν) G))
  rw [e₁,e₂,e₃]
  have sF := split_var (μ := μ) (ν := ν) hF hFB
  have sG := split_var (μ := μ) (ν := ν) hG hGB
  rw [← sF,← sG]
  have b₁ : 0 ≤ ∫ ω, vF ω ∂μ := integral_nonneg hvF
  have b₂ : 0 ≤ ∫ ω, vG ω ∂μ := integral_nonneg hvG
  have b₃ : 0 ≤ var2 μ (fb ∘ π₁) := var2_nonneg (mf.comp m₁) fun _ => bf _
  have b₄ : 0 ≤ var2 μ (gb ∘ π₂) := var2_nonneg (mg.comp m₂) fun _ => bg _
  have hfin : Real.sqrt (∫ ω, vF ω ∂μ)*Real.sqrt (∫ ω, vG ω ∂μ)+
      Real.sqrt (var2 μ (fb ∘ π₁))*Real.sqrt (var2 μ (gb ∘ π₂)) ≤
      Real.sqrt ((∫ ω, vF ω ∂μ)+var2 μ (fb ∘ π₁))*
        Real.sqrt ((∫ ω, vG ω ∂μ)+var2 μ (gb ∘ π₂)) := by
    rw [← Real.sqrt_mul (add_nonneg b₁ b₃)]
    refine Real.le_sqrt_of_sq_le ?_
    have s₁ := Real.sq_sqrt b₁
    have s₂ := Real.sq_sqrt b₂
    have s₃ := Real.sq_sqrt b₃
    have s₄ := Real.sq_sqrt b₄
    set p₁ := Real.sqrt (∫ ω, vF ω ∂μ)
    set p₂ := Real.sqrt (∫ ω, vG ω ∂μ)
    set p₃ := Real.sqrt (var2 μ (fb ∘ π₁))
    set p₄ := Real.sqrt (var2 μ (gb ∘ π₂))
    rw [← s₁,← s₂,← s₃,← s₄]
    nlinarith [sq_nonneg (p₁*p₄-p₃*p₂)]
  calc
    _ = |(∫ ω, c ω ∂μ)+((∫ ω, fb (π₁ ω)*gb (π₂ ω) ∂μ)-(∫ ω, fb (π₁ ω) ∂μ)*
        ∫ ω, gb (π₂ ω) ∂μ)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hci hx)
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hfin hρ
end Prod

/-- Transport along a measure preserving map. -/
theorem CorrLe.of_map {Ω Ω' X Y X' Y' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T μ ν)
    {π₁ : Ω → X} {π₂ : Ω → Y} {π₁' : Ω' → X'} {π₂' : Ω' → Y'} {a : X' → X} {b : Y' → Y}
    (ha : Measurable a) (hb : Measurable b) (h₁ : ∀ ω, π₁ ω = a (π₁' (T ω)))
    (h₂ : ∀ ω, π₂ ω = b (π₂' (T ω))) (m₁ : Measurable π₁') (m₂ : Measurable π₂') {ρ : ℝ}
    (h : CorrLe ν π₁' π₂' ρ) : CorrLe μ π₁ π₂ ρ := by
  intro f g B hf hg hfB hgB
  have hx := h (f ∘ a) (g ∘ b) B (hf.comp ha) (hg.comp hb) (fun _ => hfB _) (fun _ => hgB _)
  have hi {F : Ω' → ℝ} (hF : Measurable F) : (∫ ω, F (T ω) ∂μ) = ∫ ω, F ω ∂ν := by
    rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable]
  have mF : Measurable (fun ω => f (a (π₁' ω))) := hf.comp (ha.comp m₁)
  have mG : Measurable (fun ω => g (b (π₂' ω))) := hg.comp (hb.comp m₂)
  unfold var2 at hx ⊢
  simp only [Function.comp_apply,h₁,h₂] at hx ⊢
  have e₁ := hi (F := fun ω => f (a (π₁' ω))*g (b (π₂' ω))) (mF.mul mG)
  have e₂ := hi (F := fun ω => f (a (π₁' ω))^2) (mF.pow_const 2)
  have e₃ := hi (F := fun ω => g (b (π₂' ω))^2) (mG.pow_const 2)
  rw [e₁,hi mF,hi mG,e₂,e₃]
  exact hx

private theorem cons_meas {Z : Type*} [MeasurableSpace Z] {n : ℕ} :
    Measurable (fun x : Z × (Fin n → Z) => (Fin.cons x.1 x.2 : Fin (n+1) → Z)) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem CorrLe.pi_fin {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {ρ : ℝ} (hρ : 0 ≤ ρ) {π₁ : Ω → X} {π₂ : Ω → Y} (m₁ : Measurable π₁)
    (m₂ : Measurable π₂) (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, CorrLe (μ i) π₁ π₂ ρ) :
    CorrLe (Measure.pi μ) (fun ω i => π₁ (ω i)) (fun ω i => π₂ (ω i)) ρ := by
  induction n with
  | zero =>
    intro f g B hf hg hfB hgB
    have e₁ (ω : Fin 0 → Ω) : (fun i => π₁ (ω i)) = default := Subsingleton.elim _ _
    have e₂ (ω : Fin 0 → Ω) : (fun i => π₂ (ω i)) = default := Subsingleton.elim _ _
    simp only [e₁,e₂,integral_const,probReal_univ,one_smul,sub_self,abs_zero]
    positivity
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
    have hE : MeasurePreserving E (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) :=
      measurePreserving_piFinSuccAbove μ 0
    have hp := CorrLe.prod hρ m₁ m₂
      (Measurable.of_eval fun i => m₁.comp (measurable_pi_apply i))
      (Measurable.of_eval fun i => m₂.comp (measurable_pi_apply i)) (h 0)
      (ih (fun j => μ j.succ) fun j => h _)
    let a (x : X × (Fin n → X)) : Fin (n+1) → X := Fin.cons x.1 x.2
    let b (x : Y × (Fin n → Y)) : Fin (n+1) → Y := Fin.cons x.1 x.2
    refine CorrLe.of_map (a := a) (b := b) hE cons_meas cons_meas (fun ω => ?_) (fun ω => ?_)
      (m₁.prodMap (Measurable.of_eval fun i => m₁.comp (measurable_pi_apply i)))
      (m₂.prodMap (Measurable.of_eval fun i => m₂.comp (measurable_pi_apply i))) hp
    · funext i; refine Fin.cases rfl (fun j => rfl) i
    · funext i; refine Fin.cases rfl (fun j => rfl) i

/-- Step (1) of 17.2 in product form. -/
theorem CorrLe.pi {ι Ω X Y : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {ρ : ℝ} (hρ : 0 ≤ ρ) {π₁ : Ω → X} {π₂ : Ω → Y} (m₁ : Measurable π₁)
    (m₂ : Measurable π₂) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, CorrLe (μ i) π₁ π₂ ρ) :
    CorrLe (Measure.pi μ) (fun ω i => π₁ (ω i)) (fun ω i => π₂ (ω i)) ρ := by
  let e := Fintype.equivFin ι
  have hE := measurePreserving_piCongrLeft (fun i : Fin (Fintype.card ι) => μ (e.symm i)) e
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Ω) e
  have hT : MeasurePreserving T (Measure.pi μ)
      (Measure.pi fun i : Fin (Fintype.card ι) => μ (e.symm i)) := by
    have : (fun i => μ (e.symm (e i))) = μ := by funext i; rw [e.symm_apply_apply]
    simp only [this] at hE
    exact hE
  have hTa (ω : ι → Ω) (i : ι) : T ω (e i) = ω i :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card ι) => Ω) e ω i
  refine CorrLe.of_map (a := fun x i => x (e i)) (b := fun x i => x (e i)) hT
    (Measurable.of_eval fun i => measurable_pi_apply _)
    (Measurable.of_eval fun i => measurable_pi_apply _) (fun ω => ?_) (fun ω => ?_)
    (Measurable.of_eval fun i => m₁.comp (measurable_pi_apply i))
    (Measurable.of_eval fun i => m₂.comp (measurable_pi_apply i))
    (CorrLe.pi_fin hρ m₁ m₂ _ _ fun i => h _)
  · funext i; change _ = π₁ (T ω (e i)); rw [hTa]
  · funext i; change _ = π₂ (T ω (e i)); rw [hTa]

end WindowPair
