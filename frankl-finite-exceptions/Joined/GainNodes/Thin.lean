module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Joined.WindowPair.MarkFlags
public import Joined.WindowPair.StartSlots
public import Joined.WindowPair.TrialIntegral

@[expose] public section

/-! The path of the pair with the marks on a set `F` of slots. The mean of a bounded function of the
path depends only on the size of `F`, and at half the rate it is the mean over a random half of `F`. -/

open MeasureTheory Finset WindowMerge WindowPair
open scoped BigOperators ENNReal

namespace GainNodes
noncomputable section
attribute [local instance] finsetMeasurable

variable {d k N : ℕ}

/-- The positions of slot `i` in the rows `A`, `B` and outside. -/
def pA (i : Fin d) : PPos d k := Sum.inl (Sum.inl i)
def pB (i : Fin d) : PPos d k := Sum.inr (Sum.inl (Sum.inl i))
def pO (i : Fin d) : PPos d k := Sum.inr (Sum.inr (Sum.inl i))

/-- The marks of a triple. -/
abbrev Marks := (ℝ × ℝ) × (ℝ × ℝ)

def noMarks (u : ℝ) : Marks := (noMark u,noMark u)

/-- A path of a row. -/
abbrev Path (N : ℕ) := ℝ → Finset (Fin N)

/-- A function of the paths `s ↦ A(s)` and `s ↦ B(s,z)` with values in `[0,1]`, which reads only
the times in `[-R,R]`. -/
structure Obs (R : ℝ) (Ψ : Path N → Path N → ℝ) : Prop where
  meas : ∀ {Ω : Type} [MeasurableSpace Ω] (X Y : Ω → Path N), (∀ s, Measurable fun ω => X ω s) →
    (∀ s, Measurable fun ω => Y ω s) → (∀ ω, LeftCont (X ω)) → (∀ ω, LeftCont (Y ω)) →
      Measurable fun ω => Ψ (X ω) (Y ω)
  nonneg : ∀ X Y, 0 ≤ Ψ X Y
  le_one : ∀ X Y, Ψ X Y ≤ 1
  congr : ∀ X Y X' Y', (∀ s ∈ Set.Icc (-R) R, X s = X' s) → (∀ s ∈ Set.Icc (-R) R, Y s = Y' s) →
    Ψ X Y = Ψ X' Y'

theorem Obs.abs_le {R : ℝ} {Ψ : Path N → Path N → ℝ} (h : Obs R Ψ) (X Y) : |Ψ X Y| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg X Y)]; exact h.le_one X Y

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The paths of the two rows for the order `e` and the marks `x`. -/
def pathX (a b : ι → PPos d k) (e : PPos d k ≃ Fin N) (x : ι → Marks) : Path N :=
  pathAt (rowA d k) a b e fun i => (x i).1

def pathY (a b o : ι → PPos d k) (e : PPos d k ≃ Fin N) (x : ι → Marks) (z : ℝ) : Path N :=
  fun s => pathMid (rowB d k) a b o e x s z

theorem pathY_left (a b o : ι → PPos d k) (e : PPos d k ≃ Fin N) (x : ι → Marks) (z : ℝ) :
    LeftCont (pathY a b o e x z) := fun s => by
  filter_upwards [movedSlots_left (fun i => (x i).1) s] with t ht
  simp only [pathY,pathMid,ht]

theorem Obs.path_measurable {R : ℝ} {Ψ : Path N → Path N → ℝ} (h : Obs R Ψ) (a b o : ι → PPos d k)
    (e : PPos d k ≃ Fin N) (z : ℝ) :
    Measurable fun x : ι → Marks => Ψ (pathX a b e x) (pathY a b o e x z) := by
  have h₁ : Measurable fun (x : ι → Marks) i => (x i).1 :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  exact h.meas _ _ (fun s => pathAt_measurable _ _ _ _ h₁ measurable_const)
    (fun s => pathMid_measurable _ _ _ _ _ measurable_id measurable_const measurable_const)
    (fun x => pathAt_left _ _ _ _ _) fun x => pathY_left _ _ _ _ _ _
end

/-- Half the rate: with probability one half there is no mark. -/
theorem triple_thin {Λ : Type*} {v : Λ → ℝ} {κ u τ : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hv : ∀ x, |v x| ≤ τ) (h : 8*κ*τ*u ≤ 1) (x y z : Λ) :
    tripleLaw v κ u x y z = ENNReal.ofReal (1/2) • tripleLaw v (2*κ) u x y z+
      ENNReal.ofReal (1-1/2) • Measure.dirac (noMarks u) := by
  have k (a b : ℝ) (μ : Measure Marks) : ENNReal.ofReal (1/2) • ENNReal.ofReal (2*κ*a) • μ =
      ENNReal.ofReal (κ*a) • μ := by
    rw [smul_smul,← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
  have g₁ := gap_add_le hv x y
  have g₂ := gap_add_le hv y z
  set p := max (v x-v y) 0
  set q := max (-v x- -v y) 0
  set r := max (v y-v z) 0
  set t := max (-v y- -v z) 0
  have hs : 0 ≤ 1-2*κ*p*u-2*κ*q*u-2*κ*r*u-2*κ*t*u := by
    have : κ*u*(p+q+(r+t)) ≤ κ*u*(2*τ+2*τ) :=
      mul_le_mul_of_nonneg_left (add_le_add g₁ g₂) (mul_nonneg hκ hu)
    nlinarith
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hd : ENNReal.ofReal (1-κ*p*u-κ*q*u-κ*r*u-κ*t*u) =
      ENNReal.ofReal (1/2)*ENNReal.ofReal (1-2*κ*p*u-2*κ*q*u-2*κ*r*u-2*κ*t*u)+
        ENNReal.ofReal (1-1/2) := by
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1; ring
  have hc (a : ℝ) : ENNReal.ofReal (κ*a) = ENNReal.ofReal (1/2)*ENNReal.ofReal (2*κ*a) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have m₁ : Measurable (fun x : ℝ => (x,u+1)) := measurable_id.prodMk measurable_const
  have m₂ : Measurable (fun x : ℝ => (u+1,x)) := measurable_const.prodMk measurable_id
  have mL : Measurable (fun x : ℝ × ℝ => (x,(u+1,u+1))) := measurable_id.prodMk measurable_const
  have mR : Measurable (fun x : ℝ × ℝ => ((u+1,u+1),x)) := measurable_const.prodMk measurable_id
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac' _ hF]
  unfold tripleLaw continuousSignedEdgesLaw signedEdgeFire scaleContinuousMarks noMarks noMark
  simp only [lintegral_add_measure,lintegral_smul_measure,lintegral_map hF mL,lintegral_map hF mR,
    lintegral_map (hF.comp mL) m₁,lintegral_map (hF.comp mL) m₂,lintegral_map (hF.comp mR) m₁,
    lintegral_map (hF.comp mR) m₂,lintegral_dirac' _ hF,smul_eq_mul]
  rw [hd,hc p,hc q,hc r,hc t]
  ring

/-- Coordinates of a product law. -/
theorem pi_comp {ι ι' X : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (j : ι' → ι) (hj : Function.Injective j) :
    (Measure.pi μ).map (fun x i => x (j i)) = Measure.pi fun i => μ (j i) := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun (x : ι → X) (i : ι') => x (j i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [Measure.map_apply hm (.univ_pi hs)]
  let t (i : ι) : Set X := if h : ∃ i', j i' = i then s h.choose else Set.univ
  have ht (i' : ι') : t (j i') = s i' := by
    have h : ∃ i'', j i'' = j i' := ⟨i',rfl⟩
    simp only [t,dite_eq_left h]
    exact congrArg s (hj h.choose_spec)
  have e : (fun (x : ι → X) (i : ι') => x (j i)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ i', j i' = i
      · obtain ⟨i',rfl⟩ := hi; rw [ht]; exact h i'
      · simp only [t,dite_eq_right hi]; exact Set.mem_univ _
    · intro h i'; have := h (j i'); rwa [ht] at this
  rw [e,Measure.pi_pi]
  have h₁ := Finset.prod_subset (f := fun i => μ i (t i)) (subset_univ (univ.image j)) fun i _ hi => by
    have : ¬∃ i', j i' = i := fun ⟨i',h⟩ => hi (mem_image.mpr ⟨i',mem_univ _,h⟩)
    simp only [t,dite_eq_right this,measure_univ]
  rw [← h₁,prod_image fun a _ b _ h => hj h]
  exact prod_congr rfl fun i' _ => by rw [ht]

section
variable {v : Fin N → ℝ} {κ u τ R : ℝ} {Ψ : Path N → Path N → ℝ}

/-- The marks at slot `i`. -/
def slotLaw (v : Fin N → ℝ) (κ u : ℝ) (e : PPos d k ≃ Fin N) (i : Fin d) : Measure Marks :=
  tripleLaw v κ u (e (pA i)) (e (pB i)) (e (pO i))

/-- The mean of `Ψ` for marks on the slots `F`. -/
def slotMean (d k : ℕ) (Ψ : Path N → Path N → ℝ) (z : ℝ) (v : Fin N → ℝ) (κ u : ℝ)
    (F : Finset (Fin d)) : ℝ :=
  av fun e : PPos d k ≃ Fin N => ∫ x, Ψ (pathX pA pB e x) (pathY pA pB pO e x z)
    ∂flaggedLaw (slotLaw v κ u e) (noMarks u) F

theorem slot_prob (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1)
    (e : PPos d k ≃ Fin N) (i : Fin d) : IsProbabilityMeasure (slotLaw v κ u e i) :=
  triple_probability hκ hu hv h _ _ _

/-- A permutation of the slots. -/
def posPerm (σ : Equiv.Perm (Fin d)) : Equiv.Perm (PPos d k) :=
  Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl _)) (Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl _))
    (Equiv.sumCongr σ (Equiv.refl _)))

theorem posPerm_rowA (σ : Equiv.Perm (Fin d)) (p : PPos d k) :
    posPerm σ p ∈ rowA d k ↔ p ∈ rowA d k := by
  rcases p with p | p | p <;> simp [posPerm,rowA]

theorem posPerm_rowB (σ : Equiv.Perm (Fin d)) (p : PPos d k) :
    posPerm σ p ∈ rowB d k ↔ p ∈ rowB d k := by
  rcases p with p | p | p <;> simp [posPerm,rowB]

theorem map_perm {S : Finset (PPos d k)} (σ : Equiv.Perm (Fin d)) (e : PPos d k ≃ Fin N)
    (h : ∀ p, posPerm σ p ∈ S ↔ p ∈ S) :
    S.map ((posPerm σ).trans e).toEmbedding = S.map e.toEmbedding := by
  ext y
  simp only [mem_map_equiv]
  have : ((posPerm σ).trans e).symm y = (posPerm σ).symm (e.symm y) := rfl
  rw [this,← h,Equiv.apply_symm_apply]

theorem image_perm (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ × ℝ) (s : ℝ) (f : Fin d → Fin N) :
    (movedSlots x s).image (fun i => f (σ i)) =
      (movedSlots (fun i => x (σ.symm i)) s).image f := by
  ext y
  simp only [movedSlots,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨σ i,by simpa using hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨σ.symm i,hi,by simp⟩

theorem pathX_perm (σ : Equiv.Perm (Fin d)) (e : PPos d k ≃ Fin N) (x : Fin d → Marks) :
    pathX pA pB ((posPerm σ).trans e) x = pathX pA pB e fun i => x (σ.symm i) := by
  funext s
  unfold pathX pathAt
  rw [map_perm σ e (posPerm_rowA σ)]
  congr 1
  · congr 1; exact image_perm σ (fun i => (x i).1) s fun i => e (pA i)
  · exact image_perm σ (fun i => (x i).1) s fun i => e (pB i)

theorem pathY_perm (σ : Equiv.Perm (Fin d)) (e : PPos d k ≃ Fin N) (x : Fin d → Marks) (z : ℝ) :
    pathY pA pB pO ((posPerm σ).trans e) x z = pathY pA pB pO e (fun i => x (σ.symm i)) z := by
  funext s
  unfold pathY pathMid midOf
  rw [map_perm σ e (posPerm_rowB σ)]
  have h₁ := image_perm σ (fun i => (x i).1) s fun i => e (pB i)
  have h₂ := image_perm σ (fun i => (x i).2) z fun i => e (pB i)
  have h₃ := image_perm σ (fun i => (x i).1) s fun i => e (pA i)
  have h₄ := image_perm σ (fun i => (x i).2) z fun i => e (pO i)
  change ((_ \ (movedSlots (fun i => (x i).1) s).image fun i => e (pB (σ i))) \
    (movedSlots (fun i => (x i).2) z).image fun i => e (pB (σ i))) ∪
      ((movedSlots (fun i => (x i).1) s).image (fun i => e (pA (σ i))) ∪
        (movedSlots (fun i => (x i).2) z).image fun i => e (pO (σ i))) = _
  rw [h₁,h₂,h₃,h₄]

/-- The mean depends only on the number of slots. -/
theorem slotMean_perm (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) (z : ℝ) (σ : Equiv.Perm (Fin d)) (F : Finset (Fin d)) :
    slotMean d k Ψ z v κ u (F.map σ.toEmbedding) = slotMean d k Ψ z v κ u F := by
  unfold slotMean
  rw [← av_equiv (⟨fun e => (posPerm σ).trans e,fun e => (posPerm σ).symm.trans e,
      fun e => by ext; simp,fun e => by ext; simp⟩ : (PPos d k ≃ Fin N) ≃ (PPos d k ≃ Fin N))
    fun e : PPos d k ≃ Fin N => ∫ x, Ψ (pathX pA pB e x) (pathY pA pB pO e x z)
      ∂flaggedLaw (slotLaw v κ u e) (noMarks u) F]
  refine av_congr fun e => ?_
  change _ = ∫ x, Ψ (pathX pA pB ((posPerm σ).trans e) x) (pathY pA pB pO ((posPerm σ).trans e) x z)
    ∂flaggedLaw (slotLaw v κ u ((posPerm σ).trans e)) (noMarks u) F
  simp only [pathX_perm,pathY_perm]
  haveI := slot_prob hκ hu hv h ((posPerm σ).trans e)
  have hp := pi_comp (fun i => if i ∈ F then slotLaw v κ u ((posPerm σ).trans e) i
    else Measure.dirac (noMarks u)) σ.symm σ.symm.injective
  have he : flaggedLaw (slotLaw v κ u e) (noMarks u) (F.map σ.toEmbedding) =
      (flaggedLaw (slotLaw v κ u ((posPerm σ).trans e)) (noMarks u) F).map
        fun x i => x (σ.symm i) := by
    unfold flaggedLaw
    refine Eq.trans ?_ hp.symm
    congr 1; funext i
    have h₁ : i ∈ F.map σ.toEmbedding ↔ σ.symm i ∈ F := by simp [mem_map_equiv]
    have h₂ : slotLaw v κ u ((posPerm σ).trans e) (σ.symm i) = slotLaw v κ u e i := by
      unfold slotLaw
      congr 1 <;> simp [posPerm,pA,pB,pO]
    rw [h₂]
    by_cases hi : σ.symm i ∈ F
    · rw [ite_eq_left (h₁.mpr hi),ite_eq_left hi]
    · rw [ite_eq_right (mt h₁.mp hi),ite_eq_right hi]
  rw [he,integral_map (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
    (hΨ.path_measurable _ _ _ _ _).aestronglyMeasurable]

/-- The mean over the first `m` slots. -/
def countMean (d k : ℕ) (Ψ : Path N → Path N → ℝ) (z : ℝ) (v : Fin N → ℝ) (κ u : ℝ) (m : ℕ) : ℝ :=
  slotMean d k Ψ z v κ u (univ.filter fun i => i.val < m)

theorem card_first {m : ℕ} (h : m ≤ d) : (univ.filter fun i : Fin d => i.val < m).card = m := by
  rw [Fin.card_filter_val_lt]; omega

theorem slotMean_card (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) (z : ℝ) (F : Finset (Fin d)) :
    slotMean d k Ψ z v κ u F = countMean d k Ψ z v κ u F.card := by
  have hF : F.card ≤ d := by simpa using card_le_univ F
  have hc := card_first hF
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm (Fin d),
      F.map σ.toEmbedding = univ.filter fun i => i.val < F.card := by
    let e₀ : {i // i ∈ F} ≃ {i // i ∈ univ.filter fun i : Fin d => i.val < F.card} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hc.symm)
    refine ⟨e₀.extendSubtype,?_⟩
    refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [hc,card_map])
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact e₀.extendSubtype_mem j hj
  rw [← slotMean_perm hΨ hκ hu hv h z σ F,hσ]
  rfl

theorem sum_inter {α : Type*} [DecidableEq α] (F T : Finset α) (hT : Disjoint F T)
    (h : Finset α → ℝ) :
    ∑ G ∈ (F ∪ T).powerset, h (F ∩ G) = 2^T.card*∑ G ∈ F.powerset, h G := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [union_empty,card_empty,pow_zero,one_mul]
    exact sum_congr rfl fun G hG => by rw [inter_eq_right.mpr (mem_powerset.mp hG)]
  | @insert a T ha ih =>
    have hF : a ∉ F := fun h => disjoint_left.mp hT h (mem_insert_self _ _)
    have hT' : Disjoint F T := hT.mono_right (subset_insert _ _)
    have hn : a ∉ F ∪ T := by simp [hF,ha]
    rw [union_insert,sum_powerset_insert hn]
    simp only [inter_insert_of_notMem hF]
    rw [ih hT',card_insert_of_notMem ha,pow_succ]; ring

/-- **Thinning.** -/
theorem countMean_thin (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 8*κ*τ*u ≤ 1) (z : ℝ) {n : ℕ} (hn : n ≤ d) :
    countMean d k Ψ z v κ u n = ∑ m ∈ range (n+1), (n.choose m:ℝ)*(1/2)^n*
      countMean d k Ψ z v (2*κ) u m := by
  classical
  set F := univ.filter fun i : Fin d => i.val < n with hF
  have hc : F.card = n := card_first hn
  have h₂ : 4*(2*κ)*τ*u ≤ 1 := by linarith
  have key (e : PPos d k ≃ Fin N) : ∫ x, Ψ (pathX pA pB e x) (pathY pA pB pO e x z)
      ∂flaggedLaw (slotLaw v κ u e) (noMarks u) F = ∑ G : Finset (Fin d), (1/2)^d*
        ∫ x, Ψ (pathX pA pB e x) (pathY pA pB pO e x z)
          ∂flaggedLaw (slotLaw v (2*κ) u e) (noMarks u) (F ∩ G) := by
    haveI := slot_prob (by positivity) hu hv h₂ e
    let μ (i : Fin d) : Measure Marks :=
      if i ∈ F then slotLaw v (2*κ) u e i else Measure.dirac (noMarks u)
    have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
      change IsProbabilityMeasure (ite _ _ _); split_ifs <;> infer_instance
    have e₁ : flaggedLaw (slotLaw v κ u e) (noMarks u) F = Measure.pi fun i =>
        ENNReal.ofReal (1/2) • μ i+ENNReal.ofReal (1-1/2) • Measure.dirac (noMarks u) := by
      unfold flaggedLaw
      congr 1; funext i
      by_cases hi : i ∈ F
      · simp only [μ,ite_eq_left hi]
        exact triple_thin hκ hu hv h _ _ _
      · simp only [μ,ite_eq_right hi]
        rw [← add_smul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have e₂ (G : Finset (Fin d)) : flaggedLaw μ (noMarks u) G =
        flaggedLaw (slotLaw v (2*κ) u e) (noMarks u) (F ∩ G) := by
      unfold flaggedLaw
      congr 1; funext i
      by_cases h₁ : i ∈ F <;> by_cases h₂ : i ∈ G <;> simp [μ,h₁,h₂]
    rw [e₁,integral_flags (by norm_num) (by norm_num) μ (noMarks u) (hΨ.path_measurable _ _ _ _ _)
      fun x => hΨ.abs_le _ _]
    refine sum_congr rfl fun G _ => ?_
    rw [e₂]
    congr 1
    unfold flagWeight
    have hG : G.card ≤ d := by simpa using card_le_univ G
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Fintype.card_fin]
    congr 1; omega
  have h₃ : slotMean d k Ψ z v κ u F = ∑ G : Finset (Fin d), (1/2)^d*
      slotMean d k Ψ z v (2*κ) u (F ∩ G) := by
    unfold slotMean
    simp only [key,av_sum,av_mul_left]
  change slotMean d k Ψ z v κ u F = _
  rw [h₃,← mul_sum]
  have h₄ := sum_inter F Fᶜ disjoint_compl_right fun G => slotMean d k Ψ z v (2*κ) u G
  rw [union_compl,powerset_univ] at h₄
  rw [h₄,card_compl,hc,Fintype.card_fin]
  simp only [slotMean_card hΨ (show 0 ≤ 2*κ by positivity) hu hv h₂]
  rw [sum_powerset_apply_card,hc,← mul_assoc,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]
  have h₅ : ((1:ℝ)/2)^d*2^(d-n) = (1/2)^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left,pow_add,mul_assoc,← mul_pow]; norm_num
  rw [h₅]; ring
end

end
end GainNodes
