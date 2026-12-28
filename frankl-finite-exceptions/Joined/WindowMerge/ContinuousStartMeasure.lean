module

import all Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Joined.WindowMerge.FiniteMeasureMixture
public import Joined.WindowMerge.FiniteStartMeasurePairing
public import Joined.WindowMerge.PathCylinderDensity
public import Joined.WindowMerge.RepeatedStateCoordinates
public import Joined.WindowMerge.StartPathStates

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Interval

namespace WindowMerge

noncomputable section

abbrev StartLetters := Equiv.Perm (Fin 3)
def startLettersMeasurable : MeasurableSpace StartLetters := ⊤
attribute [local instance] startLettersMeasurable
def startLettersSingleton : MeasurableSingletonClass StartLetters := ⟨fun _ => trivial⟩
attribute [local instance] startLettersSingleton

abbrev StartOneTriple := StartLetters × (Fin 3 × ℝ)

def startBranchWeight (v : Fin 3 → ℝ) (κ L R : ℝ) (e : StartLetters) (i : Fin 3) : ℝ :=
  (if i = tripleFirst then startUnmarkedMass v κ L R (e tripleFirst) (e tripleSecond) (e tripleThird)
   else if i = tripleSecond then κ*max (v (e tripleFirst)-v (e tripleSecond)) 0
   else κ*max (v (e tripleSecond)-v (e tripleThird)) 0)/(Fintype.card StartLetters:ℝ)

def startBranchMeasure (L R : ℝ) (i : Fin 3) : Measure ℝ :=
  if i = tripleFirst then Measure.dirac 0 else volume.restrict (Ioc L R)

private instance startBranchFinite (L R : ℝ) (i : Fin 3) :
    IsFiniteMeasure (startBranchMeasure L R i) := by
  unfold startBranchMeasure
  split
  · infer_instance
  · exact ⟨by simp [Measure.restrict_apply_univ,Real.volume_Ioc]⟩

def startBranchEmbedding (e : StartLetters) (i : Fin 3) (u : ℝ) : StartOneTriple := (e,i,u)

private theorem start_branch_embedding_measurable (e : StartLetters) (i : Fin 3) :
    Measurable (startBranchEmbedding e i) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

private noncomputable instance start_branch_map_finite (L R : ℝ) (e : StartLetters) (i : Fin 3) :
    IsFiniteMeasure ((startBranchMeasure L R i).map (startBranchEmbedding e i)) :=
  Measure.isFiniteMeasure_map _ _

def startOneTripleMeasure (v : Fin 3 → ℝ) (κ L R : ℝ) : Measure StartOneTriple :=
  ∑ e : StartLetters, ∑ i : Fin 3, scaleContinuousMarks (startBranchWeight v κ L R e i)
    ((startBranchMeasure L R i).map (startBranchEmbedding e i))

def startOneTripleA (x : StartOneTriple) (t : ℝ) : Fin 3 :=
  let (e,i,u) := x
  if i = tripleSecond ∧ u ≤ t then e tripleSecond else e tripleFirst

def startOneTripleB (z : ℝ) (x : StartOneTriple) (t : ℝ) : Fin 3 :=
  let (e,i,u) := x
  if i = tripleSecond ∧ u ≤ z then e tripleFirst else if i = tripleThird ∧ u ≤ z+t then e tripleThird else e tripleSecond

theorem start_triple_A_measurable (t : ℝ) :
    Measurable (fun x => startOneTripleA x t) := by
  have hE (i : Fin 3) : Measurable (fun x : StartOneTriple => x.1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp measurable_fst
  exact (hE 1).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)) (hE 0)

theorem start_triple_B_measurable (z t : ℝ) :
    Measurable (fun x => startOneTripleB z x t) := by
  have hE (i : Fin 3) : Measurable (fun x : StartOneTriple => x.1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp measurable_fst
  exact (hE 0).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const))
    ((hE 2).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)) (hE 1))

private theorem start_branch_test_integrable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (t : ι → ℝ) (r : β → ℝ) (z L R w : ℝ) (e : StartLetters) (i : Fin 3)
    (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ) :
    Integrable (fun x : StartOneTriple => f (fun j => startOneTripleA x (t j)) *
      g (fun j => startOneTripleB z x (r j)))
      (scaleContinuousMarks w ((startBranchMeasure L R i).map (startBranchEmbedding e i))) := by
  have hmA : Measurable (fun x : StartOneTriple => f (fun j => startOneTripleA x (t j))) :=
    (measurable_of_finite _).comp (.of_eval fun j => start_triple_A_measurable (t j))
  have hmB : Measurable (fun x : StartOneTriple => g (fun j => startOneTripleB z x (r j))) :=
    (measurable_of_finite _).comp (.of_eval fun j => start_triple_B_measurable z (r j))
  unfold scaleContinuousMarks
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  let P := ∑ y : ι → Fin 3, |f y|
  let Q := ∑ y : β → Fin 3, |g y|
  refine Integrable.of_bound (hmA.mul hmB).aestronglyMeasurable (P*Q) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul
    (Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ _))
    (Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (Finset.mem_univ _))
    (abs_nonneg _) (Finset.sum_nonneg fun y _ => abs_nonneg (f y))

theorem start_one_triple_cylinder_test {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ) :
    (∫ x, f (fun j => startOneTripleA x (t j))*g (fun j => startOneTripleB z x (r j))
      ∂startOneTripleMeasure v κ L R) =
      ∑ a, ∑ b, oneSidedObservedJoint v t r κ L R z id id a b*f a*g b := by
  let F (x : StartOneTriple) := f (fun j => startOneTripleA x (t j))*g (fun j => startOneTripleB z x (r j))
  have hm : Measurable F :=
    ((measurable_of_finite f).comp (.of_eval fun j => start_triple_A_measurable (t j))).mul
      ((measurable_of_finite g).comp (.of_eval fun j => start_triple_B_measurable z (r j)))
  let μ (e : StartLetters) (i : Fin 3) :=
    scaleContinuousMarks (startBranchWeight v κ L R e i) ((startBranchMeasure L R i).map (startBranchEmbedding e i))
  have hi e i : Integrable F (μ e i) :=
    start_branch_test_integrable t r z L R _ e i f g
  have hsum :
      (∫ x, F x ∂startOneTripleMeasure v κ L R) = ∑ e : StartLetters, ∑ i : Fin 3, ∫ x, F x ∂μ e i := by
    change (∫ x, F x ∂(∑ e, ∑ i, μ e i)) = _
    rw [integral_finsetSum_measure (fun e _ => integrable_finsetSum_measure.2 fun i _ => hi e i)]
    exact Finset.sum_congr rfl fun e _ => integral_finsetSum_measure (fun i _ => hi e i)
  have hw (e : StartLetters) (i : Fin 3) : 0 ≤ startBranchWeight v κ L R e i := by
    unfold startBranchWeight
    apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact hu e
    · split <;> exact mul_nonneg hκ (le_max_right _ _)
  have hterm (e : StartLetters) (i : Fin 3) :
      (∫ x, F x ∂μ e i) = startBranchWeight v κ L R e i *
        (∫ u, F (startBranchEmbedding e i u) ∂startBranchMeasure L R i) := by
    dsimp only [μ]
    rw [scaleContinuousMarks,integral_smul_measure,ENNReal.toReal_ofReal (hw e i),smul_eq_mul,
      integral_map (start_branch_embedding_measurable e i).aemeasurable hm.aestronglyMeasurable]
  rw [hsum,one_sided_observed_test v t r κ L R z id id f g,Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hterm,Fin.sum_univ_three]
  simp only [startBranchWeight,startBranchMeasure,startBranchEmbedding,F,startOneTripleA,startOneTripleB,
    show tripleFirst = (0:Fin 3) by decide, show tripleSecond = (1:Fin 3) by decide,
    show tripleThird = (2:Fin 3) by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    id_eq,ite_true,ite_false,true_and,false_and,integral_dirac,← intervalIntegral.integral_of_le hLR]
  have hBO (u : ℝ) : (fun j => if u ≤ z+r j then e 2 else e 1) =
      observeMark r (e 1) (e 2) (u-z) := by
    funext j
    have he : (u-z ≤ r j) ↔ (u ≤ z+r j) := by constructor <;> intro h <;> linarith
    simp only [observeMark,he]
  have hAB : (fun u : ℝ => f (fun j => if u ≤ t j then e 1 else e 0) *
      g (fun _ => if u ≤ z then e 0 else e 1)) =
      (fun u : ℝ => f (observeMark t (e 0) (e 1) u) *
        g (fun _ => if u ≤ z then e 0 else e 1)) := rfl
  simp_rw [hBO,hAB]
  rw [intervalIntegral.integral_const_mul]
  ring


instance startOneTripleFinite (v : Fin 3 → ℝ) (κ L R : ℝ) :
    IsFiniteMeasure (startOneTripleMeasure v κ L R) := by
  refine ⟨?_⟩
  unfold startOneTripleMeasure
  rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun e _ => ?_
  rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  rw [scaleContinuousMarks,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem start_one_triple_probability (v : Fin 3 → ℝ) (κ L R : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2)) :
    IsProbabilityMeasure (startOneTripleMeasure v κ L R) := by
  have h := start_one_triple_cylinder_test v (fun _ : Unit => L) (fun _ : Unit => R)
    κ L R L hLR hκ hu (fun _ => 1) (fun _ => 1)
  simp only [one_mul,mul_one,integral_const,smul_eq_mul,one_sided_observed_mass] at h
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_one,← h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def startTripleObservation {ι β : Type*} (t : ι → ℝ) (r : β → ℝ) (z : ℝ) (x : StartOneTriple) :
    (ι → Fin 3) × (β → Fin 3) :=
  (fun j => startOneTripleA x (t j),fun j => startOneTripleB z x (r j))

theorem start_triple_observation_measurable {ι β : Type*} (t : ι → ℝ) (r : β → ℝ) (z : ℝ) :
    Measurable (startTripleObservation t r z) :=
  (Measurable.of_eval fun _ => start_triple_A_measurable _).prodMk
    (Measurable.of_eval fun j => start_triple_B_measurable z (r j))

theorem start_one_triple_observation_atom {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (a : X) (b : Y) :
    ((startOneTripleMeasure v κ L R).map (Prod.map F G ∘ startTripleObservation t r z)) {(a,b)} =
      ENNReal.ofReal (oneSidedObservedJoint v t r κ L R z F G a b) := by
  classical
  let p := Prod.map F G ∘ startTripleObservation t r z
  have hp : Measurable p :=
    ((measurable_of_finite F).prodMap (measurable_of_finite G)).comp
      (start_triple_observation_measurable t r z)
  let S := p ⁻¹' {(a,b)}
  have hS : MeasurableSet S := hp (measurableSet_singleton _)
  let f (q : X) : ℝ := if q = a then 1 else 0
  let g (q : Y) : ℝ := if q = b then 1 else 0
  have h := start_one_triple_cylinder_test v t r κ L R z hLR hκ hu (f ∘ F) (g ∘ G)
  rw [one_sided_observed_test v t r κ L R z id id (f ∘ F) (g ∘ G)] at h
  simp only [Function.comp_apply,id_eq] at h
  rw [
    ← one_sided_observed_test v t r κ L R z F G f g] at h
  have hF (x : StartOneTriple) :
      f (F (fun j => startOneTripleA x (t j))) * g (G (fun j => startOneTripleB z x (r j))) =
        S.indicator (fun _ => 1) x := by
    rw [Set.indicator_apply]
    have hm : x ∈ S ↔ F (fun j => startOneTripleA x (t j)) = a ∧
        G (fun j => startOneTripleB z x (r j)) = b := by
      simp only [S,p,Set.mem_preimage,Set.mem_singleton_iff,Function.comp_apply,
        Prod.map_apply,startTripleObservation,Prod.mk.injEq]
    simp only [hm,f,g]
    by_cases ha : F (fun j => startOneTripleA x (t j)) = a <;>
      by_cases hb : G (fun j => startOneTripleB z x (r j)) = b <;>
      simp only [ha,hb,true_and,false_and,if_true,if_false,one_mul,mul_one,zero_mul,mul_zero]
  simp only [Function.comp_apply,hF,f,g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at h
  rw [Measure.map_apply hp (measurableSet_singleton _)]
  change startOneTripleMeasure v κ L R S = _
  have hi : (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂startOneTripleMeasure v κ L R) =
      (startOneTripleMeasure v κ L R).real S :=
    integral_indicator_one (μ := startOneTripleMeasure v κ L R) hS
  calc
    _ = ENNReal.ofReal ((startOneTripleMeasure v κ L R).real S) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := congrArg ENNReal.ofReal (hi.symm.trans h)

def startTripleProduct (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ L R : ℝ) :
    Measure (Fin n → StartOneTriple) :=
  Measure.pi fun i => startOneTripleMeasure (v i) κ L R

theorem start_triple_product_observation_atom {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y)
    (a : Fin n → X) (b : Fin n → Y) :
    ((startTripleProduct n v κ L R).map (fun x i => (Prod.map F G ∘ startTripleObservation t r z) (x i)))
      {fun i => (a i,b i)} =
      ∏ i, ENNReal.ofReal (oneSidedObservedJoint (v i) t r κ L R z F G (a i) (b i)) := by
  have hm : Measurable (Prod.map F G ∘ startTripleObservation t r z) :=
    ((measurable_of_finite F).prodMap (measurable_of_finite G)).comp
      (start_triple_observation_measurable t r z)
  unfold startTripleProduct
  rw [Measure.pi_map_pi (f := fun _ => Prod.map F G ∘ startTripleObservation t r z)
    (fun _ => hm.aemeasurable),Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ =>
    start_one_triple_observation_atom (v i) t r κ L R z hLR hκ (hu i) F G (a i) (b i)


def repeatedStateMeasurable {X : Type*} {n : ℕ} : MeasurableSpace (RepeatedStates X n) := ⊤
attribute [local instance] repeatedStateMeasurable
def repeatedStateMeasurableSingleton {X : Type*} {n : ℕ} :
    MeasurableSingletonClass (RepeatedStates X n) := ⟨fun _ => trivial⟩
attribute [local instance] repeatedStateMeasurableSingleton

def startProductRead {ι β X Y : Type*} (n : ℕ) (t : ι → ℝ) (r : β → ℝ) (z : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) (x : Fin n → StartOneTriple) :
    RepeatedStates X n × RepeatedStates Y n :=
  ((repeatedStateCoordinates X n).symm (fun i => F (fun j => startOneTripleA (x i) (t j))),
   (repeatedStateCoordinates Y n).symm (fun i => G (fun j => startOneTripleB z (x i) (r j))))

theorem start_product_read_measurable {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (n : ℕ) (t : ι → ℝ) (r : β → ℝ) (z : ℝ) (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y) :
    Measurable (startProductRead n t r z F G) := by
  have hA (i : Fin n) : Measurable (fun x : Fin n → StartOneTriple =>
      F (fun j => startOneTripleA (x i) (t j))) :=
    (measurable_of_finite F).comp (.of_eval fun j => (start_triple_A_measurable (t j)).comp (measurable_pi_apply i))
  have hB (i : Fin n) : Measurable (fun x : Fin n → StartOneTriple =>
      G (fun j => startOneTripleB z (x i) (r j))) :=
    (measurable_of_finite G).comp (.of_eval fun j => (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i))
  exact ((measurable_of_finite (repeatedStateCoordinates X n).symm).comp (.of_eval hA)).prodMk
    ((measurable_of_finite (repeatedStateCoordinates Y n).symm).comp (.of_eval hB))

theorem start_product_read_atom {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R z : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y)
    (a : RepeatedStates X n) (b : RepeatedStates Y n) :
    ((startTripleProduct n v κ L R).map (startProductRead n t r z F G)).real {(a,b)} =
      repeatedMatrix n (fun i => oneSidedObservedJoint (v i) t r κ L R z F G) a b := by
  let xa := repeatedStateCoordinates X n a
  let yb := repeatedStateCoordinates Y n b
  let P (x : Fin n → StartOneTriple) (i : Fin n) := (Prod.map F G ∘ startTripleObservation t r z) (x i)
  have hP : Measurable P := .of_eval fun i =>
    (((measurable_of_finite F).prodMap (measurable_of_finite G)).comp
      (start_triple_observation_measurable t r z)).comp (measurable_pi_apply i)
  have hpre : (startProductRead n t r z F G) ⁻¹' {(a,b)} = P ⁻¹' {fun i => (xa i,yb i)} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,startProductRead,Prod.mk.injEq,Equiv.symm_apply_eq,
      funext_iff,P,Function.comp_apply,Prod.map_apply,startTripleObservation,xa,yb]
    exact forall_and.symm
  have hN (i : Fin n) (a : X) (b : Y) : 0 ≤ oneSidedObservedJoint (v i) t r κ L R z F G a b := by
    unfold oneSidedObservedJoint
    refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
    have hab := intervalIntegral.integral_nonneg (μ := volume) hLR (f := fun u =>
      if F (observeMark t (e 0) (e 1) u) = a ∧ G (observeMark (fun _ => z) (e 1) (e 0) u) = b
      then (1:ℝ) else 0) (fun u _ => by split <;> norm_num)
    have hbo := intervalIntegral.integral_nonneg (μ := volume) hLR (f := fun u =>
      if F (observeMark t (e 0) (e 0) u) = a ∧ G (observeMark (fun j => z+r j) (e 1) (e 2) u) = b
      then (1:ℝ) else 0) (fun u _ => by split <;> norm_num)
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split <;> first | exact hu i e | exact le_rfl
    · exact mul_nonneg (mul_nonneg hκ (le_max_right _ _)) hab
    · exact mul_nonneg (mul_nonneg hκ (le_max_right _ _)) hbo
  rw [measureReal_def,Measure.map_apply (start_product_read_measurable n t r z F G) (measurableSet_singleton _),
    hpre,← Measure.map_apply hP (measurableSet_singleton _),
    start_triple_product_observation_atom n v t r κ L R z hLR hκ hu F G xa yb,repeated_matrix_coordinates]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hN i _ _),ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun i _ => hN i _ _)]


theorem continuous_start_finite_read_bound {ι β : Type*}
    [Fintype ι] [Fintype β] [Nonempty ι] [Nonempty β] [DecidableEq ι] [DecidableEq β]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (τ κ L R lo hi : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i))
    (f : RepeatedStates (Fin 3 ⊕ NonconstantObservation ι) n → ℝ)
    (g : RepeatedStates (Fin 3 ⊕ NonconstantObservation β) n → ℝ) :
    let μ := startTripleProduct n v κ L R
    let T (z : ℝ) := startProductRead n t r z classifyObservation classifyObservation
    |(∫ x, f (T hi x).1*g (T hi x).2 ∂μ) - ∫ x, f (T lo x).1*g (T lo x).2 ∂μ| ≤
      80*κ*τ*(hi-lo)*Real.sqrt (∫ x, (f (T lo x).1)^2 ∂μ)*
        Real.sqrt (∫ x, (g (T lo x).2)^2 ∂μ) := by
  classical
  letI : MeasurableSpace (Fin 3 ⊕ NonconstantObservation ι) := ⊤
  letI : MeasurableSpace (Fin 3 ⊕ NonconstantObservation β) := ⊤
  letI : MeasurableSingletonClass (Fin 3 ⊕ NonconstantObservation ι) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (Fin 3 ⊕ NonconstantObservation β) := ⟨fun _ => trivial⟩
  let μ := startTripleProduct n v κ L R
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => startOneTripleMeasure (v i) κ L R))
  let T (z : ℝ) := startProductRead n t r z classifyObservation classifyObservation
  let J (z : ℝ) (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R z classifyObservation classifyObservation
  let ν z := μ.map (T z)
  have hp (z : ℝ) : Measurable (T z) := start_product_read_measurable n t r z _ _
  have hu (i : Fin n) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2) :=
    (show 0 ≤ 1-4*κ*τ*(R-L) by linarith).trans
      (start_unmarked_mass_lower (v i) τ κ L R hτ (hv i) hκ hL₀ hR₀ _ _ _)
  have ha z a b : (ν z).real {(a,b)} = repeatedMatrix n (J z) a b :=
    start_product_read_atom n v t r κ L R z (hL.trans (hlohi.trans hR)) hκ hu _ _ a b
  haveI (z : ℝ) : IsFiniteMeasure (ν z) := Measure.isFiniteMeasure_map _ _
  have hmap z (H : RepeatedStates (Fin 3 ⊕ NonconstantObservation ι) n ×
      RepeatedStates (Fin 3 ⊕ NonconstantObservation β) n → ℝ) :
      (∫ x, H (T z x) ∂μ) = ∫ x, H x ∂ν z :=
    (integral_map (hp z).aemeasurable (measurable_of_finite H).aestronglyMeasurable).symm
  have hfg z :
      (∫ x, f (T z x).1*g (T z x).2 ∂μ) =
        ∑ a, ∑ b, repeatedMatrix n (J z) a b*f a*g b := by
    rw [hmap z (fun x => f x.1*g x.2)]
    exact finite_start_measure_pairing (ν z) (repeatedMatrix n (J z)) (ha z) f g
  have hF :
      Real.sqrt (∫ x, (f (T lo x).1)^2 ∂μ) =
        finiteMarginalL2 (repeatedWeight n (fun i a => ∑ b, J lo i a b)) f := by
    rw [hmap lo (fun x => (f x.1)^2)]
    simpa only [repeated_matrix_row_marginal] using
      finite_start_measure_left_moment (ν lo) (repeatedMatrix n (J lo)) (ha lo) f
  have hG :
      Real.sqrt (∫ x, (g (T lo x).2)^2 ∂μ) =
        finiteMarginalL2 (repeatedWeight n (fun i b => ∑ a, J lo i a b)) g := by
    rw [hmap lo (fun x => (g x.2)^2)]
    simpa only [repeated_matrix_col_marginal] using
      finite_start_measure_right_moment (ν lo) (repeatedMatrix n (J lo)) (ha lo) g
  change |(∫ x, f (T hi x).1*g (T hi x).2 ∂μ) - ∫ x, f (T lo x).1*g (T lo x).2 ∂μ| ≤ _
  rw [hfg hi,hfg lo,hF,hG]
  simp_rw [← Finset.sum_sub_distrib,← sub_mul]
  exact one_sided_path_start_bound n v t r τ κ L R lo hi hτ hv hκ hL₀ hR₀ he
    hL hlohi hR hLBO hRBO side hside f g


set_option maxHeartbeats 600000 in
theorem continuous_start_finite_right_marginal {ι β : Type*}
    [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R lo hi : ℝ)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    let μ := startTripleProduct n v κ L R
    μ.map (fun x (j : β) (i : Fin n) => startOneTripleB hi (x i) (r j)) =
      μ.map (fun x (j : β) (i : Fin n) => startOneTripleB lo (x i) (r j)) := by
  classical
  let μ := startTripleProduct n v κ L R
  let T (z : ℝ) := startProductRead n t r z id id
  let J (z : ℝ) (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R z id id
  let ν z := μ.map (T z)
  let W (z : ℝ) := (ν z).map Prod.snd
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => startOneTripleMeasure (v i) κ L R))
  haveI (z : ℝ) : IsFiniteMeasure (ν z) := Measure.isFiniteMeasure_map _ _
  have hp (z : ℝ) : Measurable (T z) := start_product_read_measurable n t r z id id
  have ha z a b : (ν z).real {(a,b)} = repeatedMatrix n (J z) a b :=
    start_product_read_atom n v t r κ L R z (hL.trans (hlohi.trans hR)) hκ hu id id a b
  have hJ (i : Fin n) := (one_sided_observed_marginals (v i) t r κ L R lo hi id id
    hL hlohi hR hLBO hRBO side hside).2
  have hM z b :
      W z {b} = ENNReal.ofReal (repeatedWeight n (fun i b => ∑ a, J z i a b) b) := by
    have hEq : (ν z).real (Prod.snd ⁻¹' {b}) =
        ∑ a, (ν z).real {(a,b)} := by
      simp only [measureReal_def,measure_preimage_snd_singleton_eq_sum,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    change (Measure.map Prod.snd (ν z)) {b} = _
    rw [Measure.map_apply measurable_snd (measurableSet_singleton _),← ENNReal.ofReal_toReal
      (measure_ne_top (ν z) (Prod.snd ⁻¹' {b}))]
    change ENNReal.ofReal ((ν z).real _) = _
    rw [hEq]
    simp only [ha,repeated_matrix_col_marginal]
  have hW : W hi = W lo := by
    apply Measure.ext_of_singleton
    intro b
    rw [hM hi,hM lo]
    have hweight : (fun i b => ∑ a, J hi i a b) = (fun i b => ∑ a, J lo i a b) :=
      funext fun i => funext (hJ i)
    rw [hweight]
  let F (b : RepeatedStates (β → Fin 3) n) (j : β) (i : Fin n) :=
    repeatedStateCoordinates (β → Fin 3) n b i j
  have hF : Measurable F := measurable_of_finite F
  have hpush z : (W z).map F =
      μ.map (fun x (j : β) (i : Fin n) => startOneTripleB z (x i) (r j)) := by
    change ((μ.map (T z)).map Prod.snd).map F = _
    rw [Measure.map_map hF measurable_snd,Measure.map_map (hF.comp measurable_snd) (hp z)]
    apply congrArg (fun k => μ.map k)
    funext x j i
    simp only [Function.comp_apply,T,startProductRead,F,Equiv.apply_symm_apply,id_eq]
  change μ.map (fun x j i => startOneTripleB hi (x i) (r j)) =
    μ.map (fun x j i => startOneTripleB lo (x i) (r j))
  rw [← hpush hi,← hpush lo,hW]


def startPathA {T : Type*} {n : ℕ} (t : T → ℝ) (x : Fin n → StartOneTriple) (j : T) (i : Fin n) :
    Fin 3 := startOneTripleA (x i) (t j)

def startPathB {T : Type*} {n : ℕ} (r : T → ℝ) (z : ℝ) (x : Fin n → StartOneTriple) (j : T) (i : Fin n) :
    Fin 3 := startOneTripleB z (x i) (r j)

private theorem start_path_A_measurable {T : Type*} {n : ℕ} (t : T → ℝ) :
    Measurable (startPathA (n := n) t) :=
  .of_eval fun j => .of_eval fun i => (start_triple_A_measurable (t j)).comp (measurable_pi_apply i)

private theorem start_path_B_measurable {T : Type*} {n : ℕ} (r : T → ℝ) (z : ℝ) :
    Measurable (startPathB (n := n) r z) :=
  .of_eval fun j => .of_eval fun i => (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i)

theorem continuous_start_path_right_marginal {U : Type*}
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (r : U → ℝ) (κ L R lo hi : ℝ)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi) :
    let μ := startTripleProduct n v κ L R
    μ.map (startPathB r hi) = μ.map (startPathB r lo) := by
  classical
  let μ := startTripleProduct n v κ L R
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => startOneTripleMeasure (v i) κ L R))
  haveI : IsFiniteMeasure (μ.map (startPathB r hi)) := Measure.isFiniteMeasure_map _ _
  change μ.map (startPathB r hi) = μ.map (startPathB r lo)
  apply path_measure_eq_of_finite_reads (fun _ => Fin n → Fin 3)
  intro s
  have hs : Measurable (s.restrict (π := fun _ => Fin n → Fin 3)) :=
    .of_eval fun j => measurable_pi_apply j.val
  rw [Measure.map_map hs (start_path_B_measurable r hi),Measure.map_map hs (start_path_B_measurable r lo)]
  exact continuous_start_finite_right_marginal n v (fun _ : Unit => lo) (fun j : s => r j.val)
    κ L R lo hi hκ hu hL hlohi hR (fun j => hLBO j.val) (fun j => hRBO j.val) true (fun _ => le_rfl)

/-- One-sided observation for arbitrary square-integrable tests on
the full paths in the conditional triple experiment. -/
theorem continuous_start_full_path_bound {T U : Type*} [Nonempty T] [Nonempty U]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : T → ℝ) (r : U → ℝ) (τ κ L R lo hi : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    let μ := startTripleProduct n v κ L R
    let A := startPathA t
    let B := startPathB r
    ∀ (f : Lp ℝ 2 (μ.map A)) (g : Lp ℝ 2 (μ.map (B lo))),
      |(∫ x, f (A x)*g (B hi x) ∂μ) - ∫ x, f (A x)*g (B lo x) ∂μ| ≤
        80*κ*τ*(hi-lo)*‖f‖*‖g‖ := by
  classical
  let μ := startTripleProduct n v κ L R
  let A := startPathA (n := n) t
  let B := startPathB (n := n) r
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => startOneTripleMeasure (v i) κ L R))
  have hAm : Measurable A := start_path_A_measurable t
  have hBm z : Measurable (B z) := start_path_B_measurable r z
  haveI : IsFiniteMeasure (μ.map A) := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure (μ.map (B lo)) := Measure.isFiniteMeasure_map _ _
  have hu (i : Fin n) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2) :=
    (show 0 ≤ 1-4*κ*τ*(R-L) by linarith).trans
      (start_unmarked_mass_lower (v i) τ κ L R hτ (hv i) hκ hL₀ hR₀ _ _ _)
  have hA : MeasurePreserving A μ (μ.map A) := ⟨hAm,rfl⟩
  have hB₀ : MeasurePreserving (B lo) μ (μ.map (B lo)) := ⟨hBm lo,rfl⟩
  have hB₁ : MeasurePreserving (B hi) μ (μ.map (B lo)) :=
    ⟨hBm hi, continuous_start_path_right_marginal n v r κ L R lo hi hκ hu hL hlohi hR hLBO hRBO⟩
  change ∀ (f : Lp ℝ 2 (μ.map A)) (g : Lp ℝ 2 (μ.map (B lo))),
    |(∫ x, f (A x)*g (B hi x) ∂μ) - ∫ x, f (A x)*g (B lo x) ∂μ| ≤
      80*κ*τ*(hi-lo)*‖f‖*‖g‖
  intro f g
  refine two_start_path_L2_of_finite_reads (fun _ => Fin n → Fin 3) (fun _ => Fin n → Fin 3)
    (μ.map A) (μ.map (B lo)) μ μ A A (B lo) (B hi) hA hA hB₀ hB₁ _ ?_ f g
  intro s w F G _ _
  let ti (j : Option s) := t (j.elim (Classical.choice ‹Nonempty T›) Subtype.val)
  let ri (j : Option w) := r (j.elim (Classical.choice ‹Nonempty U›) Subtype.val)
  let f₀ (p : RepeatedStates (Fin 3 ⊕ NonconstantObservation (Option s)) n) :=
    F (fun j i => readClassifiedObservation (repeatedStateCoordinates _ n p i) (some j))
  let g₀ (p : RepeatedStates (Fin 3 ⊕ NonconstantObservation (Option w)) n) :=
    G (fun j i => readClassifiedObservation (repeatedStateCoordinates _ n p i) (some j))
  have hside' : (if side then ∀ i, ti i ≤ lo else ∀ i, hi ≤ ti i) := by
    cases side
    · exact fun j => hside _
    · exact fun j => hside _
  have hh := continuous_start_finite_read_bound n v ti ri τ κ L R lo hi hτ hv hκ hL₀ hR₀
    he hL hlohi hR (fun _ => hLBO _) (fun _ => hRBO _) side hside' f₀ g₀
  have hF z x : f₀ (startProductRead n ti ri z classifyObservation classifyObservation x).1 =
      F (s.restrict (A x)) := by
    simp only [f₀,startProductRead,Equiv.apply_symm_apply,read_classified_observation,ti,
      Option.elim_some,Finset.restrict_def,A,startPathA]
    rfl
  have hG z x : g₀ (startProductRead n ti ri z classifyObservation classifyObservation x).2 =
      G (w.restrict (B z x)) := by
    simp only [g₀,startProductRead,Equiv.apply_symm_apply,read_classified_observation,ri,
      Option.elim_some,Finset.restrict_def,B,startPathB]
    rfl
  dsimp only at hh
  simpa only [hF,hG] using hh


end
end WindowMerge
