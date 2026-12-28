module

public import Joined.WindowMerge.ChronologicalOrientationProduct
public import Joined.WindowMerge.ContinuousSignedEdges
public import Joined.WindowMerge.ContinuousStartMeasure

@[expose] public section

open MeasureTheory Set WindowMerge
open scoped BigOperators ENNReal

namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero


abbrev Edge := (ℝ × ℝ) × (ℝ × ℝ)

def noMark (u : ℝ) : ℝ × ℝ := (u+1,u+1)

def swAB : StartLetters := Equiv.swap 0 1
def swBO : StartLetters := Equiv.swap 1 2

/-- One mark in the window, relative to the order at time zero. -/
def edgeMark (u t : ℝ) : ℝ × ℝ :=
  if t < -u then noMark u else if t < 0 then (u+1,-t) else if t ≤ u then (t,u+1) else noMark u

/-- The order at time zero and the marks in the window `[-u,u]`. -/
def toEdges (u : ℝ) (x : StartOneTriple) : StartLetters × Edge :=
  if x.2.1 = 1 then ((if x.2.2 < 0 then swAB.trans x.1 else x.1),(edgeMark u x.2.2,noMark u))
  else if x.2.1 = 2 then ((if x.2.2 < 0 then swBO.trans x.1 else x.1),(noMark u,edgeMark u x.2.2))
  else (x.1,(noMark u,noMark u))

theorem edgeMark_measurable (u : ℝ) : Measurable (edgeMark u) := by
  unfold edgeMark
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio
    (measurable_const.prodMk measurable_neg) (Measurable.ite measurableSet_Iic
      (measurable_id.prodMk measurable_const) measurable_const))

theorem toEdges_measurable (u : ℝ) : Measurable (toEdges u) := by
  have h (f : StartLetters → StartLetters) :
      Measurable fun x : StartOneTriple => if x.2.2 < 0 then f x.1 else x.1 :=
    Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
      ((measurable_of_finite f).comp measurable_fst) measurable_fst
  have hm := (edgeMark_measurable u).comp
    (measurable_snd.comp measurable_snd : Measurable fun x : StartOneTriple => x.2.2)
  have hi (j : Fin 3) : MeasurableSet {x : StartOneTriple | x.2.1 = j} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  unfold toEdges
  exact Measurable.ite (hi 1) ((h swAB.trans).prodMk (hm.prodMk measurable_const))
    (Measurable.ite (hi 2) ((h swBO.trans).prodMk (measurable_const.prodMk hm))
      (measurable_fst.prodMk measurable_const))

/-- The marks of a triple with values `w` in the order at time zero, with rate `κ`. -/
def edgesLaw (w : Fin 3 → ℝ) (κ u : ℝ) : Measure Edge :=
  continuousSignedEdgesLaw (κ*max (w 0-w 1) 0) (κ*max (w 1-w 0) 0) (κ*max (w 1-w 2) 0)
    (κ*max (w 2-w 1) 0) u

theorem lintegral_scale {X : Type*} [MeasurableSpace X] (a : ℝ) (μ : Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂scaleContinuousMarks a μ = ENNReal.ofReal a*∫⁻ x, f x ∂μ := by
  unfold scaleContinuousMarks; rw [lintegral_smul_measure,smul_eq_mul]

theorem fire_lintegral (p q u : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂signedEdgeFire p q u = ENNReal.ofReal p*(∫⁻ t in Ioc 0 u, f (t,u+1))+
      ENNReal.ofReal q*∫⁻ t in Ioc 0 u, f (u+1,t) := by
  unfold signedEdgeFire
  have h₁ : Measurable fun x : ℝ => (x,u+1) := measurable_id.prodMk measurable_const
  have h₂ : Measurable fun x : ℝ => (u+1,x) := measurable_const.prodMk measurable_id
  rw [lintegral_add_measure,lintegral_scale,lintegral_scale,lintegral_map hf h₁,lintegral_map hf h₂]

theorem edges_lintegral (p q r s u : ℝ) {f : Edge → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂continuousSignedEdgesLaw p q r s u =
      (ENNReal.ofReal p*(∫⁻ t in Ioc 0 u, f ((t,u+1),noMark u))+
        ENNReal.ofReal q*∫⁻ t in Ioc 0 u, f ((u+1,t),noMark u))+
      (ENNReal.ofReal r*(∫⁻ t in Ioc 0 u, f (noMark u,(t,u+1)))+
        ENNReal.ofReal s*∫⁻ t in Ioc 0 u, f (noMark u,(u+1,t)))+
      ENNReal.ofReal (1-p*u-q*u-r*u-s*u)*f (noMark u,noMark u) := by
  unfold continuousSignedEdgesLaw
  have h₁ : Measurable fun x : ℝ × ℝ => (x,noMark u) := measurable_id.prodMk measurable_const
  have h₂ : Measurable fun x : ℝ × ℝ => (noMark u,x) := measurable_const.prodMk measurable_id
  change ∫⁻ x, f x ∂((signedEdgeFire p q u).map (fun x => (x,noMark u)) +
    (signedEdgeFire r s u).map (fun x => (noMark u,x)) +
    scaleContinuousMarks (1-p*u-q*u-r*u-s*u) (Measure.dirac (noMark u,noMark u))) = _
  rw [lintegral_add_measure,lintegral_add_measure,lintegral_scale,lintegral_dirac' _ hf,
    lintegral_map hf h₁,lintegral_map hf h₂,
    fire_lintegral _ _ _ (f := fun x => f (x,noMark u)) (hf.comp h₁),
    fire_lintegral _ _ _ (f := fun x => f (noMark u,x)) (hf.comp h₂)]

/-- The integral over the time of one mark. -/
theorem mark_lintegral {u L : ℝ} (hu : 0 ≤ u) (hL : u ≤ L) {f g : ℝ × ℝ → ℝ≥0∞} :
    ∫⁻ t in Ioc (-L) L, (if t < 0 then g (edgeMark u t) else f (edgeMark u t)) =
      ENNReal.ofReal (L-u)*g (noMark u)+(∫⁻ t in Ioc 0 u, g (u+1,t))+
        ((∫⁻ t in Ioc 0 u, f (t,u+1))+ENNReal.ofReal (L-u)*f (noMark u)) := by
  set F : ℝ → ℝ≥0∞ := fun t => if t < 0 then g (edgeMark u t) else f (edgeMark u t) with hF
  have e₁ : ∫⁻ t in Ioc (-L) (-u), F t = ENNReal.ofReal (L-u)*g (noMark u) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := -L) (b := -u)).symm]
    rw [setLIntegral_congr_fun (g := fun _ => g (noMark u)) measurableSet_Ioo fun t ht => ?_]
    · rw [setLIntegral_const,Real.volume_Ioo,mul_comm]; congr 2; ring
    · have h₁ : t < -u := ht.2
      have h₂ : t < 0 := by linarith
      simp only [hF,h₂,ite_true,edgeMark,h₁]
  have e₂ : ∫⁻ t in Ioc (-u) 0, F t = ∫⁻ t in Ioc 0 u, g (u+1,t) := by
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := -u) (b := (0:ℝ))).symm,
      setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := u)).symm,
      ← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 u
    · have h₁ : -t ∈ Ioo (-u) 0 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      rw [indicator_of_mem ht,indicator_of_mem h₁]
      have h₂ : ¬(-t < -u) := by linarith [ht.2]
      have h₃ : -t < 0 := h₁.2
      simp only [hF,h₃,ite_true,edgeMark,h₂,ite_false,neg_neg]
    · have h₁ : -t ∉ Ioo (-u) 0 := fun h => ht ⟨by linarith [h.2],by linarith [h.1]⟩
      rw [indicator_of_notMem ht,indicator_of_notMem h₁]
  have e₃ : ∫⁻ t in Ioc 0 u, F t = ∫⁻ t in Ioc 0 u, f (t,u+1) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h₁ : ¬(t < 0) := not_lt.mpr ht.1.le
    have h₂ : ¬(t < -u) := not_lt.mpr (by linarith [ht.1])
    simp only [hF,h₁,h₂,ite_false,edgeMark,ht.2,ite_true]
  have e₄ : ∫⁻ t in Ioc u L, F t = ENNReal.ofReal (L-u)*f (noMark u) := by
    rw [setLIntegral_congr_fun (g := fun _ => f (noMark u)) measurableSet_Ioc fun t ht => ?_]
    · rw [setLIntegral_const,Real.volume_Ioc,mul_comm]
    · have h₀ : u < t := ht.1
      have h₁ : ¬(t < 0) := not_lt.mpr (by linarith)
      have h₂ : ¬(t < -u) := not_lt.mpr (by linarith)
      have h₃ : ¬(t ≤ u) := not_le.mpr h₀
      simp only [hF,h₁,h₂,h₃,ite_false,edgeMark]
  rw [← Ioc_union_Ioc_eq_Ioc (show -L ≤ -u by linarith) (show -u ≤ L by linarith),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc (show -u ≤ 0 by linarith) (show 0 ≤ L by linarith),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc hu hL,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),e₁,e₂,e₃,e₄]
  ring

theorem start_lintegral (v : Fin 3 → ℝ) (κ L : ℝ) {f : StartOneTriple → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂startOneTripleMeasure v κ (-L) L =
      ∑ e : StartLetters, (ENNReal.ofReal (startUnmarkedMass v κ (-L) L (e 0) (e 1) (e 2)/6)*
        f (e,0,0)+ENNReal.ofReal (κ*max (v (e 0)-v (e 1)) 0/6)*(∫⁻ t in Ioc (-L) L, f (e,1,t))+
        ENNReal.ofReal (κ*max (v (e 1)-v (e 2)) 0/6)*∫⁻ t in Ioc (-L) L, f (e,2,t)) := by
  have hc : (Fintype.card StartLetters:ℝ) = 6 := by
    rw [Fintype.card_perm,Fintype.card_fin]; norm_num [Nat.factorial]
  unfold startOneTripleMeasure
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hm (i : Fin 3) : Measurable (startBranchEmbedding e i) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_scale,lintegral_map hf (hm _),Fin.sum_univ_three]
  simp only [startBranchWeight,startBranchMeasure,startBranchEmbedding,hc,
    show tripleFirst = (0:Fin 3) from rfl,show tripleSecond = (1:Fin 3) from rfl,
    show tripleThird = (2:Fin 3) from rfl,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,ite_true,ite_false]
  rw [lintegral_dirac' (0:ℝ) (f := fun t => f (e,0,t)) (hf.comp (hm 0))]

theorem swAB_apply : swAB 0 = 1 ∧ swAB 1 = 0 ∧ swAB 2 = 2 := by unfold swAB; decide
theorem swBO_apply : swBO 0 = 0 ∧ swBO 1 = 2 ∧ swBO 2 = 1 := by unfold swBO; decide

theorem sum_swap (π : StartLetters) (hπ : π.trans π = 1) (f : StartLetters → ℝ≥0∞) :
    ∑ e : StartLetters, f (π.trans e) = ∑ e, f e := by
  have h : Function.Involutive fun e : StartLetters => π.trans e := fun e => by
    change π.trans (π.trans e) = e
    rw [← Equiv.trans_assoc,hπ]; rfl
  exact h.bijective.sum_comp f

/-- The coefficients of the unmarked triples. -/
theorem unmarked_coeff {w0 a b c e L u : ℝ} (h : 0 ≤ w0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hL : 0 ≤ L-u) (hw : w0 = 1-L*(a+c)-L*(b+e)) (P M P' M' N : ℝ≥0∞) :
    ENNReal.ofReal (w0/6)*N+ENNReal.ofReal (a/6)*(P+ENNReal.ofReal (L-u)*N)+
        ENNReal.ofReal (b/6)*(ENNReal.ofReal (L-u)*N+M)+
        (ENNReal.ofReal (c/6)*(P'+ENNReal.ofReal (L-u)*N)+
          ENNReal.ofReal (e/6)*(ENNReal.ofReal (L-u)*N+M')) =
      ENNReal.ofReal (1/6)*((ENNReal.ofReal a*P+ENNReal.ofReal b*M)+
        (ENNReal.ofReal c*P'+ENNReal.ofReal e*M')+
          ENNReal.ofReal (1-a*u-b*u-c*u-e*u)*N) := by
  have k (x : ℝ) : ENNReal.ofReal (x/6) = ENNReal.ofReal (1/6)*ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hN : ENNReal.ofReal (1-a*u-b*u-c*u-e*u) = ENNReal.ofReal w0+
      ENNReal.ofReal a*ENNReal.ofReal (L-u)+ENNReal.ofReal b*ENNReal.ofReal (L-u)+
      ENNReal.ofReal c*ENNReal.ofReal (L-u)+ENNReal.ofReal e*ENNReal.ofReal (L-u) := by
    rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_mul he,← ENNReal.ofReal_add,← ENNReal.ofReal_add,← ENNReal.ofReal_add,
      ← ENNReal.ofReal_add]
    · congr 1; rw [hw]; ring
    all_goals positivity
  rw [k,k a,k b,k c,k e,hN]
  ring

/-- **One triple.** The start law on `[-L,L]` seen in `[-u,u]`. -/
theorem triple_law (v : Fin 3 → ℝ) {κ L u : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hL : u ≤ L)
    (hw : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ (-L) L (e 0) (e 1) (e 2))
    {G : StartLetters × Edge → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (toEdges u x) ∂startOneTripleMeasure v κ (-L) L =
      ∑ ρ : StartLetters, ENNReal.ofReal (1/6)*∫⁻ y, G (ρ,y) ∂edgesLaw (fun i => v (ρ i)) κ u := by
  refine (start_lintegral v κ L (hG.comp (toEdges_measurable u))).trans ?_
  have g₁ (ρ : StartLetters) : Measurable fun y : Edge => G (ρ,y) :=
    hG.comp (measurable_const.prodMk measurable_id)
  let N (ρ : StartLetters) : ℝ≥0∞ := G (ρ,(noMark u,noMark u))
  let P (ρ : StartLetters) : ℝ≥0∞ := ∫⁻ t in Ioc 0 u, G (ρ,((t,u+1),noMark u))
  let M (ρ : StartLetters) : ℝ≥0∞ := ∫⁻ t in Ioc 0 u, G (ρ,((u+1,t),noMark u))
  let P' (ρ : StartLetters) : ℝ≥0∞ := ∫⁻ t in Ioc 0 u, G (ρ,(noMark u,(t,u+1)))
  let M' (ρ : StartLetters) : ℝ≥0∞ := ∫⁻ t in Ioc 0 u, G (ρ,(noMark u,(u+1,t)))
  let l : ℝ≥0∞ := ENNReal.ofReal (L-u)
  have i₁ (e : StartLetters) : ∫⁻ t in Ioc (-L) L, (G ∘ toEdges u) (e,1,t) =
      (l*N (swAB.trans e)+M (swAB.trans e))+(P e+l*N e) := by
    have h := mark_lintegral hu hL (f := fun y => G (e,(y,noMark u)))
      (g := fun y => G (swAB.trans e,(y,noMark u)))
    rw [← h]
    refine lintegral_congr fun t => ?_
    simp only [Function.comp,toEdges,ite_true]
    split_ifs <;> rfl
  have i₂ (e : StartLetters) : ∫⁻ t in Ioc (-L) L, (G ∘ toEdges u) (e,2,t) =
      (l*N (swBO.trans e)+M' (swBO.trans e))+(P' e+l*N e) := by
    have h := mark_lintegral hu hL (f := fun y => G (e,(noMark u,y)))
      (g := fun y => G (swBO.trans e,(noMark u,y)))
    rw [← h]
    refine lintegral_congr fun t => ?_
    simp only [Function.comp,toEdges,show (2 : Fin 3) ≠ 1 by decide,ite_false,ite_true]
    split_ifs <;> rfl
  have i₀ (e : StartLetters) : (G ∘ toEdges u) (e,0,0) = N e := by
    simp only [Function.comp,toEdges,show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
      ite_false]; rfl
  simp only [i₀,i₁,i₂]
  let a (ρ : StartLetters) : ℝ := κ*max (v (ρ 0)-v (ρ 1)) 0
  let b (ρ : StartLetters) : ℝ := κ*max (v (ρ 1)-v (ρ 0)) 0
  let c (ρ : StartLetters) : ℝ := κ*max (v (ρ 1)-v (ρ 2)) 0
  let d (ρ : StartLetters) : ℝ := κ*max (v (ρ 2)-v (ρ 1)) 0
  have hab (ρ : StartLetters) : a (swAB.trans ρ) = b ρ := by
    simp only [a,b,Equiv.trans_apply,swAB_apply.1,swAB_apply.2.1]
  have hcd (ρ : StartLetters) : c (swBO.trans ρ) = d ρ := by
    simp only [c,d,Equiv.trans_apply,swBO_apply.2.1,swBO_apply.2.2]
  have s₁ : ∑ e, ENNReal.ofReal (a e/6)*(l*N (swAB.trans e)+M (swAB.trans e)) =
      ∑ e, ENNReal.ofReal (b e/6)*(l*N e+M e) := by
    rw [← sum_swap swAB (by unfold swAB; decide)
      fun e => ENNReal.ofReal (b e/6)*(l*N e+M e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hab,← Equiv.trans_assoc,show swAB.trans swAB = 1 by unfold swAB; decide]; rfl
  have s₂ : ∑ e, ENNReal.ofReal (c e/6)*(l*N (swBO.trans e)+M' (swBO.trans e)) =
      ∑ e, ENNReal.ofReal (d e/6)*(l*N e+M' e) := by
    rw [← sum_swap swBO (by unfold swBO; decide)
      fun e => ENNReal.ofReal (d e/6)*(l*N e+M' e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hcd,← Equiv.trans_assoc,show swBO.trans swBO = 1 by unfold swBO; decide]; rfl
  have hr (ρ : StartLetters) : ∫⁻ y, G (ρ,y) ∂edgesLaw (fun i => v (ρ i)) κ u =
      (ENNReal.ofReal (a ρ)*P ρ+ENNReal.ofReal (b ρ)*M ρ)+
        (ENNReal.ofReal (c ρ)*P' ρ+ENNReal.ofReal (d ρ)*M' ρ)+
          ENNReal.ofReal (1-a ρ*u-b ρ*u-c ρ*u-d ρ*u)*N ρ := edges_lintegral _ _ _ _ _ (g₁ ρ)
  simp only [hr]
  have h₀ (x y : ℝ) : 0 ≤ κ*max (x-y) 0 := mul_nonneg hκ (le_max_right _ _)
  calc _ = (∑ e, ENNReal.ofReal (a e/6)*(l*N (swAB.trans e)+M (swAB.trans e)))+
        (∑ e, ENNReal.ofReal (c e/6)*(l*N (swBO.trans e)+M' (swBO.trans e)))+
        ∑ e, (ENNReal.ofReal (startUnmarkedMass v κ (-L) L (e 0) (e 1) (e 2)/6)*N e+
          ENNReal.ofReal (a e/6)*(P e+l*N e)+ENNReal.ofReal (c e/6)*(P' e+l*N e)) := by
        rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [a,c]; ring
    _ = _ := by
        rw [s₁,s₂,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← unmarked_coeff (hw ρ) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (sub_nonneg.mpr hL)
          (by unfold startUnmarkedMass; ring)]
        ring

end
end GainNodes
