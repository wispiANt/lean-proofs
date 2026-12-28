module

public import Joined.WindowMerge.StrictStartPath
public import Joined.WindowPair.GoodMarks

@[expose] public section

/-! The start model of 13.4 and the signed marks agree on one triple: a mark at a time `t ≤ 0`
of the start model is a negative mark at `-t`, seen from the order at time zero. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- The letters at time zero and the signed marks of a triple of the start model. -/
noncomputable def signedStart (u : ℝ) (x : StartOneTriple) :
    StartLetters × ((ℝ × ℝ) × (ℝ × ℝ)) :=
  if x.2.1 = 1 then
    (if 0 < x.2.2 then (x.1,((x.2.2,u+1),noMark u))
      else (x.1*Equiv.swap 0 1,((u+1,-x.2.2),noMark u)))
  else if x.2.1 = 2 then
    (if 0 < x.2.2 then (x.1,(noMark u,(x.2.2,u+1)))
      else (x.1*Equiv.swap 1 2,(noMark u,(u+1,-x.2.2))))
  else (x.1,(noMark u,noMark u))

/-- The letter in the row `A` at time `t`. -/
noncomputable def letterA (σ : StartLetters) (w : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) : Fin 3 :=
  if Moved w.1 t then σ 1 else σ 0

/-- The letter in the row `B`, with the first mark read at `s` and the second at `z`. -/
noncomputable def letterB (σ : StartLetters) (w : (ℝ × ℝ) × (ℝ × ℝ)) (s z : ℝ) : Fin 3 :=
  if Moved w.1 s then σ 0 else if Moved w.2 z then σ 2 else σ 1

theorem moved_pos {u a t : ℝ} (ht : |t| ≤ u) (ha : 0 < a) : Moved (a,u+1) t ↔ a < t := by
  have := abs_le.mp ht
  unfold Moved
  split_ifs with h
  · rfl
  · exact iff_of_false (by dsimp only; linarith) (by linarith)

theorem moved_neg {u a t : ℝ} (ht : |t| ≤ u) (ha : a ≤ 0) : ¬Moved (u+1,-a) t ↔ a < t := by
  have := abs_le.mp ht
  unfold Moved
  split_ifs with h
  · exact iff_of_true (by dsimp only; linarith) (by linarith)
  · dsimp only; constructor <;> intro h' <;> first | linarith | (intro h''; linarith)

theorem strictA_eq (x : StartOneTriple) (t : ℝ) : startOneTripleAStrict x t =
    if x.2.1 = 1 ∧ x.2.2 < t then x.1 1 else x.1 0 := rfl

theorem strictB_eq (x : StartOneTriple) (s r : ℝ) : startOneTripleBStrict s x r =
    if x.2.1 = 1 ∧ x.2.2 < s then x.1 0 else if x.2.1 = 2 ∧ x.2.2 < s+r then x.1 2 else x.1 1 :=
  rfl

theorem signedStart_A {u t : ℝ} (ht : |t| ≤ u) (x : StartOneTriple) :
    letterA (signedStart u x).1 (signedStart u x).2 t = startOneTripleAStrict x t := by
  obtain ⟨e,i,a⟩ := x
  have h₀ := not_moved_noMark ht
  fin_cases i
  · simp [signedStart,letterA,strictA_eq,h₀]
  · rcases lt_or_ge 0 a with ha|ha
    · simp only [signedStart,letterA,strictA_eq,ha,if_true]
      simp [moved_pos ht ha]
    · simp only [signedStart,letterA,strictA_eq,not_lt.mpr ha,if_false,if_true]
      by_cases h : a < t
      · simp [(moved_neg ht ha).mpr h,h]
      · simp [not_not.mp (mt (moved_neg ht ha).mp h),h]
  · rcases lt_or_ge 0 a with ha|ha
    · simp [signedStart,letterA,strictA_eq,ha,h₀]
    · have h1 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      simp [signedStart,letterA,strictA_eq,not_lt.mpr ha,h₀,h1]

theorem signedStart_B {u s r : ℝ} (hs : |s| ≤ u) (hr : |s+r| ≤ u) (x : StartOneTriple) :
    letterB (signedStart u x).1 (signedStart u x).2 s (s+r) = startOneTripleBStrict s x r := by
  obtain ⟨e,i,a⟩ := x
  have h₀ := not_moved_noMark hs
  have h₁ := not_moved_noMark hr
  fin_cases i
  · simp [signedStart,letterB,strictB_eq,h₀,h₁]
  · have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rcases lt_or_ge 0 a with ha|ha
    · simp only [signedStart,letterB,strictB_eq,ha,if_true]
      simp [moved_pos hs ha,h₁]
    · simp only [signedStart,letterB,strictB_eq,not_lt.mpr ha,if_false,if_true]
      by_cases h : a < s
      · simp [(moved_neg hs ha).mpr h,h,h₁]
      · simp [not_not.mp (mt (moved_neg hs ha).mp h),h]
  · rcases lt_or_ge 0 a with ha|ha
    · simp only [signedStart,letterB,strictB_eq,ha,if_true]
      simp [moved_pos hr ha,h₀]
    · simp only [signedStart,letterB,strictB_eq,not_lt.mpr ha,if_false,if_true]
      by_cases h : a < s+r
      · simp [(moved_neg hr ha).mpr h,h,h₀]
      · simp [not_not.mp (mt (moved_neg hr ha).mp h),h,h₀]

theorem signedStart_measurable (u : ℝ) : Measurable (signedStart u) := by
  have hE (τ : StartLetters) : Measurable fun x : StartOneTriple => x.1*τ :=
    (measurable_of_finite fun e : StartLetters => e*τ).comp measurable_fst
  have ht : Measurable fun x : StartOneTriple => x.2.2 := measurable_snd.comp measurable_snd
  have hi : Measurable fun x : StartOneTriple => x.2.1 := measurable_fst.comp measurable_snd
  have h₀ : MeasurableSet {x : StartOneTriple | 0 < x.2.2} := measurableSet_lt measurable_const ht
  unfold signedStart
  refine Measurable.ite (hi (measurableSet_singleton 1)) (Measurable.ite h₀ ?_ ?_)
    (Measurable.ite (hi (measurableSet_singleton 2)) (Measurable.ite h₀ ?_ ?_) ?_)
  · exact measurable_fst.prodMk ((ht.prodMk measurable_const).prodMk measurable_const)
  · exact (hE _).prodMk ((measurable_const.prodMk ht.neg).prodMk measurable_const)
  · exact measurable_fst.prodMk (measurable_const.prodMk (ht.prodMk measurable_const))
  · exact (hE _).prodMk (measurable_const.prodMk (measurable_const.prodMk ht.neg))
  · exact measurable_fst.prodMk measurable_const

theorem lintegral_reflect {u : ℝ} (hu : 0 ≤ u) (G P : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioc (-u) u, if 0 < t then P t else G (-t)) =
      (∫⁻ t in Set.Ioc 0 u, P t)+∫⁻ t in Set.Ioc 0 u, G t := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : -u ≤ 0) hu,
    lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun t h h' => by
      exact absurd h'.1 (not_lt.mpr h.2)),add_comm]
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => if_pos ht.1
  · rw [setLIntegral_congr_fun (g := fun t => G (-t)) measurableSet_Ioc
      fun t ht => if_neg (not_lt.mpr ht.2)]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding G (Set.Ico 0 u)
    have e : Neg.neg ⁻¹' Set.Ico (0:ℝ) u = Set.Ioc (-u) 0 := by
      ext t; simp only [Set.mem_preimage,Set.mem_Ico,Set.mem_Ioc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [e] at h
    rw [h]
    exact setLIntegral_congr Ico_ae_eq_Ioc

theorem triple_lintegral (v : Fin 3 → ℝ) (κ u : ℝ) (x y z : Fin 3)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂tripleLaw v κ u x y z =
      ENNReal.ofReal (κ*max (v x-v y) 0)*(∫⁻ t in Set.Ioc 0 u, F ((t,u+1),noMark u))+
      ENNReal.ofReal (κ*max (v y-v x) 0)*(∫⁻ t in Set.Ioc 0 u, F ((u+1,t),noMark u))+
      (ENNReal.ofReal (κ*max (v y-v z) 0)*(∫⁻ t in Set.Ioc 0 u, F (noMark u,(t,u+1)))+
      ENNReal.ofReal (κ*max (v z-v y) 0)*∫⁻ t in Set.Ioc 0 u, F (noMark u,(u+1,t)))+
      ENNReal.ofReal (1-κ*max (v x-v y) 0*u-κ*max (v y-v x) 0*u-κ*max (v y-v z) 0*u-
        κ*max (v z-v y) 0*u)*F (noMark u,noMark u) := by
  have m₁ : Measurable (fun x : ℝ => (x,u+1)) := measurable_id.prodMk measurable_const
  have m₂ : Measurable (fun x : ℝ => (u+1,x)) := measurable_const.prodMk measurable_id
  have mL : Measurable (fun x : ℝ × ℝ => (x,(u+1,u+1))) := measurable_id.prodMk measurable_const
  have mR : Measurable (fun x : ℝ × ℝ => ((u+1,u+1),x)) := measurable_const.prodMk measurable_id
  have e (a b : Fin 3) : -v a- -v b = v b-v a := by ring
  unfold tripleLaw continuousSignedEdgesLaw signedEdgeFire scaleContinuousMarks noMark
  simp only [e,lintegral_add_measure,lintegral_smul_measure,lintegral_map hF mL,lintegral_map hF mR,
    lintegral_map (hF.comp mL) m₁,lintegral_map (hF.comp mL) m₂,lintegral_map (hF.comp mR) m₁,
    lintegral_map (hF.comp mR) m₂,lintegral_dirac' _ hF,smul_eq_mul,Function.comp_def]
  have hL : Measurable fun a : ℝ × ℝ => F (a,(u+1,u+1)) := hF.comp mL
  have hR : Measurable fun a : ℝ × ℝ => F ((u+1,u+1),a) := hF.comp mR
  rw [lintegral_map hL m₁,lintegral_map hL m₂,lintegral_map hR m₁,lintegral_map hR m₂]

theorem start_lintegral (v : Fin 3 → ℝ) (κ L R : ℝ) {F : StartOneTriple → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x, F x ∂startOneTripleMeasure v κ L R =
      ∑ e : StartLetters, ENNReal.ofReal (1/6)*(
        ENNReal.ofReal (startUnmarkedMass v κ L R (e 0) (e 1) (e 2))*F (e,0,0)+
        ENNReal.ofReal (κ*max (v (e 0)-v (e 1)) 0)*(∫⁻ t in Set.Ioc L R, F (e,1,t))+
        ENNReal.ofReal (κ*max (v (e 1)-v (e 2)) 0)*∫⁻ t in Set.Ioc L R, F (e,2,t)) := by
  have hc : (Fintype.card StartLetters : ℝ) = 6 := by
    rw [Fintype.card_perm,Fintype.card_fin]; norm_num [Nat.factorial]
  have m (e : StartLetters) (i : Fin 3) : Measurable (startBranchEmbedding e i) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have w (X : ℝ) : ENNReal.ofReal (X/6) = ENNReal.ofReal (1/6)*ENNReal.ofReal X := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  unfold startOneTripleMeasure scaleContinuousMarks
  rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun e _ => ?_
  rw [lintegral_finsetSum_measure,Fin.sum_univ_three]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_map hF (m e _)]
  have e₀ : startBranchWeight v κ L R e 0 = startUnmarkedMass v κ L R (e 0) (e 1) (e 2)/6 := by
    rw [← hc]; rfl
  have e₁ : startBranchWeight v κ L R e 1 = κ*max (v (e 0)-v (e 1)) 0/6 := by rw [← hc]; rfl
  have e₂ : startBranchWeight v κ L R e 2 = κ*max (v (e 1)-v (e 2)) 0/6 := by rw [← hc]; rfl
  have f₀ : startBranchMeasure L R 0 = Measure.dirac 0 := rfl
  have f₁ : startBranchMeasure L R 1 = volume.restrict (Set.Ioc L R) := rfl
  have f₂ : startBranchMeasure L R 2 = volume.restrict (Set.Ioc L R) := rfl
  have g₀ : Measurable fun a => F (startBranchEmbedding e 0 a) := hF.comp (m e 0)
  rw [e₀,e₁,e₂,f₀,f₁,f₂,w (startUnmarkedMass _ _ _ _ _ _ _),w (κ*max (v (e 0)-v (e 1)) 0),
    w (κ*max (v (e 1)-v (e 2)) 0),lintegral_dirac' _ g₀]
  simp only [startBranchEmbedding]
  ring

/-- The start model is the uniform order at time zero with the signed marks. -/
theorem signed_start_lintegral (v : Fin 3 → ℝ) (κ : ℝ) {u : ℝ} (hu : 0 ≤ u)
    {F : StartLetters × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (signedStart u x) ∂startOneTripleMeasure v κ (-u) u =
      ∑ σ : StartLetters, ENNReal.ofReal (1/6)*
        ∫⁻ w, F (σ,w) ∂tripleLaw v κ u (σ 0) (σ 1) (σ 2) := by
  rw [start_lintegral v κ (-u) u (F := fun x => F (signedStart u x))
    (hF.comp (signedStart_measurable u))]
  have hσ (σ : StartLetters) : Measurable fun w => F (σ,w) := hF.comp measurable_prodMk_left
  simp only [triple_lintegral v κ u _ _ _ (hσ _),← mul_sum]
  congr 1
  have r₀ (e : StartLetters) : signedStart u (e,0,0) = (e,(noMark u,noMark u)) := by
    simp [signedStart]
  have r₁ (e : StartLetters) (t : ℝ) : F (signedStart u (e,1,t)) =
      if 0 < t then F (e,((t,u+1),noMark u)) else
        F (e*Equiv.swap 0 1,((u+1,-t),noMark u)) := by
    unfold signedStart; split_ifs <;> simp_all
  have i₁ (e : StartLetters) := lintegral_reflect hu
    (fun s => F (e*Equiv.swap 0 1,((u+1,s),noMark u))) fun t => F (e,((t,u+1),noMark u))
  have r₂ (e : StartLetters) (t : ℝ) : F (signedStart u (e,2,t)) =
      if 0 < t then F (e,(noMark u,(t,u+1))) else
        F (e*Equiv.swap 1 2,(noMark u,(u+1,-t))) := by
    unfold signedStart; split_ifs <;> simp_all
  have i₂ (e : StartLetters) := lintegral_reflect hu
    (fun s => F (e*Equiv.swap 1 2,(noMark u,(u+1,s)))) fun t => F (e,(noMark u,(t,u+1)))
  have m (e : StartLetters) : startUnmarkedMass v κ (-u) u (e 0) (e 1) (e 2) =
      1-κ*max (v (e 0)-v (e 1)) 0*u-κ*max (v (e 1)-v (e 0)) 0*u-κ*max (v (e 1)-v (e 2)) 0*u-
        κ*max (v (e 2)-v (e 1)) 0*u := by unfold startUnmarkedMass; ring
  have h₁ := Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 3) 1)) fun σ : StartLetters =>
    ENNReal.ofReal (κ*max (v (σ 1)-v (σ 0)) 0)*
      ∫⁻ t in Set.Ioc 0 u, F (σ,((u+1,t),noMark u))
  have h₂ := Equiv.sum_comp (Equiv.mulRight (Equiv.swap (1 : Fin 3) 2)) fun σ : StartLetters =>
    ENNReal.ofReal (κ*max (v (σ 2)-v (σ 1)) 0)*
      ∫⁻ t in Set.Ioc 0 u, F (σ,(noMark u,(u+1,t)))
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h₁ h₂
  simp only [r₀,r₁,r₂,i₁,i₂,m,mul_add,sum_add_distrib,h₁,h₂]
  abel

end WindowPair
