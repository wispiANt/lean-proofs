module

public import Joined.WindowMerge.ContinuousStartMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

theorem start_one_triple_mark_time_null (v : Fin 3 → ℝ) (κ L R u : ℝ)
    (j : Fin 3) (hj : j ≠ 0) :
    startOneTripleMeasure v κ L R {x | x.2.1 = j ∧ x.2.2 = u} = 0 := by
  let S : Set StartOneTriple := {x | x.2.1 = j ∧ x.2.2 = u}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
  have hEach (e : StartLetters) (i : Fin 3) :
      ((startBranchMeasure L R i).map (startBranchEmbedding e i)) S = 0 := by
    have hm : Measurable (startBranchEmbedding e i) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hS]
    by_cases h : i = j
    · subst i
      change startBranchMeasure L R j {x | j = j ∧ x = u} = _
      simp only [true_and,ofPred_eq_eq_singleton,startBranchMeasure,show tripleFirst = (0:Fin 3) by decide,hj,ite_false]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (show (volume : Measure ℝ) {u} = 0 from Real.volume_singleton).le) bot_le
    · have hpre : startBranchEmbedding e i ⁻¹' S = ∅ := by
        ext x
        simp only [S,mem_preimage,startBranchEmbedding,mem_setOf_eq,h,false_and,mem_empty_iff_false]
      rw [hpre,measure_empty]
  change startOneTripleMeasure v κ L R S = _
  unfold startOneTripleMeasure
  rw [← Measure.sum_fintype,Measure.sum_apply _ hS,tsum_fintype]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Measure.sum_fintype,Measure.sum_apply _ hS,tsum_fintype]
  simp only [scaleContinuousMarks,smul_apply,smul_eq_mul,hEach,mul_zero,Finset.sum_const_zero]

def startOneTripleAStrict (x : StartOneTriple) (t : ℝ) : Fin 3 :=
  let e := x.1
  let i := x.2.1
  let u := x.2.2
  if i = tripleSecond ∧ u < t then e tripleSecond else e tripleFirst

def startOneTripleBStrict (z : ℝ) (x : StartOneTriple) (t : ℝ) : Fin 3 :=
  let e := x.1
  let i := x.2.1
  let u := x.2.2
  if i = tripleSecond ∧ u < z then e tripleFirst else if i = tripleThird ∧ u < z+t then e tripleThird else e tripleSecond

theorem start_one_triple_A_strict_ae (v : Fin 3 → ℝ) (κ L R t : ℝ) :
    (fun x => startOneTripleAStrict x t) =ᵐ[startOneTripleMeasure v κ L R]
      (fun x => startOneTripleA x t) := by
  have h : ∀ᵐ x ∂startOneTripleMeasure v κ L R, ¬(x.2.1 = 1 ∧ x.2.2 = t) := by
    rw [ae_iff]
    simpa only [not_not] using start_one_triple_mark_time_null v κ L R t 1 (by decide)
  filter_upwards [h] with ⟨e,i,u⟩ hx
  change ¬(i = 1 ∧ u = t) at hx
  have he : (i = 1 ∧ u < t) ↔ (i = 1 ∧ u ≤ t) := by
    exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 (fun he => hx ⟨h.1,he⟩)⟩⟩
  simp only [startOneTripleAStrict,startOneTripleA,
    show tripleSecond = (1:Fin 3) by decide,show tripleFirst = (0:Fin 3) by decide,he]

private theorem start_one_triple_B_strict_ae (v : Fin 3 → ℝ) (κ L R z t : ℝ) :
    (fun x => startOneTripleBStrict z x t) =ᵐ[startOneTripleMeasure v κ L R]
      (fun x => startOneTripleB z x t) := by
  have h (j : Fin 3) (u : ℝ) (hj : j ≠ 0) :
      ∀ᵐ x ∂startOneTripleMeasure v κ L R, ¬(x.2.1 = j ∧ x.2.2 = u) := by
    rw [ae_iff]
    simpa only [not_not] using start_one_triple_mark_time_null v κ L R u j hj
  filter_upwards [h 1 z (by decide),h 2 (z+t) (by decide)] with ⟨e,i,u⟩ h₁ h₂
  change ¬(i = 1 ∧ u = z) at h₁
  change ¬(i = 2 ∧ u = z+t) at h₂
  have he (j : Fin 3) (s : ℝ) (h : ¬(i = j ∧ u = s)) :
      (i = j ∧ u < s) ↔ (i = j ∧ u ≤ s) :=
    ⟨fun h => ⟨h.1,h.2.le⟩,fun h' => ⟨h'.1,lt_of_le_of_ne h'.2 (fun he => h ⟨h'.1,he⟩)⟩⟩
  simp only [startOneTripleBStrict,startOneTripleB,show tripleFirst = (0:Fin 3) by decide,
    show tripleSecond = (1:Fin 3) by decide,show tripleThird = (2:Fin 3) by decide,he 1 z h₁,he 2 (z+t) h₂]

def startPathAStrict {T : Type*} {n : ℕ} (t : T → ℝ) (x : Fin n → StartOneTriple) (j : T) (i : Fin n) :
    Fin 3 := startOneTripleAStrict (x i) (t j)

def startPathBStrict {T : Type*} {n : ℕ} (r : T → ℝ) (z : ℝ) (x : Fin n → StartOneTriple) (j : T) (i : Fin n) :
    Fin 3 := startOneTripleBStrict z (x i) (r j)

theorem start_A_strict_measurable (t : ℝ) : Measurable (fun x => startOneTripleAStrict x t) := by
  have hE (i : Fin 3) : Measurable (fun x : StartOneTriple => x.1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp measurable_fst
  exact (hE 1).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
    (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)) (hE 0)

theorem start_B_strict_measurable (z t : ℝ) :
    Measurable (fun x => startOneTripleBStrict z x t) := by
  have hE (i : Fin 3) : Measurable (fun x : StartOneTriple => x.1 i) :=
    (measurable_of_finite (fun e : StartLetters => e i)).comp measurable_fst
  exact (hE 0).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
    (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const))
    ((hE 2).ite ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)) (hE 1))

private theorem map_eq_of_ae_path_coordinates {T Ω : Type*} {X : T → Type*}
    [MeasurableSpace Ω] [∀ t, MeasurableSpace (X t)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F G : Ω → ∀ t, X t)
    (hmF : Measurable F) (hmG : Measurable G)
    (h : ∀ j, ∀ᵐ x ∂μ, F x j = G x j) : μ.map F = μ.map G := by
  haveI : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map _ _
  apply path_measure_eq_of_finite_reads X
  intro s
  have hs : Measurable (s.restrict (π := X)) := .of_eval fun j => measurable_pi_apply j.val
  rw [Measure.map_map hs hmF,Measure.map_map hs hmG]
  apply Measure.map_congr
  have hh : ∀ᵐ x ∂μ, ∀ j : s, F x j = G x j :=
    Filter.eventually_all.2 fun j => h j
  exact hh.mono fun _ hx => funext hx

set_option maxHeartbeats 1200000 in
theorem strict_start_joint_path_law_eq {T U : Type*}
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : T → ℝ) (r : U → ℝ) (κ L R z : ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2)) :
    let μ := startTripleProduct n v κ L R
    μ.map (fun x => (startPathAStrict t x,startPathBStrict r z x)) =
      μ.map (fun x => (startPathA t x,startPathB r z x)) := by
  let μ := startTripleProduct n v κ L R
  letI (i : Fin n) := start_one_triple_probability (v i) κ L R hLR hκ (hu i)
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi fun i => startOneTripleMeasure (v i) κ L R))
  let F (x : Fin n → StartOneTriple) := Sum.elim (startPathAStrict t x) (startPathBStrict r z x)
  let G (x : Fin n → StartOneTriple) := Sum.elim (startPathA t x) (startPathB r z x)
  have hmF : Measurable F := .of_eval fun j => .of_eval fun i => by
    cases j with
    | inl j => exact (start_A_strict_measurable (t j)).comp (measurable_pi_apply i)
    | inr j => exact (start_B_strict_measurable z (r j)).comp (measurable_pi_apply i)
  have hmG : Measurable G := .of_eval fun j => .of_eval fun i => by
    cases j with
    | inl j => exact (start_triple_A_measurable (t j)).comp (measurable_pi_apply i)
    | inr j => exact (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i)
  have hPoint (j : T ⊕ U) (i : Fin n) : ∀ᵐ x ∂μ, F x j i = G x j i := by
    have p : MeasurePreserving (fun x : Fin n → StartOneTriple => x i) μ
        (startOneTripleMeasure (v i) κ L R) :=
      measurePreserving_eval (fun h => startOneTripleMeasure (v h) κ L R) i
    cases j with
    | inl j =>
      change ∀ᵐ x ∂μ, startOneTripleAStrict (x i) (t j) = startOneTripleA (x i) (t j)
      exact p.quasiMeasurePreserving.ae (start_one_triple_A_strict_ae (v i) κ L R (t j))
    | inr j =>
      change ∀ᵐ x ∂μ, startOneTripleBStrict z (x i) (r j) = startOneTripleB z (x i) (r j)
      exact p.quasiMeasurePreserving.ae (start_one_triple_B_strict_ae (v i) κ L R z (r j))
  have hMap : μ.map F = μ.map G :=
    map_eq_of_ae_path_coordinates μ F G hmF hmG
      (fun j => (Filter.eventually_all.2 (hPoint j)).mono fun _ hx => funext hx)
  let P (x : T ⊕ U → Fin n → Fin 3) :=
    (fun j => x (Sum.inl j),fun j => x (Sum.inr j))
  have hmP : Measurable P :=
    (Measurable.of_eval fun j => measurable_pi_apply (Sum.inl j)).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j))
  change μ.map (P ∘ F) = μ.map (P ∘ G)
  rw [← Measure.map_map hmP hmF,← Measure.map_map hmP hmG,hMap]


private theorem start_read_integral_eq_of_joint_map {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (A A' : Ω → X) (B B' : Ω → Y)
    (hA : Measurable A) (hB : Measurable B) (hA' : Measurable A') (hB' : Measurable B')
    (h : μ.map (fun x => (A' x,B' x)) = μ.map (fun x => (A x,B x)))
    (f : X → ℝ) (g : Y → ℝ)
    (hf : AEStronglyMeasurable f (μ.map A)) (hg : AEStronglyMeasurable g (μ.map B)) :
    (∫ x, f (A' x)*g (B' x) ∂μ) = ∫ x, f (A x)*g (B x) ∂μ := by
  let P (x : Ω) := (A x,B x)
  let P' (x : Ω) := (A' x,B' x)
  have hp : Measurable P := hA.prodMk hB
  have hp' : Measurable P' := hA'.prodMk hB'
  have h₁ : MeasurePreserving Prod.fst (μ.map P) (μ.map A) :=
    ⟨measurable_fst,Measure.map_map measurable_fst hp⟩
  have h₂ : MeasurePreserving Prod.snd (μ.map P) (μ.map B) :=
    ⟨measurable_snd,Measure.map_map measurable_snd hp⟩
  have hfg : AEStronglyMeasurable (fun x : X × Y => f x.1*g x.2) (μ.map P) :=
    (hf.comp_quasiMeasurePreserving h₁.quasiMeasurePreserving).mul
      (hg.comp_quasiMeasurePreserving h₂.quasiMeasurePreserving)
  have hfg' : AEStronglyMeasurable (fun x : X × Y => f x.1*g x.2) (μ.map P') := h.symm ▸ hfg
  exact (integral_map hp'.aemeasurable hfg').symm.trans
    ((congrArg (fun σ : Measure (X × Y) => ∫ x, f x.1*g x.2 ∂σ) h).trans (integral_map hp.aemeasurable hfg))

theorem strict_continuous_start_full_path_bound {T U : Type*} [Nonempty T] [Nonempty U]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : T → ℝ) (r : U → ℝ) (τ κ L R lo hi : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    let μ := startTripleProduct n v κ L R
    let A := startPathA t
    let B := startPathB r
    let A' := startPathAStrict t
    let B' := startPathBStrict r
    ∀ (f : Lp ℝ 2 (μ.map A)) (g : Lp ℝ 2 (μ.map (B lo))),
      |(∫ x, f (A' x)*g (B' hi x) ∂μ) - ∫ x, f (A' x)*g (B' lo x) ∂μ| ≤
        80*κ*τ*(hi-lo)*‖f‖*‖g‖ := by
  dsimp only
  intro f g
  have hu (i : Fin n) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2) :=
    (show 0 ≤ 1-4*κ*τ*(R-L) by linarith).trans
      (start_unmarked_mass_lower (v i) τ κ L R hτ (hv i) hκ hL₀ hR₀ _ _ _)
  let μ := startTripleProduct n v κ L R
  let A := startPathA (n := n) t
  let B := startPathB (n := n) r
  let A' := startPathAStrict (n := n) t
  let B' := startPathBStrict (n := n) r
  have hA : Measurable A := .of_eval fun j => .of_eval fun i =>
    (start_triple_A_measurable (t j)).comp (measurable_pi_apply i)
  have hB z : Measurable (B z) := .of_eval fun j => .of_eval fun i =>
    (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i)
  have hA' : Measurable A' := .of_eval fun j => .of_eval fun i =>
    (start_A_strict_measurable (t j)).comp (measurable_pi_apply i)
  have hB' z : Measurable (B' z) := .of_eval fun j => .of_eval fun i =>
    (start_B_strict_measurable z (r j)).comp (measurable_pi_apply i)
  have hMap (z : ℝ) :
      μ.map (fun x => (A' x,B' z x)) = μ.map (fun x => (A x,B z x)) :=
    strict_start_joint_path_law_eq n v t r κ L R z (hL.trans (hlohi.trans hR)) hκ hu
  have hright : μ.map (B hi) = μ.map (B lo) :=
    continuous_start_path_right_marginal n v r κ L R lo hi hκ hu hL hlohi hR hLBO hRBO
  have hg : AEStronglyMeasurable g (μ.map (B hi)) := hright.symm ▸ Lp.aestronglyMeasurable g
  change |(∫ x, f (A' x)*g (B' hi x) ∂μ)-(∫ x, f (A' x)*g (B' lo x) ∂μ)| ≤ _
  rw [start_read_integral_eq_of_joint_map μ A A' (B hi) (B' hi) hA (hB hi) hA' (hB' hi) (hMap hi)
      f g (Lp.aestronglyMeasurable f) hg,
    start_read_integral_eq_of_joint_map μ A A' (B lo) (B' lo) hA (hB lo) hA' (hB' lo) (hMap lo)
      f g (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)]
  exact continuous_start_full_path_bound n v t r τ κ L R lo hi hτ hv hκ hL₀ hR₀ he
    hL hlohi hR hLBO hRBO side hside f g


end
end WindowMerge
