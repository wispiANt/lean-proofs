module

public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.SharedCutoff

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

private theorem relative_letter_order (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hx : x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0))
    (s t u : ℝ) (hst : s ≤ t) :
    startOneTripleBStrict s x u = startOneTripleBStrict t x (s+u-t) ∨
      v (startOneTripleBStrict s x u) < v (startOneTripleBStrict t x (s+u-t)) := by
  by_cases h : x.2.1 = tripleSecond ∧ x.2.2 < s
  · simp [startOneTripleBStrict,h.1,h.2,h.2.trans_le hst]
  by_cases h' : x.2.1 = tripleSecond ∧ x.2.2 < t
  · right
    have he : x.2.1 ≠ tripleThird := h'.1 ▸ (by decide : tripleSecond ≠ tripleThird)
    simp only [startOneTripleBStrict,ite_eq_right h,ite_eq_left h',he,false_and,ite_false]
    exact hx h'.1
  left
  simp only [startOneTripleBStrict,ite_eq_right h,ite_eq_right h',show t+(s+u-t)=s+u by ring]

private theorem shifted_cutoff_order (P : ℝ → ℝ → Prop) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hm : ∀ s t u, s ≤ t → P s u → P t (s+u-t)) :
    Monotone (fun s => s+parentClipCutoff (P (max a (min s b))) c d) := by
  intro s t hst
  let x := max a (min s b)
  let y := max a (min t b)
  have hxy : x ≤ y := max_le_max le_rfl (min_le_min hst le_rfl)
  have hdiff : y-x ≤ t-s := by
    have hk : min t b-min s b ≤ t-s := by
      simp only [min_def]; split_ifs <;> linarith
    unfold x y
    simp only [max_def]; split_ifs <;> linarith
  let T := parentClipCutoff (P y) c d
  have hlo : c ≤ T := (parent_clip_cutoff_mem _ _ _ hcd).1
  change s+parentClipCutoff (P x) c d ≤ t+T
  rw [← le_sub_iff_add_le']
  apply csSup_le ⟨c,Or.inl rfl⟩
  rintro u (h|⟨hu,hp⟩)
  · change u = c at h; linarith
  by_cases h : c ≤ x+u-y
  · have h' : x+u-y ≤ T := le_csSup
      (show BddAbove ({c} ∪ {z | z ∈ Icc c d ∧ P y z}) from
        ⟨d,by rintro z (hz|hz); exact (mem_singleton_iff.mp hz).le.trans hcd; exact hz.1.2⟩)
      (Or.inr ⟨⟨h,by linarith [hu.2]⟩,hm x y u hxy hp⟩)
    linarith
  linarith
set_option maxHeartbeats 1600000 in
theorem relative_cutoff_law {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1) (hw₀ : ∀ r, 0 ≤ w r)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (B : (r : I) → (Fin (n r+1) → Fin 3) → Prop)
    (ha : L ≤ a) (hb : b ≤ R) (hc : L ≤ a+c) (hd : b+d ≤ R)
    (ha₀ : a ≤ 0) (hb₀ : 0 ≤ b) (hcd : c ≤ d) (hκ : 0 ≤ κ)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
    (hB : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → B r x → B r y) :
    let Ω (r : I) := Fin (n r+1) → StartOneTriple
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (v r i) κ L R)
    let ζ := finitePathMixture w ν
    let P (x : Sigma Ω) (s t : ℝ) := B x.1 (fun i => startOneTripleBStrict s (x.2 i) t)
    let Y (x : Sigma Ω) (s : ℝ) := parentClipCutoff (P x (max a (min s b))) c d
    (∀ᵐ x ∂ζ, Monotone (fun s => s+Y x s)) ∧
      (∀ s, Measurable (fun x => Y x s)) ∧
      (∀ s, ζ.map (fun x => Y x s) = ζ.map (fun x => Y x 0)) := by
  intro Ω ν ζ P Y
  have hab := ha₀.trans hb₀
  have hLR := ha.trans (hab.trans hb)
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (startOneTripleMeasure (v r i) κ L R) :=
    start_one_triple_probability _ κ L R hLR hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob w ν hw₀ hw
  have hm (s : ℝ) : Measurable (fun x => Y x s) := (measurable_sigma_path_iff _).2 fun r =>
    ((actual_clip_pair_measurable (B r) (B r) a b c d hab hcd).2
      (fun _ => max a (min s b)) measurable_const).2
  refine ⟨?_,hm,?_⟩
  · let good (x : Sigma Ω) := ∀ i, (x.2 i).2.1 = tripleSecond →
        v x.1 i ((x.2 i).1 1) < v x.1 i ((x.2 i).1 0)
    have hg : ∀ᵐ x ∂ζ, good x := by
      unfold ζ finitePathMixture
      rw [Measure.ae_sum_iff]
      intro r
      refine Measure.ae_smul_measure ?_ _
      have hgm : MeasurableSet {x | good x} := by
        apply measurableSet_setOfPred.2
        apply (measurable_sigma_path_iff _).2
        intro j
        dsimp only [good]
        apply Measurable.forall
        intro i
        have h (u : Fin 3) : Measurable (fun x : Ω j => v j i ((x i).1 u)) :=
          (measurable_of_finite (fun e : StartLetters => v j i (e u))).comp
            (measurable_fst.comp (measurable_pi_apply i))
        exact (Measurable.eq_const (measurable_fst.comp
          (measurable_snd.comp (measurable_pi_apply i))) tripleSecond).imp
          (measurableSet_setOfPred.mp (measurableSet_lt (h 1) (h 0)))
      rw [ae_map_iff (measurable_sigma_mk_path r).aemeasurable hgm]
      dsimp only [good]
      rw [Filter.eventually_all]
      exact fun i => (measurePreserving_eval (fun j => startOneTripleMeasure (v r j) κ L R) i).quasiMeasurePreserving.ae
        ((start_strict_gap_ae (v r i) κ L R).mono fun _ h => h.1)
    filter_upwards [hg] with x hx
    exact shifted_cutoff_order (P x) a b c d hab hcd (fun s t u h =>
      hB x.1 _ _ (fun i => relative_letter_order _ _ (hx i) s t u h))
  classical
  have htail (z : ℝ) (hz : z ∈ Ioc c d) (s : ℝ) :
      measuredCutoffTail ζ (fun x => Y x s) z =
        ∑ r, w r*(∫ x, if B r (fun i => startOneTripleBStrict a (x i) z) then (1:ℝ) else 0 ∂ν r) := by
    rw [path_mixture_tail w ν hw₀ hw _ (hm s) z]
    refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
    let t := max a (min s b)
    have ht : a ≤ t := le_max_left _ _
    have ht' : t ≤ b := max_le hab (min_le_right _ _)
    let g (y) := if B r y then (1:ℝ) else 0
    refine Eq.trans ?_ (strict_B_relative_mean_eq _ (v r) g κ L R a t z hκ (hu r)
      ha ht (ht'.trans hb) (by linarith [hz.1]) (by linarith [hz.2])).symm
    have hg : ∀ᵐ y ∂ν r, ∀ i : Fin (n r+1),
        ((y i).2.1 = tripleThird → v r i ((y i).1 2) < v r i ((y i).1 1)) := by
      rw [Filter.eventually_all]
      exact fun i => (measurePreserving_eval (fun j => startOneTripleMeasure (v r j) κ L R) i).quasiMeasurePreserving.ae
        ((start_strict_gap_ae (v r i) κ L R).mono fun _ h => h.2)
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    have hz' : z ≤ Y ⟨r,y⟩ s ↔ B r (fun i => startOneTripleBStrict t (y i) z) := by
      apply strict_read_cutoff_iff (fun i => (y i).2.2-t)
        (fun u => B r (fun i => startOneTripleBStrict t (y i) u)) c d z hz
      · exact fun _ _ h => hB r _ _ (fun i => strict_B_antitone _ _ (hy i) _ h)
      intro u hu
      have he' (i : Fin (n r+1)) : (y i).2.2 < t+u ↔ (y i).2.2 < t+z := by
        simpa only [sub_lt_iff_lt_add',add_comm] using hu i
      simp only [startOneTripleBStrict,he']
    simp only [hz',g]
  intro s
  apply Measure.ext_of_Ici
  intro z
  rw [Measure.map_apply (hm s) measurableSet_Ici,Measure.map_apply (hm 0) measurableSet_Ici]
  by_cases hz : z ∈ Ioc c d
  · exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
      ((htail z hz s).trans (htail z hz 0).symm)
  congr 1
  ext x
  have hy (u) : Y x u ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hcd
  change z ≤ Y x s ↔ z ≤ Y x 0
  simp only [mem_Ioc,not_and] at hz
  by_cases h : c < z
  · exact iff_of_false (fun e => hz h (e.trans (hy s).2)) (fun e => hz h (e.trans (hy 0).2))
  exact iff_of_true ((le_of_not_gt h).trans (hy s).1) ((le_of_not_gt h).trans (hy 0).1)
end
end WindowMerge
