module
public import Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace OrderGap
open MeasureTheory Filter Topology
variable {n h k : ℕ}

/-- The linear consequence of the block inequality is stable under
sums of laws and under entrywise limits. -/
def Diagonal (P : Pattern n → ℝ) : Prop :=
  ∀ {h k : ℕ} (e : Split n h k) {A B : Set (Flag h k)}, MeasurableSet A → MeasurableSet B →
    ∀ (aa : Extension e A A) (bb : Extension e B B) (ab : Extension e A B),
    2 * (∑ w ∈ ab.words, P w) ≤ (∑ w ∈ aa.words, P w) + ∑ w ∈ bb.words, P w

theorem diagonal_add {P Q : Pattern n → ℝ} (p : Diagonal P) (q : Diagonal Q) :
    Diagonal (fun w => P w + Q w) := by
  intro h k e A B a b aa bb ab
  simp only [Finset.sum_add_distrib]
  linarith only [p e a b aa bb ab, q e a b aa bb ab]

theorem joint_diag (μ : Measure Point) [IsProbabilityMeasure μ] {A B : Set (Flag h k)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    let ρ := (iid h μ).prod ((iid k μ).prod (iid k μ))
    2 * ρ.real (joint A B) ≤ ρ.real (joint A A) + ρ.real (joint B B) := by
  intro ρ
  have cs := joint_cs (iid h μ) (iid k μ) ha hb
  apply (sq_le_sq₀ (by exact mul_nonneg (by norm_num) measureReal_nonneg)
    (add_nonneg measureReal_nonneg measureReal_nonneg)).mp
  nlinarith only [cs,sq_nonneg (ρ.real (joint A A) - ρ.real (joint B B))]

def law (n : ℕ) (μ : Measure Point) (w : Pattern n) := (iid n μ).real (cell w)

theorem law_diag (n : ℕ) (μ : Measure Point) [IsProbabilityMeasure μ] (hl : LineNull μ) :
    Diagonal (law n μ) := by
  intro h k e A B a b aa bb ab
  unfold law
  rw [← extension_mass μ e hl a b ab, ← extension_mass μ e hl a a aa,
    ← extension_mass μ e hl b b bb]
  exact joint_diag μ a b

theorem contrast (hn : 2^88 ≤ n) (P : Pattern n → ℝ) (diag : Diagonal P)
    (nonneg : ∀ w, 0 ≤ P w) (pos : ∃ p : Drawing n, Simple p ∧ 0 < P (word p)) :
    ∃ p q : Drawing n, Simple p ∧ Simple q ∧
      2*n*((n : ℝ)^((n : ℝ)/30))*P (word q) < P (word p) := by
  classical
  let s := Finset.univ.filter (existsWord (n := n))
  obtain ⟨x,hx,xx⟩ := pos
  have mem (w) : w ∈ s ↔ existsWord w := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hs := (mem _).mpr (show existsWord (word x) from ⟨x,hx,rfl⟩)
  obtain ⟨a, ha, up⟩ := s.exists_max_image P ⟨_,hs⟩
  obtain ⟨b, hb, lo⟩ := s.exists_min_image P ⟨_,hs⟩
  obtain ⟨p, hp, rfl⟩ := (mem a).mp ha
  obtain ⟨q, hq, rfl⟩ := (mem b).mp hb
  refine ⟨p,q,hp,hq,?_⟩
  have pu := xx.trans_le (up _ hs)
  rcases (nonneg (word q)).eq_or_lt with h0|hl
  · rw [← h0, mul_zero]
    exact pu
  let k := (n+1)/10
  let h := n-2*k
  let r := k/4
  let m := h-6*k
  obtain ⟨hn',hm1,hm2,hh,hnk,hr,hr'⟩ := padding n hn
  let e : Split n h k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let v : Layout h k m := Fintype.equivOfCardEq (by
    simp only [Corner,Center,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    omega)
  obtain ⟨H,hc,hg⟩ := anchors_exist v (by omega) (by omega)
  let f := fun b => (H,center (k := k) b)
  let aa := fun b => extensions e (f b) (f b)
  let ab := extensions e (f false) (f true)
  have upper (b : Bool) : (∑ w ∈ (aa b).words, P w) ≤ (8*h : ℝ)^k * P (word p) := by
    have le : ((aa b).words.card : ℝ) ≤ (8*h : ℝ)^k := by
      exact_mod_cast equal_bound e ⟨0,by omega⟩ (hg b).1
    have t := (aa b).words.sum_le_card_nsmul P (P (word p))
      (fun w hw => up _ ((mem w).mpr ((aa b).real _ hw)))
    rw [nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right le pu.le)
  have lower : ((r : ℝ)+1)^(2*(k-r))*P (word q) ≤ ∑ w ∈ ab.words, P w := by
    have le : ((r : ℝ)+1)^(2*(k-r)) ≤ ab.words.card := by
      exact_mod_cast mixed_bound e v (by omega) (show r ≤ k by omega) (by omega) H hc
        (fun b => (hg b).2)
    have t := ab.words.card_nsmul_le_sum P (P (word q))
      (fun w hw => lo _ ((mem w).mpr (ab.real _ hw)))
    rw [nsmul_eq_mul] at t
    exact (mul_le_mul_of_nonneg_right le hl.le).trans t
  have d := diag e (flag_meas _) (flag_meas _) (aa false) (aa true) ab
  have g := strict_count_gap hn hnk hh hr hr'
  change 2 * (n : ℝ) * (n : ℝ)^((n : ℝ)/30) * (8*h : ℝ)^k < ((r : ℝ)+1)^(2*(k-r)) at g
  by_contra! small
  linarith only [d,lower,upper true,upper false,mul_lt_mul_of_pos_right g hl,
    mul_le_mul_of_nonneg_left small (show 0 ≤ (8*h : ℝ)^k by positivity)]

def mirror (a : Point) : Point := (a.2,a.1)
def reverseEvent (T : Set (Drawing n)) : Set (Drawing n) :=
  T ∪ (fun q => mirror ∘ q) ⁻¹' T

theorem mirror_det (a b c : Point) : det (mirror a) (mirror b) (mirror c) = -det a b c := by
  unfold det mirror
  simp only
  ring

theorem mirror_null (μ : Measure Point) (h : LineNull μ) : LineNull (μ.map mirror) := by
  have me : Measurable mirror := measurable_swap
  intro a b ne
  have hm : MeasurableSet {c | det a b c = 0} := by
    apply measurableSet_eq_fun _ measurable_const
    unfold det
    fun_prop
  rw [Measure.map_apply me hm]
  have inj : Function.Injective mirror := Prod.swap_injective
  refine measure_mono_null ?_ (h _ _ (inj.ne ne))
  intro c hc
  change det a b (mirror c) = 0 at hc
  change det (mirror a) (mirror b) (mirror (mirror c)) = 0
  rw [mirror_det,hc,neg_zero]

theorem reverse_meas (p : Drawing n) : MeasurableSet (reverseEvent (orbit p)) := by
  refine (measurable_orbit p).union ((measurable_orbit p).preimage ?_)
  exact measurable_pi_iff.mpr fun i => measurable_swap.comp (measurable_pi_apply i)

theorem reversal_gap (n : ℕ) (hn : 2^88 ≤ n) (μ : Measure Point)
    [IsProbabilityMeasure μ] (hμ : LineNull μ) :
    ∃ T U : Set (Drawing n), Realizable T ∧ Realizable U ∧ reverseEvent T ≠ reverseEvent U ∧
      (iid n μ).real (reverseEvent T) >
        (n : ℝ)^((n : ℝ)/30) * (iid n μ).real (reverseEvent U) := by
  let ν := μ.map mirror
  have me : Measurable mirror := measurable_swap
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff me.aemeasurable).mpr inferInstance
  have pm : MeasurePreserving (fun p : Drawing n => mirror ∘ p) (iid n μ) (iid n ν) :=
    measurePreserving_pi (fun _ => μ) (fun _ => ν) (f := fun _ => mirror) (fun _ => ⟨me,rfl⟩)
  let P := fun w => law n μ w + law n ν w
  have pos : ∃ x : Drawing n, Simple x ∧ 0 < P (word x) := by
    obtain ⟨x,hx,pp⟩ := positive_orbit μ n hμ
    rw [orbit_mass] at pp
    exact ⟨x,hx,add_pos_of_pos_of_nonneg (pos_of_mul_pos_right pp (by positivity))
      measureReal_nonneg⟩
  obtain ⟨p,q,hp,hq,big⟩ := contrast hn P
    (diagonal_add (law_diag n μ hμ) (law_diag n ν (mirror_null μ hμ)))
    (fun _ => add_nonneg measureReal_nonneg measureReal_nonneg) pos
  let R := fun x : Drawing n => (iid n μ).real (reverseEvent (orbit x))
  have bounds (x : Drawing n) : R x ≤ (labels x).card * P (word x) ∧
      (labels x).card * P (word x) ≤ 2*R x := by
    unfold P law
    rw [mul_add, ← orbit_mass, ← orbit_mass,
      ← pm.measureReal_preimage (measurable_orbit x).nullMeasurableSet]
    rw [two_mul]
    exact ⟨measureReal_union_le _ _, add_le_add (measureReal_mono Set.subset_union_left)
      (measureReal_mono Set.subset_union_right)⟩
  let F := (n : ℝ)^((n : ℝ)/30)
  have hf : 1 ≤ F := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have nf : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have np : (n.factorial : ℝ) ≤ n * ((labels p).card : ℝ) := by
    exact_mod_cast (label_count hp (by omega)).1
  have nq : ((labels q).card : ℝ) ≤ n.factorial := by exact_mod_cast (label_count hq (by omega)).2
  have nn (x : Drawing n) : 0 ≤ P (word x) := add_nonneg measureReal_nonneg measureReal_nonneg
  have g : F*R q < R p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(n : ℝ) by positivity)
    calc
      _ ≤ 2*(n : ℝ) * (F * ((n.factorial : ℝ) * P (word q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((bounds q).1.trans (mul_le_mul_of_nonneg_right nq (nn q))) (by linarith)) (by positivity)
      _ = (n.factorial : ℝ) * (2*n*F*P (word q)) := by ring
      _ < (n.factorial : ℝ) * P (word p) :=
        mul_lt_mul_of_pos_left big (by exact_mod_cast Nat.factorial_pos n)
      _ ≤ _ := (mul_le_mul_of_nonneg_right np (nn p)).trans (by
        rw [mul_assoc, mul_comm 2, mul_assoc]
        exact mul_le_mul_of_nonneg_left (bounds p).2 nf.le)
  refine ⟨_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,?_,g⟩
  intro e
  unfold R at g
  rw [e] at g
  exact g.not_ge (le_mul_of_one_le_left measureReal_nonneg hf)

/-- A finite simple support of size N with its uniform law. -/
structure Empirical where
  N : ℕ
  points : Drawing N
  simple : Simple points
  μ : Measure Point
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Set.range points
  weight : ∀ i, μ.real {points i} = 1 / (N : ℝ)

attribute [instance] Empirical.prob

theorem collision_pair (d : Empirical) (i j : Fin n) (ne : i ≠ j) :
    (iid n d.μ).real {p | p i = p j} = 1 / (d.N : ℝ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
    let E := {z : Point × Drawing n | z.2 a = z.1}
    have hm : MeasurableSet E := measurableSet_eq_fun (by fun_prop) measurable_fst
    have h : (iid (n+1) d.μ).real {p | p (j.succAbove a) = p j} =
        (d.μ.prod (iid n d.μ)).real E :=
      (measurePreserving_piFinSuccAbove (fun _ => d.μ) j).measureReal_preimage hm.nullMeasurableSet
    rw [h,measureReal_def,Measure.prod_apply_symm hm]
    have ae : ∀ᵐ p ∂iid n d.μ, p a ∈ Set.range d.points :=
      (measurePreserving_eval (fun _ => d.μ) a).quasiMeasurePreserving.ae d.support
    have eq : (fun p => d.μ ((fun x => (x,p)) ⁻¹' E)) =ᵐ[iid n d.μ]
        fun _ => ENNReal.ofReal (1/(d.N : ℝ)) := by
      filter_upwards [ae] with p hp
      obtain ⟨l,hl⟩ := hp
      have e : (fun x => (x,p)) ⁻¹' E = {d.points l} := by
        ext x
        change p a = x ↔ x = d.points l
        rw [hl,eq_comm]
      rw [e,← d.weight l,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [lintegral_congr_ae eq,lintegral_const,measure_univ,mul_one,ENNReal.toReal_ofReal (by positivity)]

def badPair (s : Finset (Fin n)) : Set (Drawing n) :=
  {p | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p i = p j}

theorem collision (d : Empirical) (n : ℕ) :
    (iid n d.μ).real {p | ¬ Simple p} ≤ (n.choose 2 : ℝ) / d.N := by
  let s := Finset.univ.powersetCard 2 (α := Fin n)
  have pair (u : Finset (Fin n)) (hu : u ∈ s) :
      (iid n d.μ).real (badPair u) ≤ 1 / (d.N : ℝ) := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
    rw [← collision_pair d i j hij]
    refine measureReal_mono ?_
    rintro p ⟨a, ha,b,hb,ne,eq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    change p i = p j
    grind
  have ae : ∀ᵐ p ∂iid n d.μ, ∀ i, p i ∈ Set.range d.points :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ => d.μ) i).quasiMeasurePreserving.ae d.support
  have eq : {p | ¬ Simple p} =ᵐ[iid n d.μ] ⋃ u ∈ s, badPair u := by
    filter_upwards [ae] with p hp
    simp only [Set.mem_iUnion]
    constructor
    · intro bad
      by_cases inj : Function.Injective p
      · exfalso
        apply bad
        refine ⟨inj,?_⟩
        choose f hf using hp
        have hi : Function.Injective f := fun a b e =>
          inj ((hf a).symm.trans ((congrArg d.points e).trans (hf b)))
        intro i j l a b c
        rw [← hf i,← hf j,← hf l]
        exact d.simple.2 _ _ _ (hi.ne a) (hi.ne b) (hi.ne c)
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨i,j,hij,ne⟩ := inj
      exact ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ne]⟩,
        i,by simp,j,by simp,ne,hij⟩
    rintro ⟨u,_,i,_,j,_,ne,hij⟩ h
    exact ne (h.1 hij)
  rw [measureReal_congr eq]
  refine (measureReal_biUnion_finset_le s badPair).trans
    ((s.sum_le_card_nsmul _ _ pair).trans_eq ?_)
  simp [s, nsmul_eq_mul,div_eq_mul_inv]

def err (n : ℕ) (μ : Measure Point) := (iid n μ).real {p | ¬ Simple p}

theorem extension_error (μ : Measure Point) [IsProbabilityMeasure μ] (e : Split n h k)
    {A B : Set (Flag h k)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (s : Extension e A B) :
    let z := ((iid h μ).prod ((iid k μ).prod (iid k μ))).real (joint A B)
    let w := ∑ a ∈ s.words, law n μ a
    w ≤ z ∧ z ≤ w + err n μ := by
  dsimp only [law]
  rw [← cells_mass, ← (parts_iid μ e).measureReal_preimage (measurable_joint ha hb).nullMeasurableSet]
  constructor
  · refine measureReal_mono ?_
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨a,ha,h⟩ := hp
    exact (s.exactOn p h.1).mpr (h.2.symm ▸ ha)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro p hp
  by_cases h : Simple p
  · left
    exact Set.mem_iUnion.mpr ⟨word p,Set.mem_iUnion.mpr ⟨(s.exactOn p h).mp hp,h,rfl⟩⟩
  exact Or.inr h

theorem limit_diag (d : ℕ → Empirical) (n : ℕ) (P : Pattern n → ℝ)
    (he : Tendsto (fun t => err n (d t).μ) atTop (𝓝 0))
    (hp : ∀ w, Tendsto (fun t => law n (d t).μ w) atTop (𝓝 (P w))) :
    Diagonal P := by
  intro h k e A B a b aa bb ab
  have sum (s : Finset (Pattern n)) :
      Tendsto (fun t => ∑ w ∈ s, law n (d t).μ w) atTop (𝓝 (∑ w ∈ s, P w)) :=
    tendsto_finsetSum s (fun w _ => hp w)
  have le (t : ℕ) := joint_diag (d t).μ a b
  have l := (sum ab.words).const_mul 2
  have r := ((sum aa.words).add he).add ((sum bb.words).add he)
  simp only [add_zero] at r
  refine le_of_tendsto_of_tendsto l r (Eventually.of_forall fun t => ?_)
  exact (mul_le_mul_of_nonneg_left (extension_error _ e a b ab).1 (by norm_num)).trans
    ((le t).trans (add_le_add (extension_error _ e a a aa).2 (extension_error _ e b b bb).2))

/-- For measurable T consisting of simple drawings and a positive simplicity
probability, this ratio gives the probability of T under uniform sampling
without replacement. It is zero when the denominator vanishes. -/
def density (d : Empirical) (T : Set (Drawing n)) :=
  (iid n d.μ).real T / (iid n d.μ).real {p | Simple p}

theorem err_zero (d : ℕ → Empirical) (hd : Tendsto (fun t => (d t).N) atTop atTop) (n : ℕ) :
    Tendsto (fun t => err n (d t).μ) atTop (𝓝 0) := by
  have g : Tendsto (fun t => ((d t).N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop g) (fun _ => measureReal_nonneg) (fun t => collision (d t) n)

theorem limits_law (d : ℕ → Empirical) (hd : Tendsto (fun t => (d t).N) atTop atTop)
    (D : Set (Drawing n) → ℝ)
    (conv : ∀ p : Drawing n, Simple p →
      Tendsto (fun t => density (d t) (orbit p)) atTop (𝓝 (D (orbit p)))) :
    ∃ P : Pattern n → ℝ, Diagonal P ∧ (∀ w, 0 ≤ P w) ∧
      (∃ p : Drawing n, Simple p ∧ 0 < P (word p)) ∧
      ∀ p : Drawing n, Simple p → D (orbit p) = (labels p).card * P (word p) := by
  classical
  have he := err_zero d hd n
  have simple : Tendsto (fun t => (iid n (d t).μ).real {p | Simple p}) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change 1 - (iid n (d t).μ).real {p | Simple p}ᶜ = _
    rw [measureReal_compl (measurable_simple n),probReal_univ,sub_sub_cancel]
  have orbitConv (p : Drawing n) (hp : Simple p) :
      Tendsto (fun t => (iid n (d t).μ).real (orbit p)) atTop (𝓝 (D (orbit p))) := by
    have h := (conv p hp).mul simple
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [simple.eventually_ne one_ne_zero] with t ht
    exact div_mul_cancel₀ _ ht
  have all (w : Pattern n) : ∃ x : ℝ, Tendsto (fun t => law n (d t).μ w) atTop (𝓝 x) := by
    by_cases hw : existsWord w
    · obtain ⟨p,hp,rfl⟩ := hw
      have hpos : (0 : ℝ) < (labels p).card := by
        exact_mod_cast Finset.card_pos.mpr (show (labels p).Nonempty from
          ⟨_,Finset.mem_image.mpr ⟨Equiv.refl _,Finset.mem_univ _,rfl⟩⟩)
      refine ⟨_,((orbitConv p hp).div_const ((labels p).card : ℝ)).congr' ?_⟩
      refine Eventually.of_forall fun t => ?_
      dsimp only
      rw [orbit_mass, mul_comm, mul_div_cancel_right₀ _ hpos.ne']
      rfl
    have empty : cell w = ∅ := Set.not_nonempty_iff_eq_empty.mp hw
    exact ⟨0,by simp [law,empty]⟩
  choose P hP using all
  have nn (w) : 0 ≤ P w := ge_of_tendsto (hP w) (Eventually.of_forall fun _ => measureReal_nonneg)
  refine ⟨P,limit_diag d n P he hP,nn,?_,?_⟩
  · have hsum : (∑ w, P w) = 1 := by
      apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun w _ => hP w))
      refine simple.congr' (Eventually.of_forall fun t => ?_)
      have eq : {p : Drawing n | Simple p} = ⋃ w ∈ Finset.univ, cell w := by
        ext p
        simp [cell]
      unfold law
      rw [eq,cells_mass]
    by_contra! bad
    have zero (w) : P w = 0 := by
      apply le_antisymm _ (nn _)
      by_cases hw : existsWord w
      · obtain ⟨p,hp,rfl⟩ := hw
        exact bad p hp
      have empty : cell w = ∅ := Set.not_nonempty_iff_eq_empty.mp hw
      exact le_of_tendsto (hP w) (Eventually.of_forall fun t => by simp [law,empty])
    simp [zero] at hsum
  intro p hp
  apply tendsto_nhds_unique (orbitConv p hp)
  refine ((hP (word p)).const_mul _).congr' (Eventually.of_forall fun t => ?_)
  exact (orbit_mass (d t).μ p).symm

theorem limit_gap (n : ℕ) (hn : 2^88 ≤ n) (d : ℕ → Empirical)
    (hd : Tendsto (fun t => (d t).N) atTop atTop) (D : Set (Drawing n) → ℝ)
    (conv : ∀ p : Drawing n, Simple p →
      Tendsto (fun t => density (d t) (orbit p)) atTop (𝓝 (D (orbit p)))) :
    ∃ T U : Set (Drawing n), Realizable T ∧ Realizable U ∧ T ≠ U ∧
      D T > (n : ℝ)^((n : ℝ)/30) * D U := by
  obtain ⟨P,diag,nn,pos,eq⟩ := limits_law d hd D conv
  obtain ⟨p,q,hp,hq,big⟩ := contrast hn P diag nn pos
  let F := (n : ℝ)^((n : ℝ)/30)
  have hf : 1 ≤ F := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have nf : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have np : (n.factorial : ℝ) ≤ n * ((labels p).card : ℝ) := by
    exact_mod_cast (label_count hp (by omega)).1
  have nq : ((labels q).card : ℝ) ≤ n.factorial := by exact_mod_cast (label_count hq (by omega)).2
  have g : F * D (orbit q) < D (orbit p) := by
    rw [eq p hp, eq q hq]
    apply lt_of_mul_lt_mul_left _ nf.le
    calc
      _ ≤ n * (F * ((n.factorial : ℝ) * P (word q))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nq (nn _)) (by linarith)) nf.le
      _ ≤ (n.factorial : ℝ) * (2*n*F*P (word q)) := by
        have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)
          (mul_nonneg (mul_nonneg nf.le (show 0 ≤ F by linarith)) (nn (word q)))
        linarith only [h]
      _ < (n.factorial : ℝ) * P (word p) :=
        mul_lt_mul_of_pos_left big (by exact_mod_cast Nat.factorial_pos n)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right np (nn _)
  refine ⟨_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,?_,g⟩
  intro e
  rw [e, eq q hq] at g
  exact g.not_ge (le_mul_of_one_le_left (mul_nonneg (by positivity) (nn _)) hf)

/-- Every nonempty finite simple drawing supplies such a law. -/
def empiricalOf (N : ℕ) (hN : 0 < N) (p : Drawing N) (hp : Simple p) : Empirical := by
  let ν : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count
  have hm : Measurable p := measurable_of_finite _
  have h : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  refine ⟨N,p,hp,ν.map p,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h,?_,?_⟩
  · exact (ae_map_iff hm.aemeasurable (Set.finite_range p).measurableSet).mpr
      (Eventually.of_forall fun i => ⟨i,rfl⟩)
  intro i
  have e : p ⁻¹' {p i} = {i} := by ext j; exact hp.1.eq_iff
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton _),e]
  simp [ν,ENNReal.toReal_inv,one_div]

end OrderGap
