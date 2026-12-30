module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory
namespace OrderGap

abbrev Point := ℝ × ℝ
abbrev Drawing (n : ℕ) := Fin n → Point

def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def LineNull (μ : Measure Point) : Prop :=
  ∀ a b : Point, a ≠ b → μ {c | det a b c = 0} = 0

variable {n : ℕ}

def Simple (p : Drawing n) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0

/-- On simple drawings positivity on ordered triples also determines negativity
by transposition. The orbit is represented extensionally by its event. -/
def orbit (p : Drawing n) : Set (Drawing n) :=
  {q | Simple q ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j k,
    0 < det (q i) (q j) (q k) ↔ 0 < det (p (σ i)) (p (σ j)) (p (σ k))}

def Realizable (T : Set (Drawing n)) : Prop :=
  ∃ p, Simple p ∧ T = orbit p

def iid (n : ℕ) (μ : Measure Point) : Measure (Drawing n) :=
  Measure.pi (fun _ => μ)

def Gap (n : ℕ) (μ : Measure Point) (factor : ℝ) : Prop :=
  ∃ T U : Set (Drawing n), Realizable T ∧ Realizable U ∧ T ≠ U ∧
    (iid n μ).real T > factor * (iid n μ).real U

/-- A star of anchors around one interior label, with the matched point v. -/
structure Star (h : ℕ) where
  u : Point
  v : Point
  a : Fin h → Point
  free : ∀ i, det u v (a i) ≠ 0
  sep : ∀ i j, i ≠ j → det u (a i) (a j) ≠ 0

namespace Star
variable {h : ℕ} (s t : Star h) (r : Fin h)

def chart (x : Point) : ℝ :=
  det s.u s.v x / det s.u (s.a r) x

def cut : Finset (Fin h) :=
  Finset.univ.filter fun i => 0 < s.chart r (s.a i)

lemma mem_cut (i : Fin h) : i ∈ s.cut r ↔ 0 < s.chart r (s.a i) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma ref_out : r ∉ s.cut r := by
  simp only [mem_cut, chart, det, mul_comm, sub_self, div_zero, lt_self_iff_false, not_false_eq_true]

def code : Bool × Fin h :=
  (decide (0 < det s.u s.v (s.a r)),
    ⟨(s.cut r).card, by
      simpa using Finset.card_lt_univ_of_notMem (s.ref_out r)⟩)

def Agree : Prop := ∀ i j,
  0 < det s.u (s.a i) (s.a j) ↔ 0 < det t.u (t.a i) (t.a j)

lemma diff (i j : Fin h) (hi : i ≠ r) (hj : j ≠ r) :
    s.chart r (s.a i) - s.chart r (s.a j) =
      det s.u s.v (s.a r) * det s.u (s.a i) (s.a j) /
        (det s.u (s.a r) (s.a i) * det s.u (s.a r) (s.a j)) := by
  have hi' := s.sep r i hi.symm
  have hj' := s.sep r j hj.symm
  unfold chart
  field_simp
  unfold det
  ring

private lemma pos_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < x / y ↔ (0 < x ↔ 0 < y) := by
  rw [div_pos_iff]
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
    simp [hx, hy, not_lt_of_ge hx.le, not_lt_of_ge hy.le]

private lemma pos_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < x * y ↔ (0 < x ↔ 0 < y) := by
  rw [mul_pos_iff, ← div_pos_iff, pos_div hx hy]

theorem sides (ha : s.Agree t) (hc : s.code r = t.code r) (i : Fin h) :
    0 < det s.u s.v (s.a i) ↔ 0 < det t.u t.v (t.a i) := by
  have href : 0 < det s.u s.v (s.a r) ↔ 0 < det t.u t.v (t.a r) := by
    simpa [code] using congrArg Prod.fst hc
  by_cases hi : i = r
  · subst i
    exact href
  have eq : (s.cut r).card = (t.cut r).card := congrArg (fun x => x.2.val) hc
  have sub : s.cut r ⊆ t.cut r := by
    intro a ha'
    by_contra hb
    obtain ⟨b, hb', hna⟩ : ∃ b ∈ t.cut r, b ∉ s.cut r := by
      by_contra! hh
      exact hb ((Finset.eq_of_subset_of_card_le (show t.cut r ⊆ s.cut r from
        fun b h => hh b h) eq.le).symm ▸ ha' : a ∈ t.cut r)
    have ar : r ≠ a := fun e => s.ref_out r (e.symm ▸ ha')
    have br : r ≠ b := fun e => t.ref_out r (e.symm ▸ hb')
    have ab : a ≠ b := fun e => hb (e.symm ▸ hb')
    simp only [mem_cut, not_lt] at ha' hb hb' hna
    have cmp : 0 < s.chart r (s.a a) - s.chart r (s.a b) ↔
        0 < t.chart r (t.a a) - t.chart r (t.a b) := by
      rw [s.diff r a b ar.symm br.symm, t.diff r a b ar.symm br.symm,
        pos_div (mul_ne_zero (s.free r) (s.sep a b ab))
          (mul_ne_zero (s.sep r a ar) (s.sep r b br)),
        pos_div (mul_ne_zero (t.free r) (t.sep a b ab))
          (mul_ne_zero (t.sep r a ar) (t.sep r b br)),
        pos_mul (s.free r) (s.sep a b ab), pos_mul (t.free r) (t.sep a b ab),
        pos_mul (s.sep r a ar) (s.sep r b br), pos_mul (t.sep r a ar) (t.sep r b br),
        href, ha a b, ha r a, ha r b]
    exact (not_lt_of_ge (hb.trans hb'.le)) (sub_pos.mp (cmp.mp (sub_pos.mpr (hna.trans_lt ha'))))
  have mem : i ∈ s.cut r ↔ i ∈ t.cut r := by rw [Finset.eq_of_subset_of_card_le sub eq.ge]
  simp only [mem_cut, chart,
    pos_div (s.free i) (s.sep r i (Ne.symm hi)), pos_div (t.free i) (t.sep r i (Ne.symm hi)),
    ha r i] at mem
  tauto

end Star

private lemma allMeas {X I : Type} [MeasurableSpace X] [Countable I] (p : X → I → Prop)
    (hp : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter hp

private lemma detMeas {X : Type} [MeasurableSpace X] {f g h : X → Point}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => det (f x) (g x) (h x)) := by
  unfold det
  fun_prop

theorem measurable_simple (n : ℕ) : MeasurableSet {p : Drawing n | Simple p} := by
  unfold Simple Function.Injective
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter
  · change MeasurableSet {p : Drawing n | ∀ i j, p i = p j → i = j}
    refine allMeas _ fun i => allMeas _ fun j => ?_
    by_cases h : i = j
    · simp [h]
    simp only [h, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  refine allMeas _ fun i => allMeas _ fun j => allMeas _ fun k => ?_
  by_cases a : i = j
  · simp [a]
  by_cases b : i = k
  · simp [b]
  by_cases c : j = k
  · simp [c]
  simp only [ne_eq, a, b, c, not_false_eq_true, true_implies]
  exact (measurableSet_eq_fun (detMeas (measurable_pi_apply i)
    (measurable_pi_apply j) (measurable_pi_apply k)) measurable_const).compl

theorem measurable_orbit (p : Drawing n) : MeasurableSet (orbit p) := by
  unfold orbit
  rw [Set.ofPred_and, Set.ofPred_exists]
  refine (measurable_simple n).inter (MeasurableSet.iUnion fun σ =>
    allMeas _ fun i => allMeas _ fun j => allMeas _ fun k => ?_)
  have hm : MeasurableSet {q : Drawing n | 0 < det (q i) (q j) (q k)} :=
    measurableSet_lt measurable_const (detMeas (measurable_pi_apply i)
      (measurable_pi_apply j) (measurable_pi_apply k))
  by_cases h : 0 < det (p (σ i)) (p (σ j)) (p (σ k))
  · simpa only [h, iff_true] using hm
  simp only [h, iff_false]
  exact hm.compl

variable (μ : Measure Point) [IsProbabilityMeasure μ]

instance iid_prob (n : ℕ) : IsProbabilityMeasure (iid n μ) := by
  unfold iid
  infer_instance

private theorem fresh (i : Fin (n+1)) (P : Point → Drawing n → Prop)
    (hm : MeasurableSet {z : Point × Drawing n | P z.1 z.2})
    (ha : ∀ᵐ q ∂iid n μ, ∀ᵐ x ∂μ, P x q) :
    ∀ᵐ p ∂iid (n+1) μ, P (p i) (fun j => p (i.succAbove j)) := by
  have h : ∀ᵐ z ∂μ.prod (iid n μ), P z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm (p := P) hm).mpr ha)
  exact (measurePreserving_piFinSuccAbove (fun _ => μ) i).quasiMeasurePreserving.ae h

private theorem distinct (hμ : LineNull μ) (i j : Fin n) (h : i ≠ j) :
    ∀ᵐ p ∂iid n μ, p i ≠ p j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h
    apply fresh μ j (fun x q => q a ≠ x)
    · exact (measurableSet_eq_fun (show Measurable (fun z : Point × Drawing n => z.2 a) by fun_prop)
        measurable_fst).compl
    refine Filter.Eventually.of_forall fun q => ?_
    let y : Point := ((q a).1 + 1, (q a).2)
    have ne : q a ≠ y := by
      intro e
      have := congrArg Prod.fst e
      simp [y] at this
    rw [ae_iff]
    refine measure_mono_null ?_ (hμ (q a) y ne)
    intro x hx
    have ex : q a = x := not_not.mp hx
    subst x
    simp [det]

private theorem generic (hμ : LineNull μ) (i j k : Fin n)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ∀ᵐ p ∂iid n μ, det (p i) (p j) (p k) ≠ 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq b
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq c
    apply fresh μ k (fun x q => det (q i') (q j') x ≠ 0)
    · exact (measurableSet_eq_fun (detMeas ((measurable_pi_apply i').comp measurable_snd)
        ((measurable_pi_apply j').comp measurable_snd) measurable_fst) measurable_const).compl
    filter_upwards [distinct μ hμ i' j' (fun e => a (congrArg _ e))] with q hq
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hμ (q i') (q j') hq

theorem ae_simple (n : ℕ) (μ : Measure Point) [IsProbabilityMeasure μ]
    (hμ : LineNull μ) : ∀ᵐ p ∂iid n μ, Simple p := by
  have inj : ∀ᵐ p ∂iid n μ, ∀ i j, i ≠ j → p i ≠ p j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (distinct μ hμ i j)
  have gp : ∀ᵐ p ∂iid n μ, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      det (p i) (p j) (p k) ≠ 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr (generic μ hμ i j k a b)
  filter_upwards [inj, gp] with p hi hg
  exact ⟨fun {i j} e => by_contra fun h => hi i j h e, hg⟩


theorem perm_iid (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun p : Drawing n => p ∘ σ) (iid n μ) (iid n μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n => Point) (fun _ => μ) σ.symm
  have e : (⇑(MeasurableEquiv.piCongrLeft (fun _ => Point) σ.symm)) =
      (fun p : Drawing n => p ∘ σ) := by
    funext p i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using Equiv.piCongrLeft_apply_apply (fun _ => Point) σ.symm p (σ i)
  rw [e] at h
  exact h

def word (p : Drawing n) : Fin n → Fin n → Fin n → Bool :=
  fun i j k => decide (0 < det (p i) (p j) (p k))

theorem positive_orbit (n : ℕ) (hμ : LineNull μ) :
    ∃ p : Drawing n, Simple p ∧ 0 < (iid n μ).real (orbit p) := by
  by_contra! bad
  have avoid : ∀ᵐ q ∂iid n μ, ∀ w : Fin n → Fin n → Fin n → Bool,
      ¬(Simple q ∧ word q = w) := by
    refine ae_all_iff.mpr fun w => ?_
    by_cases h : ∃ p : Drawing n, Simple p ∧ word p = w
    · obtain ⟨p, hp, rfl⟩ := h
      have hz : iid n μ (orbit p) = 0 := by
        by_contra hn
        exact (bad p hp).not_gt (ENNReal.toReal_pos hn (measure_ne_top _ _))
      rw [ae_iff]
      refine measure_mono_null ?_ hz
      intro q hq
      obtain ⟨sq, eq⟩ : Simple q ∧ word q = word p := not_not.mp hq
      refine ⟨sq, Equiv.refl _, fun i j k => ?_⟩
      simpa [word] using congrFun (congrFun (congrFun eq i) j) k
    exact Filter.Eventually.of_forall fun q hq => h ⟨q, hq⟩
  obtain ⟨p, hp, ha⟩ := ((ae_simple n μ hμ).and avoid).exists
  exact ha (word p) ⟨hp, rfl⟩

theorem gap_of_null (hμ : LineNull μ) (U : Set (Drawing n)) (hu : Realizable U)
    (hz : (iid n μ).real U = 0) (factor : ℝ) : Gap n μ factor := by
  obtain ⟨p, hp, hpos⟩ := positive_orbit μ n hμ
  refine ⟨orbit p, U, ⟨p, hp, rfl⟩, hu, ?_, ?_⟩
  · rintro rfl
    exact hpos.ne' hz
  rwa [hz, mul_zero]

omit [IsProbabilityMeasure μ] in
theorem exponential_of_gap (hn : 2^88 ≤ n)
    (h : Gap n μ ((n : ℝ) ^ ((n : ℝ) / 30))) : Gap n μ (2 ^ n) := by
  obtain ⟨T, U, a, b, c, d⟩ := h
  have le : (2 : ℝ)^30 ≤ n := by
    exact_mod_cast (show 2^30 ≤ n by omega)
  have lower : (2 : ℝ)^n ≤ (n : ℝ) ^ ((n : ℝ) / 30) := by
    calc
      _ = (2 : ℝ) ^ ((30 : ℕ) * ((n : ℝ) / 30)) := by
        rw [show ((30 : ℕ) : ℝ) * ((n : ℝ) / 30) = n by push_cast; ring, Real.rpow_natCast]
      _ = ((2 : ℝ)^30) ^ ((n : ℝ) / 30) := Real.rpow_natCast_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) le (by positivity)
  exact ⟨T, U, a, b, c, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right lower ENNReal.toReal_nonneg) d⟩

/-- Strict containment stated only through edge signs. -/
def Inside (a b c x : Point) : Prop :=
  0 < det a b c ∧ 0 < det b c x ∧ 0 < det c a x ∧ 0 < det a b x

theorem Inside.side {a b c x : Point} (h : Inside a b c x) (u v : Point)
    (ha : 0 < det u v a) (hb : 0 < det u v b) (hc : 0 < det u v c) :
    0 < det u v x := by
  have eq : det a b c * det u v x = det b c x * det u v a +
      det c a x * det u v b + det a b x * det u v c := by unfold det; ring
  obtain ⟨ht, hx, hy, hz⟩ := h
  exact pos_of_mul_pos_right (eq.symm ▸ add_pos (add_pos (mul_pos hx ha)
    (mul_pos hy hb)) (mul_pos hz hc) : 0 < det a b c * det u v x) ht.le

/-- Two cut segments cannot have all transversals strictly positive at u.
The positive weights eliminate v by the two-dimensional Plücker identity. -/
theorem not_two_cuts {u v b d c e : Point}
    (hb : 0 < det u v b) (hd : det u v d < 0)
    (hc : 0 < det u v c) (he : det u v e < 0)
    (bc : 0 < det u b c) (be : 0 < det u b e)
    (dc : 0 < det u d c) (de : 0 < det u d e) : False := by
  have eq : (-det u v d) * ((-det u v e) * det u b c + det u v c * det u b e) +
      det u v b * ((-det u v e) * det u d c + det u v c * det u d e) = 0 := by
    unfold det
    ring
  exact (add_pos (mul_pos (neg_pos.mpr hd)
    (add_pos (mul_pos (neg_pos.mpr he) bc) (mul_pos hc be)))
    (mul_pos hb (add_pos (mul_pos (neg_pos.mpr he) dc) (mul_pos hc de)))).ne' eq

def CutBy {ι : Type} (u v : Point) (b : ι → Point) : Prop :=
  (∃ i, 0 < det u v (b i)) ∧ ∃ j, det u v (b j) < 0

theorem cut_unique {ι κ : Type} (u v : Point) (tri : κ → ι → Point)
    (uniform : ∀ j k, j ≠ k →
      (∀ a b, 0 < det u (tri j a) (tri k b)) ∨
      (∀ a b, 0 < det u (tri k b) (tri j a))) :
    Set.Subsingleton {j | CutBy u v (tri j)} := by
  rintro j ⟨⟨b, hb⟩, d, hd⟩ k ⟨⟨c, hc⟩, e, he⟩
  by_contra h
  rcases uniform j k h with p | p
  · exact not_two_cuts hb hd hc he (p b c) (p b e) (p d c) (p d e)
  exact not_two_cuts hc he hb hd (p b c) (p d c) (p b e) (p d e)

namespace Star
variable {h : ℕ} (s t : Star h) (r : Fin h)
variable {κ : Type} (verts : κ → Fin 3 → Fin h) (pts : κ → Bool → Point)

def cutAt (j : κ) : Prop := CutBy s.u s.v (s.a ∘ verts j)

def rowCode : (Bool × Fin h) × (Bool → Bool) := by
  classical
  exact (s.code r, fun l => decide (∃ j, s.cutAt verts j ∧ 0 < det s.u s.v (pts j l)))

def Valid : Prop :=
  (∀ j l, Inside (s.a (verts j 0)) (s.a (verts j 1)) (s.a (verts j 2)) (pts j l)) ∧
  ∀ j k, j ≠ k →
    (∀ a b, 0 < det s.u (s.a (verts j a)) (s.a (verts k b))) ∨
    (∀ a b, 0 < det s.u (s.a (verts k b)) (s.a (verts j a)))

private lemma readBit (hv : s.Valid verts pts) (j : κ) (l : Bool) (hj : s.cutAt verts j) :
    (s.rowCode r verts pts).2 l = true ↔ 0 < det s.u s.v (pts j l) := by
  simp only [rowCode, decide_eq_true_eq]
  refine ⟨?_, fun p => ⟨j, hj, p⟩⟩
  rintro ⟨k, hk, hp⟩
  have e : k = j := cut_unique s.u s.v (fun i => s.a ∘ verts i) hv.2 hk hj
  exact e ▸ hp

private lemma noCut (hv : s.Valid verts pts) (j : κ) (l : Bool) (hj : ¬ s.cutAt verts j) :
    0 < det s.u s.v (pts j l) ↔ 0 < det s.u s.v (s.a (verts j 0)) := by
  have inside := hv.1 j l
  constructor
  · intro hp
    by_contra hn
    have neg : ∀ a, 0 < det s.v s.u (s.a (verts j a)) := by
      intro a
      have h0 := lt_of_le_of_ne (le_of_not_gt hn) (s.free _)
      have h1 : ¬ 0 < det s.u s.v (s.a (verts j a)) :=
        fun hh => hj ⟨⟨a, hh⟩, 0, h0⟩
      have h2 := lt_of_le_of_ne (le_of_not_gt h1) (s.free _)
      unfold det at *
      linarith
    have he := inside.side s.v s.u (neg 0) (neg 1) (neg 2)
    unfold det at hp he
    linarith
  · intro hp
    have pos : ∀ a, 0 < det s.u s.v (s.a (verts j a)) := by
      intro a
      rcases (s.free (verts j a)).lt_or_gt with ht | ht
      · exact (hj ⟨⟨0, hp⟩, a, ht⟩).elim
      exact ht
    exact inside.side _ _ hp (pos 1) (pos 2)

theorem decode {pts' : κ → Bool → Point}
    (hs : s.Valid verts pts) (ht : t.Valid verts pts') (ha : s.Agree t)
    (hc : s.rowCode r verts pts = t.rowCode r verts pts') :
    (∀ i, 0 < det s.u s.v (s.a i) ↔ 0 < det t.u t.v (t.a i)) ∧
    ∀ j l, 0 < det s.u s.v (pts j l) ↔ 0 < det t.u t.v (pts' j l) := by
  have side := s.sides t r ha (congrArg Prod.fst hc)
  refine ⟨side, fun j l => ?_⟩
  have cuts : s.cutAt verts j ↔ t.cutAt verts j := by
    have neg (i : Fin h) : det s.u s.v (s.a i) < 0 ↔ det t.u t.v (t.a i) < 0 := by
      have h := side i
      have hs0 := s.free i
      have ht0 := t.free i
      grind
    simp only [cutAt, CutBy, Function.comp_apply, side, neg]
  by_cases hj : s.cutAt verts j
  · rw [← s.readBit r verts pts hs j l hj, ← t.readBit r verts pts' ht j l (cuts.mp hj), hc]
  rw [s.noCut verts pts hs j l hj, t.noCut verts pts' ht j l (mt cuts.mpr hj), side]

end Star

/-- A family of completions. The other sites in row i are indexed by the
subtype excluding i. All anchor coordinates may vary with the completion. -/
theorem paired_bound {h k : ℕ} {C : Type} [Fintype C] (r : Fin h)
    (s : C → Fin k → Star h)
    (v : Fin k → Fin 3 → Fin h)
    (p : C → Fin k → Bool → Point)
    (valid : ∀ x i, (s x i).Valid (fun j : {j // j ≠ i} => v j)
      (fun j => p x j))
    (agree : ∀ x y i, (s x i).Agree (s y i))
    (ext : ∀ x y, (∀ i a, 0 < det (s x i).u (s x i).v ((s x i).a a) ↔
        0 < det (s y i).u (s y i).v ((s y i).a a)) →
      (∀ i j, j ≠ i → ∀ l, 0 < det (s x i).u (s x i).v (p x j l) ↔
        0 < det (s y i).u (s y i).v (p y j l)) → x = y) :
    Fintype.card C ≤ (8*h)^k := by
  let enc := fun x i => (s x i).rowCode r (fun j : {j // j ≠ i} => v j) (fun j => p x j)
  have inj : Function.Injective enc := by
    intro x y e
    have hd (i : Fin k) := Star.decode (s x i) (s y i) r _ _ (valid x i) (valid y i)
      (agree x y i) (congrFun e i)
    exact ext x y (fun i => (hd i).1) (fun i j hj => (hd i).2 ⟨j,hj⟩)
  refine (Fintype.card_le_of_injective enc inj).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  congr 1
  ring

def cubic (t : ℝ) : Point := (t, t^3)

theorem cubic_det (a b c : ℝ) :
    det (cubic a) (cubic b) (cubic c) = (b-a)*(c-a)*(c-b)*(a+b+c) := by
  unfold det cubic
  simp only
  ring

def move (t δ s : ℝ) : Point := (t, t^3 + δ*s)

theorem shifted_det (a b δ x y : ℝ) :
    det (move a δ x) (move b δ y) (cubic (-a-b)) =
      δ * ((2*a+b)*y - (a+2*b)*x) := by
  unfold det move cubic
  simp only
  ring

def threshold (P Q t : ℝ) : ℝ := t*(P+t)/(Q+2*t)

theorem threshold_strict {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) :
    StrictMonoOn (threshold P Q) (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  have hb := ha.trans_lt hab
  unfold threshold
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_pos (sub_pos.mpr hab)
    (show 0 < P*Q + Q*(a+b) + 2*a*b by positivity)
  linarith only [h]

theorem mixed_flip {a b δ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) :
    0 < det (move a δ x) (move b δ y) (cubic (-a-b)) ↔ x < (2*a+b)*y/(a+2*b) := by
  rw [shifted_det, mul_pos_iff_of_pos_left hd, sub_pos, lt_div_iff₀ (by positivity), mul_comm x]

theorem padding (n : ℕ) (hn : 2^88 ≤ n) :
    let k := (n+1)/10
    let h := n-2*k
    let r := k/4
    n = h+2*k ∧ 8*k ≤ h+1 ∧ h+1 ≤ 8*k+9 ∧ h ≤ 9*k ∧
      n ≤ 11*k ∧ k ≤ 4*(r+1) ∧ 3*k ≤ 4*(k-r) := by
  dsimp
  omega

/-- Clear the eighth root before comparing the two counts. -/
theorem count_eighth {n h k r : ℕ} (hn : 2^88 ≤ n) (hnk : n ≤ 11*k)
    (hh : h ≤ 9*k) (hr : k ≤ 4*(r+1)) (hr' : 3*k ≤ 4*(k-r)) :
    n^(3*k) * ((8*h)^k)^8 ≤ ((r+1)^(2*(k-r)))^8 := by
  have coef : 11^3 * 72^8 * 4^12 ≤ k := by omega
  have step : n^3 * (8*h)^8 ≤ (r+1)^12 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℕ) < 4^12 by decide)
    calc
      _ ≤ 4^12 * ((11*k)^3 * (72*k)^8) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hnk _)
          (Nat.pow_le_pow_left (by omega) _))
      _ = (11^3 * 72^8 * 4^12) * k^11 := by ring
      _ ≤ k * k^11 := Nat.mul_le_mul_right _ coef
      _ = k^12 := by ring
      _ ≤ (4*(r+1))^12 := Nat.pow_le_pow_left hr _
      _ = _ := by rw [mul_pow]
  calc
    _ = (n^3 * (8*h)^8)^k := by rw [mul_pow (n^3), ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 8]
    _ ≤ ((r+1)^12)^k := Nat.pow_le_pow_left step _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem strict_count_gap {n h k r : ℕ} (hn : 2^88 ≤ n) (hnk : n ≤ 11*k)
    (hh : h ≤ 9*k) (hr : k ≤ 4*(r+1)) (hr' : 3*k ≤ 4*(k-r)) :
    (2*n : ℝ) * (n : ℝ)^((n : ℝ)/30) * (8*h : ℝ)^k <
      ((r : ℝ)+1)^(2*(k-r)) := by
  have nr : (3000 : ℝ) ≤ n := by exact_mod_cast (show 3000 ≤ n by omega)
  have nk : (n : ℝ) ≤ 11*k := by exact_mod_cast hnk
  have pos : 0 < (n : ℝ) := by linarith
  have p : 0 < (n : ℝ)^((n : ℝ)/30) := Real.rpow_pos_of_pos pos _
  by_cases hz : h = 0
  · have hk : k ≠ 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero, zero_pow hk, mul_zero]
    positivity
  have hpos : 0 < (8*h : ℝ)^k := by positivity
  have rhs : (n : ℝ)^(3*k : ℕ) * ((8*h : ℝ)^k)^8 ≤ (((r : ℝ)+1)^(2*(k-r)))^8 := by
    exact_mod_cast count_eighth hn hnk hh hr hr'
  apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
  refine lt_of_lt_of_le ?_ rhs
  rw [mul_pow]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  calc
    _ < ((n : ℝ)^2 * (n : ℝ)^((n : ℝ)/30))^8 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by decide)
      exact mul_lt_mul_of_pos_right (by nlinarith) p
    _ = (n : ℝ)^(((2 : ℝ)+n/30)*8) := by
      rw [Real.rpow_mul pos.le, Real.rpow_add pos]
      norm_num
    _ ≤ (n : ℝ)^(3*k : ℕ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith

section Blocks
variable {H K : Type} [MeasurableSpace H] [MeasurableSpace K]
variable (ρ : Measure H) (ν : Measure K) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
variable {A B : Set (H × K)}

def joint (A B : Set (H × K)) : Set (H × K × K) :=
  {z | (z.1, z.2.1) ∈ A ∧ (z.1, z.2.2) ∈ B}

theorem measurable_joint (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (joint A B) :=
  (ha.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    (hb.preimage (measurable_fst.prodMk measurable_snd.snd))

def block (A : Set (H × K)) (x : H) := ν.real (Prod.mk x ⁻¹' A)

omit [MeasurableSpace H] in
private lemma fiber (A B : Set (H × K)) (x : H) :
    (ν.prod ν).real (Prod.mk x ⁻¹' joint A B) = block ν A x * block ν B x := by
  change (ν.prod ν).real ((Prod.mk x ⁻¹' A) ×ˢ (Prod.mk x ⁻¹' B)) = _
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

omit [IsProbabilityMeasure ρ] in
theorem joint_mass (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (ρ.prod (ν.prod ν)).real (joint A B) = ∫ x, block ν A x * block ν B x ∂ρ := by
  simp_rw [← fiber, measureReal_def]
  rw [Measure.prod_apply (measurable_joint ha hb), integral_toReal
    (measurable_measure_prodMk_left (measurable_joint ha hb)).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

private lemma block_int (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Integrable (fun x => block ν A x * block ν B x) ρ := by
  simp_rw [← fiber]
  exact Measure.integrable_measure_prodMk_left (measurable_joint ha hb) (measure_ne_top _ _)

theorem joint_cs (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (ρ.prod (ν.prod ν)).real (joint A B) ^ 2 ≤
    (ρ.prod (ν.prod ν)).real (joint A A) * (ρ.prod (ν.prod ν)).real (joint B B) := by
  rw [joint_mass ρ ν ha hb, joint_mass ρ ν ha ha, joint_mass ρ ν hb hb]
  let a := block ν A
  let b := block ν B
  let X := ∫ x, a x * a x ∂ρ
  let Y := ∫ x, a x * b x ∂ρ
  let Z := ∫ x, b x * b x ∂ρ
  change Y^2 ≤ X*Z
  have quad (s t : ℝ) : 0 ≤ s^2*X + t^2*Z - 2*s*t*Y := by
    have h : 0 ≤ ∫ x, s^2 * (a x * a x) + t^2 * (b x * b x) -
        2*s*t*(a x * b x) ∂ρ := by
      apply integral_nonneg
      intro x
      change 0 ≤ _ + _ - _
      nlinarith only [sq_nonneg (s * a x - t * b x)]
    have h1 := (block_int ρ ν ha ha).const_mul (s^2)
    have h2 := (block_int ρ ν hb hb).const_mul (t^2)
    rw [integral_sub (show Integrable (fun x => s^2 * (a x * a x) + t^2 * (b x * b x)) ρ from h1.add h2) ((block_int ρ ν ha hb).const_mul (2*s*t)),
      integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at h
    exact h
  have hx : 0 ≤ X := integral_nonneg fun x => mul_self_nonneg _
  rcases hx.eq_or_lt with h | h
  · have hz : 0 ≤ Z := integral_nonneg fun x => mul_self_nonneg _
    have q := quad (Z+1) Y
    rw [← h] at q ⊢
    nlinarith only [q, mul_nonneg hz (sq_nonneg Y)]
  · apply le_of_mul_le_mul_left _ h
    linarith only [quad Y X]

end Blocks

private lemma swap_det (a b c : Point) : det a b c = -det a c b := by
  unfold det
  ring

private lemma ray_trans {o a b c : Point}
    (extreme : a.1 = o.1 → o.2 ≤ a.2) (xa : o.1 ≤ a.1) (xb : o.1 ≤ b.1) (xc : o.1 ≤ c.1)
    (ab : 0 < det o a b) (bc : 0 < det o b c) : 0 < det o a c := by
  have pb : 0 < b.1 - o.1 := by
    by_contra! h
    have eq : b.1 - o.1 = 0 := by linarith
    unfold det at ab bc
    rw [eq, mul_zero, sub_zero] at ab
    rw [eq, zero_mul, zero_sub] at bc
    rcases le_total b.2 o.2 with hy | hy
    · exact ab.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xa) (sub_nonpos.mpr hy))
    exact bc.not_ge (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr xc)))
  have e : (b.1-o.1) * det o a c =
      (a.1-o.1) * det o b c + (c.1-o.1) * det o a b := by unfold det; ring
  have h : o.1 < a.1 ∨ o.1 < c.1 := by
    by_contra! h
    have ea := le_antisymm h.1 xa
    have ec := le_antisymm h.2 xc
    unfold det at ab bc
    rw [ea, sub_self, zero_mul, zero_sub] at ab
    rw [ec, sub_self, mul_zero, sub_zero] at bc

    exact ab.not_ge (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (extreme ea)) pb.le))
  apply pos_of_mul_pos_right _ pb.le
  rw [e]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) bc)
      (mul_nonneg (sub_nonneg.mpr xc) ab.le)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr xa) bc.le)
    (mul_pos (sub_pos.mpr h) ab)

private lemma no_cycle (R : Fin n → Fin n → Prop)
    (irr : ∀ i, ¬ R i i) (tr : ∀ i j k, R i j → R j k → R i k)
    (σ : Equiv.Perm (Fin n)) (pres : ∀ i j, R i j ↔ R (σ i) (σ j)) (i : Fin n) :
    ¬ R i (σ i) := by
  intro h
  have step (m : ℕ) : R i ((σ^(m+1)) i) := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ' σ (m+1)]
      exact tr _ _ _ h ((pres _ _).mp ih)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have e := step m
  rw [Nat.succ_eq_add_one] at hm
  rw [← hm, pow_orderOf_eq_one, Equiv.Perm.one_apply] at e
  exact irr i e

theorem rigid_vertex {p : Drawing n} (hp : Simple p) (hn : 0 < n) :
    ∃ o : Fin n, ∀ σ : Equiv.Perm (Fin n), σ o = o →
      word (p ∘ σ) = word p → ∀ i, σ i = i := by
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (p i).1)
    ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨o, ho, low⟩ := (Finset.univ.filter fun i => (p i).1 = (p a).1).exists_min_image
    (fun i => (p i).2) ⟨a, by simp⟩
  have ex := (Finset.mem_filter.mp ho).2
  have lx (i) : (p o).1 ≤ (p i).1 := ex.symm ▸ ha i (Finset.mem_univ _)
  let R := fun i j => 0 < det (p o) (p i) (p j)
  have irr : ∀ i, ¬ R i i := by intro i; simp [R, det, mul_comm]
  have tr : ∀ i j k, R i j → R j k → R i k := fun i j k =>
    ray_trans (fun e => low i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans ex⟩))
      (lx i) (lx j) (lx k)
  refine ⟨o, fun σ fix eq i => ?_⟩
  have pres : ∀ i j, R i j ↔ R (σ i) (σ j) := by
    intro i j
    simpa [word, R, fix] using congrFun (congrFun (congrFun eq.symm o) i) j
  by_contra hi
  have oi : o ≠ i := fun h => hi (h ▸ fix)
  have os : o ≠ σ i := fun h => oi (σ.injective (fix.trans h))
  rcases (hp.2 o i (σ i) oi os (Ne.symm hi)).lt_or_gt with h | h
  · have rev : R (σ i) i := by unfold R; rw [swap_det]; exact neg_pos.mpr h
    apply no_cycle (fun a b => R b a) irr (fun _ _ _ x y => tr _ _ _ y x)
      σ (fun a b => pres b a) i rev
  exact no_cycle R irr tr σ pres i h

abbrev Pattern (n : ℕ) := Fin n → Fin n → Fin n → Bool

def labels (p : Drawing n) : Finset (Pattern n) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) => word (p ∘ σ)

private lemma pull_word {p q : Drawing n} (h : word p = word q)
    (σ : Equiv.Perm (Fin n)) : word (p ∘ σ) = word (q ∘ σ) := by
  funext i j k
  exact congrFun (congrFun (congrFun h (σ i)) (σ j)) (σ k)

theorem label_count {p : Drawing n} (hp : Simple p) (hn : 0 < n) :
    n.factorial ≤ n * (labels p).card ∧ (labels p).card ≤ n.factorial := by
  obtain ⟨o, ho⟩ := rigid_vertex hp hn
  have c : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  unfold labels
  rw [← c]
  refine ⟨Finset.card_le_mul_card_image _ _ ?_, Finset.card_image_le⟩
  intro b _
  let f := fun σ : Equiv.Perm (Fin n) => σ.symm o
  suffices h : Set.InjOn f ↑(Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      word (p ∘ σ) = b) by
    rw [← Finset.card_image_of_injOn h]
    simpa using Finset.card_le_univ (Finset.image f
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => word (p ∘ σ) = b))
  intro σ hs τ ht eq
  change σ.symm o = τ.symm o at eq
  have hw := ((Finset.mem_filter.mp hs).2).trans ((Finset.mem_filter.mp ht).2).symm
  have fixed : (τ.symm.trans σ) o = o := by simp [← eq]
  have wordEq : word (p ∘ τ.symm.trans σ) = word p := by
    simpa [Function.comp_def] using pull_word hw τ.symm
  apply Equiv.ext
  intro i
  simpa using ho _ fixed wordEq (τ i)

def cell (w : Pattern n) : Set (Drawing n) := {p | Simple p ∧ word p = w}

theorem measurable_cell (w : Pattern n) : MeasurableSet (cell w) := by
  unfold cell
  rw [Set.ofPred_and]
  apply (measurable_simple n).inter
  simp only [funext_iff]
  refine allMeas _ fun i => allMeas _ fun j => allMeas _ fun k => ?_
  have hm : MeasurableSet {q : Drawing n | 0 < det (q i) (q j) (q k)} :=
    measurableSet_lt measurable_const (detMeas (measurable_pi_apply i)
      (measurable_pi_apply j) (measurable_pi_apply k))
  cases h : w i j k
  · simp only [word, decide_eq_false_iff_not]
    exact hm.compl
  simp only [word, decide_eq_true_eq]
  exact hm

theorem cells_mass (s : Finset (Pattern n)) :
    (iid n μ).real (⋃ w ∈ s, cell w) = ∑ w ∈ s, (iid n μ).real (cell w) := by
  refine measureReal_biUnion_finset ?_ (fun w _ => measurable_cell w)
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun p hi hj => hij (hi.2.symm.trans hj.2)

lemma Simple.perm {p : Drawing n} (hp : Simple p) (σ : Equiv.Perm (Fin n)) :
    Simple (p ∘ σ) :=
  ⟨hp.1.comp σ.injective, fun _ _ _ a b c => hp.2 _ _ _
    (σ.injective.ne a) (σ.injective.ne b) (σ.injective.ne c)⟩

theorem cell_perm (p : Drawing n) (σ : Equiv.Perm (Fin n)) :
    (iid n μ).real (cell (word (p ∘ σ))) = (iid n μ).real (cell (word p)) := by
  rw [← (perm_iid μ σ.symm).measureReal_preimage (measurable_cell (word p)).nullMeasurableSet]
  congr 1
  ext q
  change (Simple q ∧ word q = word (p ∘ σ)) ↔
    (Simple (q ∘ σ.symm) ∧ word (q ∘ σ.symm) = word p)
  constructor
  · rintro ⟨hq, e⟩
    exact ⟨hq.perm _, by simpa [Function.comp_def] using pull_word e σ.symm⟩
  rintro ⟨hq, e⟩
  exact ⟨by simpa [Function.comp_def] using hq.perm σ,
    by simpa [Function.comp_def] using pull_word e σ⟩

theorem orbit_mass (p : Drawing n) :
    (iid n μ).real (orbit p) = (labels p).card * (iid n μ).real (cell (word p)) := by
  have e : orbit p = ⋃ w ∈ labels p, cell w := by
    ext q
    simp only [orbit, Set.mem_ofPred_eq, Set.mem_iUnion, labels, Finset.mem_image,
      Finset.mem_univ, true_and, cell]
    constructor
    · rintro ⟨sq, σ, h⟩
      refine ⟨_, ⟨σ, rfl⟩, sq, ?_⟩
      funext i j k
      simp [word, h]
    rintro ⟨_, ⟨σ, rfl⟩, sq, h⟩
    refine ⟨sq, σ, fun i j k => ?_⟩
    simpa [word] using congrFun (congrFun (congrFun h i) j) k
  rw [e, cells_mass]
  calc
    _ = ∑ _w ∈ labels p, (iid n μ).real (cell (word p)) := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hw
      exact cell_perm μ p σ
    _ = _ := by simp

def existsWord (w : Pattern n) : Prop := (cell w).Nonempty

theorem extrema (n : ℕ) (hμ : LineNull μ) :
    ∃ p q : Drawing n, Simple p ∧ Simple q ∧ ∀ w : Pattern n, existsWord w →
      (iid n μ).real (cell (word q)) ≤ (iid n μ).real (cell w) ∧
      (iid n μ).real (cell w) ≤ (iid n μ).real (cell (word p)) := by
  classical
  let s := Finset.univ.filter (existsWord (n := n))
  obtain ⟨x, hx, _⟩ := positive_orbit μ n hμ
  have mem (w) : w ∈ s ↔ existsWord w := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hs : s.Nonempty := ⟨word x, (mem _).mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun w => (iid n μ).real (cell w)) hs
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun w => (iid n μ).real (cell w)) hs
  obtain ⟨p, hp, rfl⟩ := (mem a).mp ha
  obtain ⟨q, hq, rfl⟩ := (mem b).mp hb
  exact ⟨p, q, hp, hq, fun w hw => ⟨hmin w ((mem _).mpr hw), hmax w ((mem _).mpr hw)⟩⟩

theorem unlabel (hn : 0 < n) {p q : Drawing n} (hp : Simple p) (hq : Simple q)
    {F : ℝ} (hf : 1 ≤ F)
    (large : n * F * (iid n μ).real (cell (word q)) < (iid n μ).real (cell (word p))) :
    Gap n μ F := by
  have a : (n.factorial : ℝ) ≤ n * ((labels p).card : ℝ) := by
    exact_mod_cast (label_count hp hn).1
  have b : ((labels q).card : ℝ) ≤ n.factorial := by exact_mod_cast (label_count hq hn).2
  have fn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have fpos : 0 < F := by linarith
  have gt : F * (iid n μ).real (orbit q) < (iid n μ).real (orbit p) := by
    rw [orbit_mass, orbit_mass]
    apply lt_of_mul_lt_mul_left _ pos.le
    calc
      _ = ((labels q).card : ℝ) * (n * F * (iid n μ).real (cell (word q))) := by ring
      _ ≤ (n.factorial : ℝ) * (n * F * (iid n μ).real (cell (word q))) :=
        mul_le_mul_of_nonneg_right b (mul_nonneg (by positivity) measureReal_nonneg)
      _ < (n.factorial : ℝ) * (iid n μ).real (cell (word p)) := mul_lt_mul_of_pos_left large fn
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a measureReal_nonneg
  refine ⟨_, _, ⟨p,hp,rfl⟩, ⟨q,hq,rfl⟩, ?_, gt⟩
  intro eq
  rw [eq] at gt
  exact gt.not_ge (le_mul_of_one_le_left measureReal_nonneg hf)

abbrev Split (n h k : ℕ) := (Fin h ⊕ Fin k ⊕ Fin k) ≃ Fin n

def parts {h k : ℕ} (e : Split n h k) (p : Drawing n) : Drawing h × Drawing k × Drawing k :=
  (fun i => p (e (.inl i)), fun i => p (e (.inr (.inl i))), fun i => p (e (.inr (.inr i))))

theorem parts_iid {h k : ℕ} (e : Split n h k) :
    MeasurePreserving (parts e) (iid n μ) ((iid h μ).prod ((iid k μ).prod (iid k μ))) := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ => Point) (fun _ => μ) e.symm
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ => Point) e.symm)) =
      (fun p : Drawing n => p ∘ e) := by
    funext p i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using Equiv.piCongrLeft_apply_apply (fun _ => Point) e.symm p (e i)
  rw [he] at h1
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin h ⊕ Fin k ⊕ Fin k => μ)
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => μ)
  exact ((MeasurePreserving.id (iid h μ)).prod h3).comp (h2.comp h1)

section Reduction
variable {h k r : ℕ} (e : Split n h k)

/-- A purely pointwise description, without probability hypotheses. -/
structure Extension (A B : Set (Drawing h × Drawing k)) where
  words : Finset (Pattern n)
  real : ∀ w ∈ words, existsWord w
  exactOn : ∀ p : Drawing n, Simple p → (parts e p ∈ joint A B ↔ word p ∈ words)

variable {A B : Set (Drawing h × Drawing k)}

theorem extension_mass (hμ : LineNull μ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (s : Extension e A B) :
    ((iid h μ).prod ((iid k μ).prod (iid k μ))).real (joint A B) =
    ∑ w ∈ s.words, (iid n μ).real (cell w) := by
  rw [← (parts_iid μ e).measureReal_preimage (measurable_joint ha hb).nullMeasurableSet,
    ← cells_mass]
  apply measureReal_congr
  filter_upwards [ae_simple n μ hμ] with p hp
  change parts e p ∈ joint A B ↔ p ∈ ⋃ w ∈ s.words, cell w
  rw [s.exactOn p hp]
  simp only [Set.mem_iUnion, cell, Set.mem_ofPred_eq, hp, true_and]
  exact ⟨fun hw => ⟨_, hw, rfl⟩, by rintro ⟨_, hw, rfl⟩; exact hw⟩

theorem extension_comparison (hμ : LineNull μ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (aa : Extension e A A) (bb : Extension e B B) (ab : Extension e A B)
    {L U : ℝ} (_hL : 0 ≤ L) (hU : 0 ≤ U)
    (bounds : ∀ w : Pattern n, existsWord w →
      L ≤ (iid n μ).real (cell w) ∧ (iid n μ).real (cell w) ≤ U) :
    L * ab.words.card ≤ U * Real.sqrt ((aa.words.card : ℝ) * bb.words.card) := by
  have cs := joint_cs (iid h μ) (iid k μ) ha hb
  rw [extension_mass μ e hμ ha hb ab, extension_mass μ e hμ ha ha aa,
    extension_mass μ e hμ hb hb bb] at cs
  let mass := fun w : Pattern n => (iid n μ).real (cell w)
  have upper {C D} (s : Extension e C D) : ∑ w ∈ s.words, mass w ≤ U * s.words.card := by
    simpa [nsmul_eq_mul, mul_comm] using s.words.sum_le_card_nsmul mass U
      (fun w hw => (bounds w (s.real w hw)).2)
  have lower : L * ab.words.card ≤ ∑ w ∈ ab.words, mass w := by
    simpa [nsmul_eq_mul, mul_comm] using ab.words.card_nsmul_le_sum mass L
      (fun w hw => (bounds w (ab.real w hw)).1)
  refine lower.trans ?_
  apply (sq_le_sq₀ (by exact Finset.sum_nonneg fun _ _ => measureReal_nonneg) (by positivity)).mp
  refine cs.trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h := mul_le_mul (upper aa) (upper bb) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
    (by positivity)
  exact h.trans_eq (by ring)

theorem gap_from_extensions (hn : 2^88 ≤ n) (hμ : LineNull μ)
    (hnk : n ≤ 11*k) (hh : h ≤ 9*k) (hr : k ≤ 4*(r+1)) (hr' : 3*k ≤ 4*(k-r))
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (aa : Extension e A A) (bb : Extension e B B) (ab : Extension e A B)
    (ca : aa.words.card ≤ (8*h)^k) (cb : bb.words.card ≤ (8*h)^k)
    (cc : (r+1)^(2*(k-r)) ≤ ab.words.card) :
    Gap n μ ((n : ℝ)^((n : ℝ)/30)) := by
  obtain ⟨p,q,hp,hq,bounds⟩ := extrema μ n hμ
  let L := (iid n μ).real (cell (word q))
  let U := (iid n μ).real (cell (word p))
  let F := (n : ℝ)^((n : ℝ)/30)
  have hf : 1 ≤ F := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have hL : 0 ≤ L := measureReal_nonneg
  have hU : 0 ≤ U := measureReal_nonneg
  rcases hL.eq_or_lt with hz | hl
  · exact gap_of_null μ hμ (orbit q) ⟨q,hq,rfl⟩ (by unfold L at hz; rw [orbit_mass, ← hz, mul_zero]) _
  have cmp := extension_comparison μ e hμ ha hb aa bb ab hL hU bounds
  have ub : Real.sqrt ((aa.words.card : ℝ) * bb.words.card) ≤ (8*h : ℝ)^k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast ca) (by exact_mod_cast cb) (by positivity) (by positivity)
  have big : 2 * (n : ℝ) * F * (8*h : ℝ)^k < ab.words.card :=
    (strict_count_gap hn hnk hh hr hr').trans_le (by exact_mod_cast cc)
  apply unlabel μ (by omega) hp hq hf
  by_contra! small
  have small' : U ≤ 2 * (n : ℝ) * F * L := by
    change U ≤ n * F * L at small
    have hf0 : 0 ≤ F := by linarith
    exact small.trans (by
      rw [mul_assoc 2, mul_assoc 2]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have fin := (cmp.trans (mul_le_mul_of_nonneg_left ub hU)).trans
    (mul_le_mul_of_nonneg_right small' (by positivity))
  linarith only [fin, mul_lt_mul_of_pos_left big hl]

end Reduction
end OrderGap
