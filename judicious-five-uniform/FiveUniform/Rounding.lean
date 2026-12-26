module

public import FiveUniform.Statements
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

section

open Finset Function
noncomputable section
namespace RankFive
variable {V : Type*}
abbrev Family (V : Type*) := Finset (Finset V)

def box (p : V → ℝ) := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1
def fixed (p : V → ℝ) (i : V) := p i = 0 ∨ p i = 1
def flip (p : V → ℝ) := fun i => 1 - p i
def mass (E : Family V) (p : V → ℝ) := ∑ e ∈ E, ∏ i ∈ e, p i
theorem box.flip' {p : V → ℝ} (h : box p) : box (flip p) :=
  fun i => ⟨sub_nonneg.mpr (h i).2, sub_le_self _ (h i).1⟩

section
variable [DecidableEq V] (E : Family V) (p : V → ℝ)
def degree (E : Family V) (i : V) := (E.filter (i ∈ ·)).card
def slope (i : V) := ∑ e ∈ E with i ∈ e, ∏ j ∈ e.erase i, p j

lemma mass_update (i : V) (x : ℝ) :
    mass E (update p i x) = mass E p + (x - p i) * slope E p i := by
  unfold mass slope
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : i ∈ e
  · rw [ite_eq_left h, ← mul_prod_erase _ _ h, ← mul_prod_erase e p h, update_self]
    have H : ∏ j ∈ e.erase i, update p i x j = ∏ j ∈ e.erase i, p j :=
      prod_congr rfl (fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
    rw [H]
    ring
  · rw [ite_eq_right h, mul_zero, add_zero]
    exact prod_congr rfl fun j hj => update_of_ne (by rintro rfl; contradiction) _ _

lemma slope_mono {p q : V → ℝ} (hp : box p) (h : p ≤ q) (i : V) :
    slope E p i ≤ slope E q i :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun j _ => (hp j).1) (fun j _ => h j)

lemma slope_nn {p : V → ℝ} (hp : box p) (i : V) : 0 ≤ slope E p i :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => (hp j).1

lemma flip_update (i : V) (x : ℝ) :
    flip (update p i x) = update (flip p) i (1-x) := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip,h]

lemma box.upd {p : V → ℝ} (hp : box p) (i : V) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    box (update p i x) := by
  intro j
  by_cases h : j = i
  · subst j; simpa using hx
  · simpa [h] using hp j

lemma pair_mass {p : V → ℝ} (hp : box p) {i j : V} (h : i ≠ j)
    {x y : ℝ} (hx : p i ≤ x) (hy : y ≤ p j) :
    mass E (update (update p i x) j y) ≤
      mass E p + (x-p i)*slope E p i + (y-p j)*slope E p j := by
  rw [mass_update, mass_update, update_of_ne h.symm]
  apply add_le_add_right
  apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hy)
  apply slope_mono E hp
  intro k
  by_cases hk : k = i
  · subst k; simpa using hx
  · simp [hk]

private lemma choose_step {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (h : a*d ≤ b*c) (hx : x < 1) (hy : 0 < y) :
    ∃ u v : ℝ, x ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ y ∧ (u = 1 ∨ v = 0) ∧
      (u-x)*a ≤ (y-v)*b ∧ (y-v)*d ≤ (u-x)*c := by
  rcases ha.eq_or_lt with ha|ha
  · refine ⟨1,y,hx.le,le_rfl,hy.le,le_rfl,.inl rfl,?_,?_⟩
    · simp [← ha]
    · simpa using mul_nonneg (sub_nonneg.mpr hx.le) hc
  by_cases H : y*b ≤ (1-x)*a
  · refine ⟨x+y*b/a,0,le_add_of_nonneg_right (by positivity),?_,le_rfl,hy.le,.inr rfl,?_,?_⟩
    · exact (le_sub_iff_add_le'.mp ((div_le_iff₀ ha).mpr H))
    · rw [add_sub_cancel_left, div_mul_cancel₀ _ ha.ne', sub_zero]
    · rw [add_sub_cancel_left, sub_zero, div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hb' : 0 < b := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hx.le) ha.le) (lt_of_not_ge H)) hy.le
  refine ⟨1,y-(1-x)*a/b,hx.le,le_rfl,sub_nonneg.mpr ((div_le_iff₀ hb').mpr (le_of_not_ge H)),
    sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) ha.le) hb),
    .inl rfl,?_,?_⟩
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hb'.ne']
  · rw [sub_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ hb']
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.le)]

lemma ordered_step {p : V → ℝ} (hp : box p) {i j : V} (h : i ≠ j)
    (hi : ¬ fixed p i) (hj : ¬ fixed p j)
    (hord : slope E p i * slope E (flip p) j ≤ slope E p j * slope E (flip p) i) :
    ∃ q, box q ∧ mass E q ≤ mass E p ∧ mass E (flip q) ≤ mass E (flip p) ∧
      (fixed q i ∨ fixed q j) ∧ ∀ k, k ≠ i → k ≠ j → q k = p k := by
  obtain ⟨u,v,hu,hu',hv,hv',he,hr,hb⟩ := choose_step
    (slope_nn E hp i) (slope_nn E hp j) (slope_nn E hp.flip' i) (slope_nn E hp.flip' j)
    hord ((hp i).2.lt_of_ne (fun e => hi (.inr e)))
    ((hp j).1.lt_of_ne (fun e => hj (.inl e.symm)))
  refine ⟨update (update p i u) j v,
    (hp.upd i ⟨(hp i).1.trans hu,hu'⟩).upd j ⟨hv,hv'.trans (hp j).2⟩,
    (pair_mass E hp h hu hv').trans ?_,?_,?_,?_⟩
  · linarith
  · rw [flip_update,flip_update,update_comm h]
    apply (pair_mass E hp.flip' h.symm (sub_le_sub_left hv' 1) (sub_le_sub_left hu 1)).trans
    unfold flip at *
    linarith
  · simp [fixed,h]
    tauto
  · intro k hki hkj
    simp [hki,hkj]

open scoped Classical
lemma round_except (S : Finset V) {p : V → ℝ} (hp : box p) :
    ∃ q, box q ∧ mass E q ≤ mass E p ∧ mass E (flip q) ≤ mass E (flip p) ∧
      (∀ i ∉ S, q i = p i) ∧ (S.filter fun i => ¬ fixed q i).card ≤ 1 := by
  classical
  by_cases hsmall : (S.filter fun i => ¬ fixed p i).card ≤ 1
  · exact ⟨p,hp,le_rfl,le_rfl,fun _ _ => rfl,hsmall⟩
  obtain ⟨i,hi,j,hj,h⟩ := one_lt_card.mp (lt_of_not_ge hsmall)
  obtain ⟨his,hi⟩ := mem_filter.mp hi
  obtain ⟨hjs,hj⟩ := mem_filter.mp hj
  obtain ⟨q,hq,hr,hb,he,hout⟩ : ∃ q, box q ∧ mass E q ≤ mass E p ∧
      mass E (flip q) ≤ mass E (flip p) ∧ (fixed q i ∨ fixed q j) ∧
      ∀ k, k ≠ i → k ≠ j → q k = p k := by
    rcases le_total (slope E p i * slope E (flip p) j) (slope E p j * slope E (flip p) i) with H|H
    · exact ordered_step E hp h hi hj H
    · obtain ⟨q,a,b,c,d,e⟩ := ordered_step E hp h.symm hj hi H
      exact ⟨q,a,b,c,d.symm,fun k u v => e k v u⟩
  obtain ⟨r,a,b,c,d,e⟩ := round_except S hq
  exact ⟨r,a,b.trans hr,c.trans hb,fun k hk =>
    (d k hk).trans (hout k (by grind) (by grind)),e⟩
termination_by (S.filter fun i => ¬ fixed p i).card
decreasing_by
  apply card_lt_card
  constructor
  · intro k hk
    simp only [mem_filter] at *
    unfold fixed at *
    by_cases a : k = i
    · subst k; tauto
    by_cases b : k = j
    · subst k; tauto
    rw [hout k a b] at hk
    exact hk
  · intro sub
    have a := sub (mem_filter.mpr ⟨his,hi⟩)
    have b := sub (mem_filter.mpr ⟨hjs,hj⟩)
    simp only [mem_filter] at a b
    tauto

omit [DecidableEq V] in
lemma prod_le_coord {p : V → ℝ} (hp : box p) {e : Finset V} {j : V} (hj : j ∈ e) :
    ∏ k ∈ e, p k ≤ p j := by
  simpa using (prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hj)
    (fun k _ => (hp k).1) (fun k _ _ => (hp k).2))

lemma slope_budget (hE : Uniform E) {p : V → ℝ} (hp : box p) (i : V) :
    slope E p i + slope E (flip p) i ≤ degree E i := by
  unfold slope degree
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ E.filter (i ∈ ·), (1:ℝ) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨he,hi⟩ := mem_filter.mp he
      have hcard : (e.erase i).card = 4 := by rw [card_erase_of_mem hi,hE e he]
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (e.erase i).card by omega)
      exact (add_le_add (prod_le_coord hp hj) (prod_le_coord hp.flip' hj)).trans
        (by unfold flip; linarith)
    _ = _ := by simp

lemma round_one (hE : Uniform E) {p : V → ℝ} (hp : box p) (i : V) :
    ∃ q, box q ∧ fixed q i ∧ (∀ j, j ≠ i → q j = p j) ∧
    mass E q ≤ mass E p + degree E i / (4:ℝ) ∧
    mass E (flip q) ≤ mass E (flip p) + degree E i / (4:ℝ) := by
  have h := slope_budget E hE hp i
  have hx := hp i
  have hd : (0:ℝ) ≤ degree E i := by positivity
  by_cases H : (1-p i)*slope E p i ≤ degree E i / (4:ℝ)
  · refine ⟨update p i 1,hp.upd i ⟨zero_le_one,le_rfl⟩,.inr (update_self ..),
      fun j hj => update_of_ne hj _ _,?_,?_⟩
    · rw [mass_update]; linarith
    rw [flip_update,mass_update]
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (show 1-1-flip p i ≤ 0 by simpa using (hp.flip' i).1) (slope_nn E hp.flip' i)
    linarith
  refine ⟨update p i 0,hp.upd i ⟨le_rfl,zero_le_one⟩,.inl (update_self ..),
    fun j hj => update_of_ne hj _ _,?_,?_⟩
  · rw [mass_update]
    nlinarith [mul_nonneg hx.1 (slope_nn E hp i)]
  rw [flip_update,mass_update]
  have hcost : p i * slope E (flip p) i ≤ degree E i / (4:ℝ) := by
    by_contra! hbad
    have hpos : p i > 0 := pos_of_mul_pos_left (by linarith : 0 < p i * slope E (flip p) i)
      (slope_nn E hp.flip' i)
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge H) hpos,
      mul_le_mul_of_nonneg_left hbad.le (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left h (mul_nonneg hpos.le (sub_nonneg.mpr hx.2)),
      mul_nonneg hd (sq_nonneg (p i - 1/2))]
  unfold flip at *
  linarith
end
end RankFive
end

end

section

open Finset Function
open scoped Classical
noncomputable section
namespace RankFive
variable {V : Type*} [DecidableEq V] {E F : Family V} {p : V → ℝ}

omit [DecidableEq V] in
lemma mass_nn (E : Family V) (hp : box p) : 0 ≤ mass E p :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => (hp i).1

omit [DecidableEq V] in
lemma mass_sub (h : F ⊆ E) (hp : box p) : mass F p ≤ mass E p :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => prod_nonneg fun i _ => (hp i).1

lemma mass_restore (h : F ⊆ E) (hp : box p) :
    mass E p ≤ mass F p + ((E \ F).card : ℝ) := by
  unfold mass
  rw [← sum_sdiff h, add_comm]
  apply add_le_add_right
  simpa using (sum_le_sum (s := E \ F) fun e _ =>
    prod_le_one₀ (s := e) (fun i _ => (hp i).1) (fun i _ => (hp i).2))

omit [DecidableEq V] in
lemma mass_inside (E : Family V) (c : V → Bool) (b : Bool)
    (h : ∀ e ∈ E, ∀ i ∈ e, p i = if c i = b then 1 else 0) :
    mass E p = (inside E c b : ℝ) := by
  unfold inside mass
  simp only [← sum_boole]
  refine sum_congr rfl fun e he => ?_
  by_cases H : ∀ i ∈ e, c i = b
  · rw [ite_eq_left H]
    exact prod_eq_one fun i hi => (h e he i hi).trans (ite_eq_left (H i hi))
  rw [ite_eq_right H]
  push Not at H
  obtain ⟨i,hi,hb⟩ := H
  exact prod_eq_zero hi ((h e he i hi).trans (ite_eq_right hb))

omit [DecidableEq V] in
lemma bound_fixed {t : ℝ} (hi : ∀ e ∈ E, ∀ i ∈ e, fixed p i)
    (hr : mass E p ≤ t) (hb : mass E (flip p) ≤ t) : Bound E t := by
  let c := fun i => decide (p i = 1)
  refine ⟨c,fun b => ?_⟩
  cases b
  · rw [← mass_inside (p := flip p)]
    · exact hb
    intro e he i h
    rcases hi e he i h with a|a <;> simp [c,flip,a]
  · rw [← mass_inside (p := p)]
    · exact hr
    intro e he i h
    rcases hi e he i h with a|a <;> simp [c,a]

def support (E : Family V) := E.biUnion id

lemma mem_support {e : Finset V} {i : V} (he : e ∈ E) (hi : i ∈ e) :
    i ∈ support E := mem_biUnion.mpr ⟨e,he,hi⟩

omit [DecidableEq V] in
lemma get_exception {S : Finset V} (h : (S.filter fun i => ¬ fixed p i).card ≤ 1) :
    (∀ i ∈ S, fixed p i) ∨ ∃ i ∈ S, ∀ j ∈ S, j ≠ i → fixed p j := by
  by_cases H : ∀ i ∈ S, fixed p i
  · exact .inl H
  push Not at H
  obtain ⟨i,hi,hn⟩ := H
  exact .inr ⟨i,hi,fun j hj hji => by
    by_contra hh
    exact hji (card_le_one.mp h j (mem_filter.mpr ⟨hj,hh⟩) i (mem_filter.mpr ⟨hi,hn⟩))⟩

lemma round_low (hE : Uniform E) (hp : box p) (H : Finset V)
    (hi : ∀ i ∈ H, fixed p i) {D : ℝ} (hd : 0 ≤ D)
    (hdeg : ∀ i ∉ H, (degree E i : ℝ) ≤ D) :
    ∃ q, box q ∧ (∀ e ∈ E, ∀ i ∈ e, fixed q i) ∧
      mass E q ≤ mass E p + D/4 ∧ mass E (flip q) ≤ mass E (flip p) + D/4 := by
  obtain ⟨q,hq,hr,hb,hout,hs⟩ := round_except E (support E \ H) hp
  have hh (i : V) (h : i ∈ H) : fixed q i := by
    unfold fixed
    rw [hout i (by simp [h])]
    exact hi i h
  rcases get_exception hs with he|⟨i,hi',he⟩
  · refine ⟨q,hq,?_,by linarith,by linarith⟩
    intro e h i h'
    by_cases hH : i ∈ H
    · exact hh i hH
    exact he i (mem_sdiff.mpr ⟨mem_support h h',hH⟩)
  obtain ⟨r,hr',hfix,ho,ha,hb'⟩ := round_one E hE hq i
  have := hdeg i (mem_sdiff.mp hi').2
  refine ⟨r,hr',?_,by linarith,by linarith⟩
  intro e h j hj
  by_cases hji : j = i
  · subst j; exact hfix
  unfold fixed
  rw [ho j hji]
  by_cases hH : j ∈ H
  · exact hh j hH
  exact he j (mem_sdiff.mpr ⟨mem_support h hj,hH⟩) hji

lemma restore {t : ℝ} (h : F ⊆ E) (hf : Bound F t) :
    Bound E (t + ((E \ F).card : ℝ)) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨c,fun b => ?_⟩
  let q := fun i => if c i = b then (1:ℝ) else 0
  have hq : box q := by intro i; simp [q]; split <;> simp
  have hm (G : Family V) := mass_inside (p := q) G c b (fun _ _ _ _ => rfl)
  rw [← hm]
  apply (mass_restore h hq).trans
  rw [hm]
  exact add_le_add_left (hc b) _

lemma fair_round (E : Family V) (hp : box p) (S : Finset V) :
    ∃ q, box q ∧ (∀ i ∈ S, fixed q i) ∧
      mass E q + mass E (flip q) ≤ mass E p + mass E (flip p) := by
  obtain ⟨q,hq,hr,hb,_,hs⟩ := round_except E S hp
  rcases get_exception hs with he|⟨i,_,he⟩
  · exact ⟨q,hq,he,add_le_add hr hb⟩
  have step (x : ℝ) (hx : x = 0 ∨ x = 1) :
      ∀ j ∈ S, fixed (update q i x) j := by
    intro j hj
    by_cases h : j = i
    · subst j; simpa only [fixed,update_self]
    unfold fixed
    rw [update_of_ne h]
    exact he j hj h
  have a := (hq i).1
  have b := (hq i).2
  rcases le_total (slope E q i) (slope E (flip q) i) with h|h
  · refine ⟨_,hq.upd i ⟨zero_le_one,le_rfl⟩,step 1 (.inr rfl),?_⟩
    rw [flip_update,mass_update,mass_update]
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr b)
    unfold flip at *
    linarith
  · refine ⟨_,hq.upd i ⟨le_rfl,zero_le_one⟩,step 0 (.inl rfl),?_⟩
    rw [flip_update,mass_update,mass_update]
    have := mul_le_mul_of_nonneg_left h a
    unfold flip at *
    linarith

lemma fair (hE : Uniform E) : Bound E ((E.card : ℝ)/16) := by
  let p := fun _ : V => (1:ℝ)/2
  have hp : box p := fun _ => by norm_num [p]
  obtain ⟨q,hq,hi,h⟩ := fair_round E hp (support E)
  have hf : flip p = p := by funext i; norm_num [flip,p]
  have hm : mass E p = E.card / (32:ℝ) := by
    unfold mass
    calc
      _ = ∑ _e ∈ E, (1:ℝ)/32 := sum_congr rfl fun e he => by
        simp only [p,prod_const,hE e he]
        norm_num
      _ = _ := by simp; ring
  rw [hf,hm] at h
  exact bound_fixed (p := q) (fun _ he i hi' => hi i (mem_support he hi'))
    (by linarith [mass_nn E hq.flip']) (by linarith [mass_nn E hq])
end RankFive
end

end

section

open Filter Asymptotics

namespace RankFive

/-- The same error function works simultaneously for all ground types. -/
theorem asymptotic.{u} (h : ∀ V : Type u, Explicit V) : Asymptotic.{u} := by
  have hpow : (fun x : ℝ => x ^ (4 / 5 : ℝ)) =o[atTop] (fun x : ℝ => x) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using fun he => (hx.ne' he).elim
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show -(1 / 5 : ℝ) = 4 / 5 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
  refine ⟨fun m => 4 * (m : ℝ) ^ (4 / 5 : ℝ), ?_, fun {W} => h W⟩
  exact (hpow.comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left 4

end RankFive

end

section

open Filter Asymptotics
open scoped Topology

namespace RankFive

theorem uniform_complete (n : ℕ) : Uniform (complete n) := by
  intro e he
  exact (Finset.mem_powersetCard.mp he).2

theorem card_complete (n : ℕ) : (complete n).card = n.choose 5 := by
  simp [complete]

theorem inside_complete {n : ℕ} (c : Fin n → Bool) (b : Bool) :
    inside (complete n) c b =
      (Finset.univ.filter fun v => c v = b).card.choose 5 := by
  classical
  unfold inside complete
  rw [← Finset.card_powersetCard]
  congr 1
  ext e
  simp [Finset.mem_powersetCard, Finset.subset_iff, and_comm]

/-- A larger color class in the complete hypergraph spans at least
`choose (⌈n/2⌉) 5` edges, including when the latter is zero. -/
theorem complete_lower_bound {n : ℕ} (c : Fin n → Bool) :
    ∃ b, ((n + 1) / 2).choose 5 ≤ inside (complete n) c b := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => c v = true)
  simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at h
  by_cases h' : (n + 1) / 2 ≤ (Finset.univ.filter fun v => c v = true).card
  · exact ⟨true, by rw [inside_complete]; exact Nat.choose_le_choose _ h'⟩
  · refine ⟨false, ?_⟩
    rw [inside_complete]
    apply Nat.choose_le_choose
    omega

/-- Bounding each falling factorial factor separately avoids limits of
ratios of binomial coefficients. -/
private theorem choose_ratio_bound (n k : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : x * n ≤ ((k - 4 : ℕ) : ℝ)) :
    x ^ 5 * n.choose 5 ≤ (k.choose 5 : ℝ) := by
  calc
    _ ≤ x ^ 5 * ((n : ℝ) ^ 5 / Nat.factorial 5) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div 5 n) (pow_nonneg hx _)
    _ = (x * n) ^ 5 / Nat.factorial 5 := by rw [mul_pow, mul_div_assoc]
    _ ≤ ((k - 4 : ℕ) : ℝ) ^ 5 / Nat.factorial 5 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hx (Nat.cast_nonneg n)) h _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [show k - 4 = k + 1 - 5 by omega]
      exact Nat.pow_le_choose 5 k

theorem tendsto_card_complete : Tendsto (fun n : ℕ => (complete n).card) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (m + 4)] with n hn
  rw [card_complete]
  refine le_trans ?_ (Nat.choose_le_choose 5 hn)
  clear hn n
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_add, Nat.choose_succ_succ _ 4]
    have hp : 0 < (m + 4).choose 4 := Nat.choose_pos (by omega)
    change m + 1 ≤ (m + 4).choose 4 + (m + 4).choose 5
    omega

theorem sharp : Sharp := by
  intro a ha r hr
  let ε : ℝ := (1 / 32 - a) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hc := tendsto_card_complete
  let x := fun n : ℕ => (1 / 2 : ℝ) - 4 / (n : ℝ)
  have hx : Tendsto x atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [x, sub_zero] using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 4).const_sub (1 / 2 : ℝ)
  have hs : a + ε < (1 / 2 : ℝ) ^ 5 := by unfold ε; linarith
  filter_upwards [hc.eventually (hr.def hε), hc.eventually (eventually_gt_atTop 0),
    hx.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (hx.pow 5).eventually (lt_mem_nhds hs), eventually_ge_atTop 8] with n hsmall hm hx0 hx5 hn
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hsmall
  have hsize : x n * n ≤ (((n + 1) / 2 - 4 : ℕ) : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hh : (n : ℝ) ≤ 2 * (((n + 1) / 2 - 4 : ℕ) : ℝ) + 8 := by
      exact_mod_cast (show n ≤ 2 * ((n + 1) / 2 - 4) + 8 by omega)
    unfold x
    rw [sub_mul, div_mul_cancel₀ _ hn0]
    linarith
  rintro ⟨c, hbound⟩
  obtain ⟨b, hb⟩ := complete_lower_bound c
  have hratio := choose_ratio_bound n ((n + 1) / 2) (x n) hx0.le hsize
  rw [← card_complete] at hratio
  have hlow := hratio.trans (Nat.cast_le.mpr hb)
  have hgt := mul_lt_mul_of_pos_right hx5 (Nat.cast_pos.mpr hm : (0 : ℝ) < (complete n).card)
  linarith [hbound b, (le_abs_self _).trans hsmall]

end RankFive

end
