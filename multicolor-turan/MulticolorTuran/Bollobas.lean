module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Insert
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Bollobás's bound for cancellative triple systems

A triple system is cancellative when no edge contains the symmetric difference of two other
edges.  Bollobás (1974) proved that such a system on `n` points has at most `n ^ 3 / 27` triples.
The proof below uses weights.  Take an optimal weight vector on the simplex, move weight between
points whose pair is not covered, and look at the link of the heaviest point.
-/

open Finset

namespace MulticolorTuran.Bollobas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight polynomial of a set system. -/
noncomputable def poly (E : Finset (Finset V)) (w : V → ℝ) : ℝ := ∑ e ∈ E, ∏ v ∈ e, w v

/-- Nonnegative weights with sum one. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

omit [DecidableEq V] in
lemma isCompact_simplex : IsCompact (simplex V) := by
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {w : V → ℝ | ∀ v, 0 ≤ w v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {w : V → ℝ | ∑ v, w v = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · intro w hw v _
    exact ⟨hw.1 v, hw.2 ▸ single_le_sum (fun v _ => hw.1 v) (mem_univ v)⟩

/-- No edge contains the symmetric difference `{c, d}` of the edges `{a, b, c}`, `{a, b, d}`. -/
@[expose] public def Cancellative (E : Finset (Finset V)) : Prop :=
  ∀ a b c d, c ≠ d → a ≠ b → ({a, b, c} : Finset V) ∈ E → ({a, b, d} : Finset V) ∈ E →
    ∀ e ∈ E, c ∈ e → d ∈ e → False

/-- The support of a weight vector. -/
noncomputable def supp (w : V → ℝ) : Finset V := univ.filter fun v => w v ≠ 0

omit [Fintype V] in
/-- Moving the weight of `v` to `u` when no edge inside the support contains both. -/
lemma shift_ge {E : Finset (Finset V)} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {u v : V} (huv : u ≠ v)
    (hcov : ∀ e ∈ E, u ∈ e → v ∈ e → ∃ z ∈ e, w z = 0 ∧ z ≠ u ∧ z ≠ v)
    (hle : ∑ e ∈ E, (if v ∈ e ∧ u ∉ e then ∏ z ∈ e.erase v, w z else 0) ≤
      ∑ e ∈ E, (if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, w z else 0)) :
    poly E w ≤ poly E (Function.update (Function.update w u (w u + w v)) v 0) := by
  set w' := Function.update (Function.update w u (w u + w v)) v 0 with hw'
  have hu' : w' u = w u + w v := by simp [hw', huv]
  have hv' : w' v = 0 := by simp [hw']
  have ho : ∀ z, z ≠ u → z ≠ v → w' z = w z := by
    intro z h1 h2; simp [hw', h1, h2]
  have key : poly E w' - poly E w =
      w v * (∑ e ∈ E, (if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, w z else 0)) -
      w v * ∑ e ∈ E, (if v ∈ e ∧ u ∉ e then ∏ z ∈ e.erase v, w z else 0) := by
    unfold poly
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases h1 : u ∈ e <;> by_cases h2 : v ∈ e
    · obtain ⟨z, hz, hz0, hzu, hzv⟩ := hcov e he h1 h2
      rw [prod_eq_zero hz hz0, prod_eq_zero h2 hv']
      simp [h1, h2]
    · have : ∏ z ∈ e.erase u, w' z = ∏ z ∈ e.erase u, w z :=
        prod_congr rfl fun z hz => ho z (ne_of_mem_erase hz)
          (fun h => h2 (h ▸ mem_of_mem_erase hz))
      rw [← mul_prod_erase e w h1, ← mul_prod_erase e w' h1, this, hu']
      simp [h1, h2]; ring
    · rw [← mul_prod_erase e w h2, prod_eq_zero h2 hv']
      simp [h1, h2]
    · have : ∏ z ∈ e, w' z = ∏ z ∈ e, w z :=
        prod_congr rfl fun z hz => ho z (fun h => h1 (h ▸ hz)) (fun h => h2 (h ▸ hz))
      simp [h1, h2, this]
  have := mul_le_mul_of_nonneg_left hle (hw v)
  linarith

/-- Weight can be moved, without decreasing `poly`, until every pair of the support lies in an
edge contained in the support. -/
lemma exists_covered {E : Finset (Finset V)} :
    ∀ (N : ℕ) (w : V → ℝ), (supp w).card = N → w ∈ simplex V →
      ∃ w' ∈ simplex V, poly E w ≤ poly E w' ∧
        ∀ u v, u ≠ v → w' u ≠ 0 → w' v ≠ 0 → ∃ e ∈ E, u ∈ e ∧ v ∈ e ∧ ∀ z ∈ e, w' z ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hN hw
  by_cases hgood : ∀ u v, u ≠ v → w u ≠ 0 → w v ≠ 0 →
      ∃ e ∈ E, u ∈ e ∧ v ∈ e ∧ ∀ z ∈ e, w z ≠ 0
  · exact ⟨w, hw, le_rfl, hgood⟩
  push Not at hgood
  obtain ⟨u, v, huv, hu, hv, hno⟩ := hgood
  have hcov : ∀ a b, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
      ∀ e ∈ E, a ∈ e → b ∈ e → ∃ z ∈ e, w z = 0 ∧ z ≠ a ∧ z ≠ b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) e he h1 h2
    · obtain ⟨z, hz, hz0⟩ := hno e he h1 h2
      exact ⟨z, hz, hz0, fun h => hu (h ▸ hz0), fun h => hv (h ▸ hz0)⟩
    · obtain ⟨z, hz, hz0⟩ := hno e he h2 h1
      exact ⟨z, hz, hz0, fun h => hv (h ▸ hz0), fun h => hu (h ▸ hz0)⟩
  -- the general shift
  have step : ∀ a b, (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
      ∑ e ∈ E, (if b ∈ e ∧ a ∉ e then ∏ z ∈ e.erase b, w z else 0) ≤
      ∑ e ∈ E, (if a ∈ e ∧ b ∉ e then ∏ z ∈ e.erase a, w z else 0) →
      ∃ w' ∈ simplex V, poly E w ≤ poly E w' ∧
        ∀ u v, u ≠ v → w' u ≠ 0 → w' v ≠ 0 → ∃ e ∈ E, u ∈ e ∧ v ∈ e ∧ ∀ z ∈ e, w' z ≠ 0 := by
    intro a b hab hle
    have hne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm]
    have ha : w a ≠ 0 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb : w b ≠ 0 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hge := shift_ge hw.1 hne (hcov a b hab) hle
    set w' := Function.update (Function.update w a (w a + w b)) b 0 with hw'
    have hsimp : w' ∈ simplex V := by
      constructor
      · intro z
        by_cases h1 : z = b
        · simp [hw', h1]
        by_cases h2 : z = a
        · subst h2; simpa [hw', h1] using add_nonneg (hw.1 z) (hw.1 b)
        · simpa [hw', h1, h2] using hw.1 z
      · rw [← hw.2, hw', sum_update_of_mem (mem_univ b), ← add_sum_erase univ w (mem_univ b),
          zero_add]
        have ha' : a ∈ univ \ {b} := by simp [hne]
        rw [sum_update_of_mem ha', ← erase_eq, ← add_sum_erase (univ.erase b) w
          (by simp [hne] : a ∈ univ.erase b), ← erase_eq]
        ring
    have hlt : (supp w').card < N := by
      rw [← hN]
      apply card_lt_card
      refine ⟨?_, fun h => ?_⟩
      · intro z hz
        simp only [supp, mem_filter, mem_univ, true_and] at hz ⊢
        by_cases h1 : z = b
        · subst h1; exact hb
        by_cases h2 : z = a
        · subst h2; exact ha
        · simpa [hw', h1, h2] using hz
      · have := h (by simpa [supp] using hb : b ∈ supp w)
        simp [supp, hw'] at this
    obtain ⟨w'', h1, h2, h3⟩ := ih _ hlt w' rfl hsimp
    exact ⟨w'', h1, hge.trans h2, h3⟩
  rcases le_total
      (∑ e ∈ E, (if v ∈ e ∧ u ∉ e then ∏ z ∈ e.erase v, w z else 0))
      (∑ e ∈ E, (if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, w z else 0)) with h | h
  · exact step u v (Or.inl ⟨rfl, rfl⟩) h
  · exact step v u (Or.inr ⟨rfl, rfl⟩) h

/-- The link weight of `x`. -/
noncomputable def link (E : Finset (Finset V)) (w : V → ℝ) (x : V) : ℝ :=
  ∑ e ∈ E, if x ∈ e then ∏ z ∈ e.erase x, w z else 0

omit [Fintype V] [DecidableEq V] in
lemma poly_smul {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 3) (w : V → ℝ) (s : ℝ) :
    poly E (fun v => s * w v) = s ^ 3 * poly E w := by
  unfold poly
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_mul_distrib, prod_const, hE e he]

omit [Fintype V] in
lemma poly_update (E : Finset (Finset V)) (w : V → ℝ) (x : V) (t : ℝ) :
    poly E (Function.update w x (w x - t)) = poly E w - t * link E w x := by
  unfold poly link
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x ∈ e
  · rw [prod_update_of_mem h, ite_eq_left h, ← mul_prod_erase e w h, erase_eq]; ring
  · rw [prod_update_of_notMem h, ite_eq_right h]; ring

/-- First order optimality at a maximum of `poly`. -/
lemma three_mul_le_link {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 3) {w : V → ℝ}
    (hw : w ∈ simplex V) (hmax : ∀ y ∈ simplex V, poly E y ≤ poly E w)
    {x : V} (hx : 0 < w x) : 3 * poly E w ≤ link E w x := by
  have hP : 0 ≤ poly E w := sum_nonneg fun e _ => prod_nonneg fun v _ => hw.1 v
  have hx1 : w x ≤ 1 := hw.2 ▸ single_le_sum (fun v _ => hw.1 v) (mem_univ x)
  have main : ∀ t, 0 < t → t < w x → poly E w * (3 - 3 * t) ≤ link E w x := by
    intro t ht0 ht
    have hs : 0 < 1 - t := by linarith
    have hy : (fun v => (1 - t)⁻¹ * Function.update w x (w x - t) v) ∈ simplex V := by
      constructor
      · intro v
        refine mul_nonneg (inv_nonneg.2 hs.le) ?_
        by_cases h : v = x
        · subst h; simp; linarith
        · simpa [h] using hw.1 v
      · rw [← mul_sum, sum_update_of_mem (mem_univ x), ← erase_eq]
        have := add_sum_erase univ w (mem_univ x)
        rw [hw.2] at this
        rw [show w x - t + ∑ z ∈ univ.erase x, w z = 1 - t by linarith]
        exact inv_mul_cancel₀ hs.ne'
    have h := hmax _ hy
    rw [poly_smul hE, poly_update, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
    have h2 : t * (poly E w * (3 - 3 * t)) ≤ t * link E w x := by
      nlinarith [mul_nonneg hP (pow_nonneg ht0.le 3)]
    exact le_of_mul_le_mul_left h2 ht0
  by_contra hcon
  push Not at hcon
  have hPpos : 0 < poly E w := by
    rcases hP.eq_or_lt with h | h
    · exfalso
      have : 0 ≤ link E w x := sum_nonneg fun e _ => by
        split_ifs
        · exact prod_nonneg fun v _ => hw.1 v
        · exact le_rfl
      linarith
    · exact h
  set δ := (3 * poly E w - link E w x) / (6 * poly E w) with hδ
  have hδ0 : 0 < δ := by apply div_pos <;> linarith
  have hm := main (min δ (w x / 2)) (lt_min hδ0 (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))
  have h1 : min δ (w x / 2) * (6 * poly E w) ≤ 3 * poly E w - link E w x := by
    calc _ ≤ δ * (6 * poly E w) := by gcongr; exact min_le_left _ _
      _ = _ := by rw [hδ]; field_simp
  nlinarith

/-- **Bollobás (1974), weighted form.** -/
theorem poly_le {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 3) (hc : Cancellative E)
    {w₀ : V → ℝ} (hw₀ : w₀ ∈ simplex V) : poly E w₀ ≤ 1 / 27 := by
  have hcont : Continuous (poly E) := by unfold poly; fun_prop
  obtain ⟨w₁, hw₁, hmax₁⟩ :=
    isCompact_simplex.exists_isMaxOn ⟨w₀, hw₀⟩ hcont.continuousOn
  obtain ⟨w, hw, hge, hcov⟩ := exists_covered _ w₁ rfl hw₁
  have hmax : ∀ y ∈ simplex V, poly E y ≤ poly E w := fun y hy => (hmax₁ hy).trans hge
  refine (hmax _ hw₀).trans ?_
  have hne : (univ : Finset V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hw.2
    rw [h] at this
    simp at this
  obtain ⟨x, -, hx⟩ := exists_max_image univ w hne
  have hx' : ∀ v, w v ≤ w x := fun v => hx v (mem_univ v)
  have hxpos : 0 < w x := by
    by_contra h
    have h0 : ∀ v, w v = 0 := fun v => le_antisymm ((hx' v).trans (not_lt.1 h)) (hw.1 v)
    have := hw.2
    simp [h0] at this
  have hopt := three_mul_le_link hE hw hmax hxpos
  -- edges at `x` inside the support
  set S := E.filter fun e => x ∈ e ∧ ∀ z ∈ e, w z ≠ 0 with hS
  have hlink : link E w x = ∑ e ∈ S, ∏ z ∈ e.erase x, w z := by
    unfold link
    rw [hS, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : x ∈ e
    · by_cases h2 : ∀ z ∈ e, w z ≠ 0
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
        push Not at h2
        obtain ⟨z, hz, hz0⟩ := h2
        exact prod_eq_zero (mem_erase.2 ⟨fun h => hxpos.ne' (h ▸ hz0), hz⟩) hz0
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
  -- the link is a matching
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint fun e => e.erase x := by
    intro e he f hf hef
    rw [Function.onFun, disjoint_left]
    intro y hye hyf
    apply hef
    simp only [hS, coe_filter, Set.mem_ofPred_eq] at he hf
    obtain ⟨hyx, hye⟩ := mem_erase.1 hye
    have hyf := mem_of_mem_erase hyf
    have third : ∀ g ∈ E, x ∈ g → y ∈ g → ∃ c, c ≠ x ∧ c ≠ y ∧ g = {x, y, c} := by
      intro g hg h1 h2
      have hcard : ((g.erase x).erase y).card = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hyx, h2⟩), card_erase_of_mem h1, hE g hg]
      obtain ⟨c, hc⟩ := card_eq_one.1 hcard
      have hcm : c ∈ (g.erase x).erase y := hc ▸ mem_singleton_self c
      refine ⟨c, ne_of_mem_erase (mem_of_mem_erase hcm), ne_of_mem_erase hcm, ?_⟩
      rw [← insert_erase h1, ← insert_erase (mem_erase.2 ⟨hyx, h2⟩), hc]
    obtain ⟨c, hcx, hcy, rfl⟩ := third e he.1 he.2.1 hye
    obtain ⟨d, hdx, hdy, rfl⟩ := third f hf.1 hf.2.1 hyf
    by_cases hcd : c = d
    · rw [hcd]
    exfalso
    obtain ⟨g, hg, h1, h2, -⟩ := hcov c d hcd (he.2.2 c (by simp)) (hf.2.2 d (by simp))
    exact hc x y c d hcd (Ne.symm hyx) he.1 hf.1 g hg h1 h2
  have hsum : ∑ e ∈ S, ∑ z ∈ e.erase x, w z ≤ 1 - w x := by
    rw [← sum_biUnion hdisj]
    have h1 : S.biUnion (fun e => e.erase x) ⊆ univ.erase x := by
      intro z hz
      obtain ⟨e, -, hz⟩ := mem_biUnion.1 hz
      exact mem_erase.2 ⟨ne_of_mem_erase hz, mem_univ z⟩
    have h2 := sum_le_sum_of_subset_of_nonneg h1 fun z _ _ => hw.1 z
    have h3 := add_sum_erase univ w (mem_univ x)
    rw [hw.2] at h3
    linarith
  have hpair : ∀ e ∈ S, ∃ a b, a ≠ b ∧ e.erase x = {a, b} := by
    intro e he
    simp only [hS, mem_filter] at he
    apply card_eq_two.1
    rw [card_erase_of_mem he.2.1, hE e he.1]
  have hb1 : link E w x ≤ w x / 2 * (1 - w x) := by
    rw [hlink]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by linarith))
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    obtain ⟨a, b, hab, h⟩ := hpair e he
    rw [h, prod_pair hab, sum_pair hab]
    nlinarith [hw.1 a, hw.1 b, hx' a, hx' b,
      mul_nonneg (hw.1 a) (sub_nonneg.2 (hx' b)), mul_nonneg (hw.1 b) (sub_nonneg.2 (hx' a))]
  have hs0 : ∀ e ∈ S, 0 ≤ ∑ z ∈ e.erase x, w z := fun e _ => sum_nonneg fun z _ => hw.1 z
  have hb2 : link E w x ≤ (1 - w x) ^ 2 / 4 := by
    rw [hlink]
    calc ∑ e ∈ S, ∏ z ∈ e.erase x, w z
        ≤ ∑ e ∈ S, (∑ z ∈ e.erase x, w z) ^ 2 / 4 := by
          refine sum_le_sum fun e he => ?_
          obtain ⟨a, b, hab, h⟩ := hpair e he
          rw [h, prod_pair hab, sum_pair hab]
          nlinarith [sq_nonneg (w a - w b)]
      _ = (∑ e ∈ S, (∑ z ∈ e.erase x, w z) ^ 2) / 4 := by rw [sum_div]
      _ ≤ (∑ e ∈ S, ∑ z ∈ e.erase x, w z) ^ 2 / 4 := by
          gcongr
          exact sum_sq_le_sq_sum_of_nonneg hs0
      _ ≤ (1 - w x) ^ 2 / 4 := by
          have := sum_nonneg hs0
          gcongr
  have hx1 : w x ≤ 1 := hw.2 ▸ single_le_sum (fun v _ => hw.1 v) (mem_univ x)
  rcases le_total (w x) (1 / 3) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (show w x ≤ 2 / 3 by linarith))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℝ) ≤ 5 / 3 - w x by linarith)]

/-- **Bollobás (1974).** A cancellative triple system on `n` points has at most `n ^ 3 / 27`
triples. -/
public theorem card_le {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 3) (hc : Cancellative E) :
    27 * E.card ≤ Fintype.card V ^ 3 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : E = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have := card_le_univ e
      rw [hE e he, h0] at this
      omega
    simp [this]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
  have hw : (fun _ : V => (Fintype.card V : ℝ)⁻¹) ∈ simplex V := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have h := poly_le hE hc hw
  have h2 : poly E (fun _ : V => (Fintype.card V : ℝ)⁻¹) =
      E.card * ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
    unfold poly
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [prod_const, hE e he, inv_pow]
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  have : (27 : ℝ) * E.card ≤ Fintype.card V ^ 3 := by linarith
  exact_mod_cast this

end MulticolorTuran.Bollobas
