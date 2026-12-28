module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Combination

open Function Finset
open scoped ENNReal
@[expose] public section
noncomputable section
namespace Cascade

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

/-- Order r Tverberg points. Membership in a hull forces the part to be nonempty. -/
def T (X : Finset (Point d)) (r : ℕ) : Set (Point d) :=
  {x | ∃ A : Fin r → Set (Point d), (∀ i, A i ⊆ ↑X) ∧
    Pairwise (Disjoint on A) ∧ ∀ i, x ∈ convexHull ℝ (A i)}

open Classical in
def shifted (S : Set (Point d)) : ℝ≥0∞ :=
  if S.Nonempty then dimH S + 1 else 0

def prefixSum (X : Finset (Point d)) (r : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range r, shifted (T X (i + 1))

def CascadeConjecture : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)), (X.card : ℝ≥0∞) ≤ prefixSum X X.card

def PrefixConjecture : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)) (r : ℕ), 0 < r →
    prefixSum X r < X.card → (T X (r + 1)).Nonempty

abbrev I := Fin 13
abbrev V := Point 13

/-- Lines in lexicographic order of the normalized triples, starting at 001.
Entries index the four triples orthogonal to each line modulo three. -/
def line : I → Finset I :=
  ![{1, 4, 7, 10},
    {0, 4, 5, 6},
    {3, 4, 9, 11},
    {2, 4, 8, 12},
    {0, 1, 2, 3},
    {1, 6, 9, 12},
    {1, 5, 8, 11},
    {0, 10, 11, 12},
    {3, 6, 8, 10},
    {2, 5, 9, 10},
    {0, 7, 8, 9},
    {2, 6, 7, 11},
    {3, 5, 7, 12}]

theorem four : ∀ l, (line l).card = 4 := by decide +kernel
theorem meet : ∀ a b, a ≠ b → (line a ∩ line b).card = 1 := by decide +kernel
theorem join : ∀ p q : I, ∃ l, p ∈ line l ∧ q ∈ line l := by decide +kernel
theorem sep : ∀ p q : I, p ≠ q → ∃ l, p ∈ line l ∧ q ∉ line l := by decide +kernel

lemma outside (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (line a ∪ line b ∪ line c)ᶜ.card ≤ 4 := by
  rw [card_compl, Fintype.card_fin]
  have h := card_union_add_card_inter (line a) (line b)
  have k := card_union_add_card_inter (line a ∪ line b) (line c)
  rw [union_inter_distrib_right] at k
  have t := card_union_le (line a ∩ line c) (line b ∩ line c)
  rw [meet _ _ ab, four, four] at h
  rw [meet _ _ ac, meet _ _ bc] at t
  rw [four c] at k
  omega

def axis (l : I) (j : Fin 8) : V := fun m => if m = l then (j.val : ℝ) + 1 else 0
def v (p : I) : V := fun l => if p ∈ line l then 0 else -1

def point : (I × Fin 8) ⊕ I → V
  | .inl (l,j) => axis l j
  | .inr p => v p

open Classical in
def X := univ.image point

lemma axis_pos (l : I) (j : Fin 8) : 0 < axis l j l := by
  simp [axis]; positivity

lemma v_nonpos (p l : I) : v p l ≤ 0 := by unfold v; split <;> norm_num

lemma axis_ne (l j p) : axis l j ≠ v p :=
  fun e => (axis_pos l j).not_ge (e.symm ▸ v_nonpos p l : axis l j l ≤ 0)

theorem card_X : X.card = 117 := by
  classical
  suffices Injective point by
    rw [X, card_image_of_injective _ this, card_univ]
    simp [I]
  rintro (⟨l,j⟩ | p) (⟨m,k⟩ | q) e
  · change axis l j = axis m k at e
    have h := axis_pos l j
    rw [e] at h
    by_cases hl : l = m
    · subst m
      have : j = k := by simpa [axis, Fin.ext_iff] using congrFun e l
      rw [this]
    · simp [axis, hl] at h
  · exact (axis_ne l j q e).elim
  · exact (axis_ne m k p e.symm).elim
  · by_contra! hn
    obtain ⟨l, hp, hq⟩ := sep p q (fun he => hn (by rw [he]))
    change v p = v q at e
    have := congrFun e l
    simp [v, hp, hq] at this

variable {r : ℕ} {A : Fin r → Set V} {x : V}

lemma distinct {α : Type} {B : Type} {s : Fin r → Set B} (hd : Pairwise (Disjoint on s))
    {f : Fin r → α} {g : α → B} (h : ∀ i, g (f i) ∈ s i) : Injective f := by
  intro i j e
  by_contra ne
  exact Set.disjoint_left.mp (hd ne) (h i) (e.symm ▸ h j)

theorem beyond {d : ℕ} (Y : Finset (Point d)) (hr : Y.card < r) : T Y r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨s, hs, hd, hy⟩
  have hn (i) : (s i).Nonempty := by
    by_contra h
    simpa [Set.not_nonempty_iff_eq_empty.mp h] using hy i
  choose f hf using hn
  have h := card_le_card_of_injOn (s := univ) (t := Y) f (fun i _ => hs i (hf i))
    (distinct hd (g := id) (f := f) hf).injOn
  exact hr.not_ge (by simpa using h)

lemma axis_in {s : Set V} (hs : s ⊆ ↑X) {y : V} (hy : y ∈ s) {l} (h : 0 < y l) :
    ∃ j, axis l j ∈ s := by
  classical
  obtain ⟨(⟨m,j⟩ | p), -, rfl⟩ := mem_image.mp (hs hy : y ∈ X)
  · by_cases e : l = m
    · subst m; exact ⟨j, hy⟩
    · simp [point, axis, e] at h
  · exact (h.not_ge (v_nonpos p l)).elim

lemma off_in {s : Set V} (hs : s ⊆ ↑X) {y : V} (hy : y ∈ s) {l} (h : y l < 0) :
    ∃ p, v p = y ∧ p ∉ line l := by
  classical
  obtain ⟨(⟨m,j⟩ | p), -, rfl⟩ := mem_image.mp (hs hy : y ∈ X)
  · simp only [point, axis] at h
    split at h <;> linarith
  · exact ⟨p, rfl, fun he => by simp [point, v, he] at h⟩

lemma nonpos (hr : 9 ≤ r) (hx : x ∈ T X r) (l : I) : x l ≤ 0 := by
  obtain ⟨A, hs, hd, h⟩ := hx
  by_contra! hp
  have need (i) : ∃ j, axis l j ∈ A i := by
    by_contra hn
    apply hp.not_ge
    apply convexHull_min _ (convex_halfSpace_le (LinearMap.proj l : V →ₗ[ℝ] ℝ).isLinear 0) (h i)
    exact fun y hy => le_of_not_gt fun ht => hn (axis_in (hs i) hy ht)
  choose f hf using need
  have := Fintype.card_le_of_injective f (distinct hd (g := axis l) hf)
  simp at this
  omega

lemma need_off (hs : ∀ i, A i ⊆ ↑X) (h : ∀ i, x ∈ convexHull ℝ (A i))
    {l} (hl : x l < 0) (i) : ∃ p, v p ∈ A i ∧ p ∉ line l := by
  by_contra hn
  apply hl.not_ge
  apply convexHull_min _ (convex_halfSpace_ge (LinearMap.proj l : V →ₗ[ℝ] ℝ).isLinear 0) (h i)
  intro y hy
  apply le_of_not_gt
  intro ht
  obtain ⟨p, rfl, hp⟩ := off_in (hs i) hy ht
  exact hn ⟨p, hy, hp⟩

lemma only_zero (hr : 10 ≤ r) (hx : x ∈ T X r) : x = 0 := by
  ext l
  refine le_antisymm (nonpos (by omega) hx l) (le_of_not_gt fun ht => ?_)
  obtain ⟨A, hs, hd, h⟩ := hx
  choose f hf ho using need_off hs h (l := l) ht
  have k := card_le_card_of_injOn (s := univ) (t := (line l)ᶜ) f
    (fun i _ => mem_compl.mpr (ho i)) (distinct hd (g := v) hf).injOn
  simp [card_compl, four, I] at k
  omega

/-- Two indices suffice to contain the support, including when it is empty. -/
lemma cover_pair {s : Finset I} (h : s.card ≤ 2) : ∃ a b : I, s ⊆ {a,b} := by
  obtain ⟨t, ht, -, h2⟩ := exists_subsuperset_card_eq (subset_univ s) h (by decide)
  obtain ⟨a,b,-,rfl⟩ := card_eq_two.mp h2
  exact ⟨a,b,ht⟩

lemma sparse (hx : x ∈ T X 9) : #{l | x l < 0} ≤ 2 := by
  by_contra! hn
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp hn
  obtain ⟨A, hs, hd, h⟩ := hx
  choose f hf fa using need_off hs h (l := a) (mem_filter.mp ha).2
  -- Choose a second witness off b if the first is on b, and off c otherwise.
  let L i := if f i ∈ line b then b else c
  have neg (i) : x (L i) < 0 := by
    unfold L
    split
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  choose g hg goff using fun i => need_off hs h (neg i) i
  have inj := distinct hd (g := v) hf
  let E := univ.filter fun i => f i = g i
  -- Coincidences inject into the points off all three lines.
  have small : E.card ≤ 4 := by
    refine le_trans (card_le_card_of_injOn f ?_ inj.injOn) (outside a b c ab ac bc)
    intro i hi
    have e := (mem_filter.mp hi).2
    have k := goff i
    rw [← e] at k
    have nb : f i ∉ line b := fun he => k (by simp [L, he])
    simp [fa i, nb, show f i ∉ line c by simpa [L, nb] using k]
  -- Each disagreement consumes a different one of the four spare points.
  have spare : Eᶜ.card ≤ (univ.image f)ᶜ.card := by
    refine card_le_card_of_injOn g ?_ (distinct hd (g := v) hg).injOn
    intro i hi
    apply mem_compl.mpr
    intro he
    obtain ⟨j,-,e⟩ := mem_image.mp he
    have ne : j ≠ i := by
      rintro rfl
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, e⟩)
    exact Set.disjoint_left.mp (hd ne) (hf j) (e.symm ▸ hg i)
  rw [card_compl, card_compl, card_image_of_injective _ inj, card_univ,
    Fintype.card_fin, Fintype.card_fin] at spare
  omega

/-- A row averaging to zero uses a projective point, and every negative
entry of that point must be cancelled by an axis in the same row. -/
lemma cancel {s : Set V} (hs : s ⊆ ↑X) (h : (0 : V) ∈ convexHull ℝ s) :
    ∃ p, v p ∈ s ∧ ∀ l, p ∉ line l → ∃ j, axis l j ∈ s := by
  obtain ⟨ι, _, w, z, hw, hw1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  have zero (l : I) : ∑ i, w i * z i l = 0 := by
    simpa [sum_apply] using congrFun he l
  have neg : ∃ i l, w i * z i l < 0 := by
    by_contra! hn
    obtain ⟨i,-,hi⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    have vanish (l) : z i l = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j l)).mp (zero l) i (mem_univ _)
      exact (mul_eq_zero.mp this).resolve_left hi
    classical
    obtain ⟨(⟨l,j⟩ | p), -, e⟩ := mem_image.mp (hs (hz i) : z i ∈ X)
    · exact (axis_pos l j).ne' ((congrFun e l).trans (vanish l))
    · obtain ⟨l,-,hp⟩ := sep (if p = 0 then 1 else 0) p (by split <;> grind)
      have := (congrFun e l).trans (vanish l)
      simp [point, v, hp] at this
  obtain ⟨i,l,hi⟩ := neg
  have wi := lt_of_le_of_ne (hw i) (by intro e; rw [← e, zero_mul] at hi; exact hi.false)
  obtain ⟨p, ep, -⟩ := off_in hs (hz i) (neg_of_mul_neg_right hi (hw i))
  refine ⟨p, ep.symm ▸ hz i, fun m hm => ?_⟩
  by_contra hn
  apply (zero m).not_lt
  refine sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j)
    (le_of_not_gt fun ht => hn (axis_in hs (hz j) ht))) ⟨i, mem_univ _, ?_⟩
  rw [← ep]
  simp [v, hm, wi]

theorem empty_high (hr : 11 ≤ r) : T X r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  obtain rfl := only_zero (by omega) hy
  obtain ⟨A, hs, hd, h⟩ := hy
  choose f hf hc using fun i => cancel (hs i) (h i)
  have inj := distinct hd (g := v) hf
  have small : (univ.image f)ᶜ.card ≤ 2 := by
    rw [card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨a,b,sub⟩ := cover_pair small
  obtain ⟨l,ha,hb⟩ := join a b
  have all (p : ↥(line l)ᶜ) : ∃ i, f i = p.val := by
    by_contra hn
    have hp : p.val ∈ (univ.image f)ᶜ := by simpa using hn
    have ht := sub hp
    simp only [mem_insert, mem_singleton] at ht
    exact mem_compl.mp p.property (ht.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
  choose i hi using all
  choose j hj using fun p => hc (i p) l (by rw [hi]; exact mem_compl.mp p.property)
  have ji : Injective j := by
    intro p q e
    by_contra ne
    have diff : i p ≠ i q := fun eq => ne (Subtype.ext (by rw [← hi, eq, hi]))
    exact Set.disjoint_left.mp (hd diff) (hj p) (e.symm ▸ hj q)
  have := Fintype.card_le_of_injective j ji
  simp [four, I] at this

def plane (a b : I) : Point 2 →ₗ[ℝ] V where
  toFun y l := if l = a then y 0 else if l = b then y 1 else 0
  map_add' y z := by ext; simp; split_ifs <;> simp
  map_smul' t y := by ext; simp

theorem dim_nine : dimH (T X 9) ≤ 2 := by
  have sub : T X 9 ⊆ ⋃ a, ⋃ b, Set.range (plane a b) := by
    intro y hy
    obtain ⟨a,b,h⟩ := cover_pair (sparse hy)
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ![y a, y b], ?_⟩⟩
    ext l
    by_cases ha : l = a
    · simp [plane, ha]
    by_cases hb : l = b
    · subst l; simp [plane, ha]
    have he : y l = 0 := le_antisymm (nonpos le_rfl hy l) (le_of_not_gt fun hn => by
      have := h (mem_filter.mpr ⟨mem_univ l, hn⟩)
      simp [ha, hb] at this)
    simp [plane, ha, hb, he]
  refine (dimH_mono sub).trans ?_
  simp only [dimH_iUnion, iSup_le_iff]
  intro a b
  simpa [Point, Real.dimH_univ_pi_fin] using (plane a b).toContinuousLinearMap.lipschitzWith.dimH_range_le

lemma shifted_le {s : Set V} {n : ℝ≥0∞} (h : dimH s ≤ n) : shifted s ≤ n + 1 := by
  unfold shifted
  split
  · exact add_le_add_left h _
  · exact bot_le

theorem first_ten : prefixSum X 10 ≤ 116 := by
  have early : prefixSum X 8 ≤ 112 := by
    calc
      _ ≤ ∑ _i ∈ range 8, (13 + 1 : ℝ≥0∞) := by
        refine sum_le_sum fun i _ => shifted_le ?_
        exact (dimH_mono (Set.subset_univ _)).trans (by simp [Real.dimH_univ_pi_fin])
      _ = 112 := by norm_num
  have ten : dimH (T X 10) ≤ 0 := by
    have h : T X 10 ⊆ {(0 : V)} := fun _ hy => only_zero le_rfl hy
    exact (dimH_mono h).trans_eq (dimH_singleton _)
  unfold prefixSum at *
  rw [sum_range_succ, sum_range_succ]
  exact (add_le_add (add_le_add early (shifted_le dim_nine)) (shifted_le ten)).trans (by norm_num)

theorem counterexample : X.card = 117 ∧ prefixSum X X.card ≤ 116 := by
  refine ⟨card_X, ?_⟩
  rw [card_X]
  change prefixSum X (10 + 107) ≤ 116
  unfold prefixSum
  rw [sum_range_add, sum_eq_zero (s := range 107), add_zero]
  · exact first_ten
  · intro i _
    rw [empty_high (by omega)]
    simp [shifted]

theorem cascade_false : ¬ CascadeConjecture := by
  intro h
  have he := (h 13 X).trans counterexample.2
  norm_num [card_X] at he

theorem failure_at_ten : prefixSum X 10 < X.card ∧ T X 11 = ∅ :=
  ⟨first_ten.trans_lt (by norm_num [card_X]), empty_high le_rfl⟩

theorem prefix_false : ¬ PrefixConjecture := by
  intro h
  exact (h 13 X 10 (by decide) failure_at_ten.1).ne_empty failure_at_ten.2

end Cascade
