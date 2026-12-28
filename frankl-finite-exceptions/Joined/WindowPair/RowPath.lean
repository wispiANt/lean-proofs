module

public import Joined.WindowMerge.WeakJumpClip
public import Joined.WindowPair.SignedSlot

@[expose] public section

/-! The path of a row, or of the union of two rows, along the marks at the slots. The order
`e` is the one at time zero, `p i` is the position of the slot in the set, `q i` its partner
outside. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators

variable {P Λ ι : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι]

/-- The mark has moved the labels at time `s`: strictly after a positive mark, and up to and
including a negative one. -/
def Moved (x : ℝ × ℝ) (s : ℝ) : Prop := if 0 < s then x.1 < s else x.2 ≤ -s

noncomputable instance (x : ℝ × ℝ) (s : ℝ) : Decidable (Moved x s) := Classical.dec _

theorem moved_measurable : MeasurableSet {z : (ℝ × ℝ) × ℝ | Moved z.1 z.2} := by
  have h : {z : (ℝ × ℝ) × ℝ | Moved z.1 z.2} =
      ({z | 0 < z.2} ∩ {z | z.1.1 < z.2}) ∪ ({z | 0 < z.2}ᶜ ∩ {z | z.1.2 ≤ -z.2}) := by
    ext z
    simp only [Moved,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [h]
  have h₀ : MeasurableSet {z : (ℝ × ℝ) × ℝ | 0 < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  exact (h₀.inter (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)).union
    (h₀.compl.inter (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd.neg))

/-- The state of a mark is left continuous in time. -/
theorem moved_left (x : ℝ × ℝ) (s : ℝ) :
    ∀ᶠ t in nhdsWithin s (Set.Iic s), (Moved x t ↔ Moved x s) := by
  have hle : ∀ᶠ t in nhdsWithin s (Set.Iic s), t ≤ s := self_mem_nhdsWithin
  have hgt {c : ℝ} (hc : c < s) : ∀ᶠ t in nhdsWithin s (Set.Iic s), c < t :=
    nhdsWithin_le_nhds (lt_mem_nhds hc)
  rcases lt_or_ge 0 s with hs|hs
  · have h : ∀ᶠ t in nhdsWithin s (Set.Iic s), (x.1 < t ↔ x.1 < s) := by
      rcases lt_or_ge x.1 s with h|h
      · filter_upwards [hgt h] with t ht; exact iff_of_true ht h
      · filter_upwards [hle] with t ht; exact iff_of_false (by linarith) (by linarith)
    filter_upwards [h,hgt hs] with t h ht
    simp only [Moved,if_pos ht,if_pos hs,h]
  · have h : ∀ᶠ t in nhdsWithin s (Set.Iic s), (x.2 ≤ -t ↔ x.2 ≤ -s) := by
      rcases le_or_gt x.2 (-s) with h|h
      · filter_upwards [hle] with t ht; exact iff_of_true (by linarith) h
      · filter_upwards [hgt (c := -x.2) (by linarith)] with t ht
        exact iff_of_false (by linarith) (by linarith)
    filter_upwards [h,hle] with t h ht
    simp only [Moved,if_neg (not_lt.mpr hs),if_neg (not_lt.mpr (ht.trans hs)),h]

theorem not_moved_noMark {u s : ℝ} (h : |s| ≤ u) : ¬Moved (noMark u) s := by
  have := abs_le.mp h
  unfold Moved noMark
  split_ifs with hs <;> simp only [not_lt,not_le] <;> linarith

/-- The slots whose labels have moved. -/
noncomputable def movedSlots (x : ι → ℝ × ℝ) (s : ℝ) : Finset ι := univ.filter fun i => Moved (x i) s

/-- The set `S` along the path. -/
noncomputable def pathAt (S : Finset P) (p q : ι → P) (e : P ≃ Λ) (x : ι → ℝ × ℝ) (s : ℝ) :
    Finset Λ :=
  (S.map e.toEmbedding \ (movedSlots x s).image fun i => e (p i)) ∪
    (movedSlots x s).image fun i => e (q i)

variable {S : Finset P} {p q : ι → P}

theorem pathAt_congr {e e' : P ≃ Λ} {x : ι → ℝ × ℝ} {s : ℝ}
    (hS : S.map e.toEmbedding = S.map e'.toEmbedding)
    (h : ∀ i, Moved (x i) s → e (p i) = e' (p i) ∧ e (q i) = e' (q i)) :
    pathAt S p q e x s = pathAt S p q e' x s := by
  unfold pathAt
  rw [hS]
  congr 1
  · congr 1
    exact image_congr fun i hi => (h i (by simpa [movedSlots] using hi)).1
  · exact image_congr fun i hi => (h i (by simpa [movedSlots] using hi)).2

/-- The path reads the set and the labels at the slots with a mark. -/
theorem pathAt_local {u : ℝ} {e e' : P ≃ Λ} {x : ι → ℝ × ℝ}
    (hS : S.map e.toEmbedding = S.map e'.toEmbedding)
    (h : ∀ i, x i ≠ noMark u → e (p i) = e' (p i) ∧ e (q i) = e' (q i)) {s : ℝ}
    (hs : |s| ≤ u) : pathAt S p q e x s = pathAt S p q e' x s :=
  pathAt_congr hS fun i hi => h i fun hx => not_moved_noMark hs (hx ▸ hi)

/-- The path does not see the numbering of the slots. -/
theorem pathAt_symm {σ : Equiv.Perm ι} {t : Equiv.Perm P} (hS : S.map t.toEmbedding = S)
    (hp : ∀ i, t (p i) = p (σ i)) (hq : ∀ i, t (q i) = q (σ i)) (e : P ≃ Λ)
    (x : ι → ℝ × ℝ) (s : ℝ) :
    pathAt S p q (t.trans e) (fun i => x (σ i)) s = pathAt S p q e x s := by
  have hm : (movedSlots (fun i => x (σ i)) s).map σ.toEmbedding = movedSlots x s := by
    ext i
    simp only [movedSlots,mem_map,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact hj
    · intro hi; exact ⟨σ.symm i,by simpa using hi,by simp⟩
  have hi (r : ι → P) (hr : ∀ i, t (r i) = r (σ i)) :
      (movedSlots (fun i => x (σ i)) s).image (fun i => (t.trans e) (r i)) =
        (movedSlots x s).image fun i => e (r i) := by
    rw [← hm,map_eq_image,image_image]
    exact image_congr fun i _ => by simp [hr]
  unfold pathAt
  rw [hi p hp,hi q hq]
  congr 2
  conv_rhs => rw [← hS]
  rw [map_map]; rfl

/-- At time zero nothing has moved when all marks are positive. -/
theorem pathAt_zero {e : P ≃ Λ} {x : ι → ℝ × ℝ} (hx : ∀ i, 0 < (x i).2) :
    pathAt S p q e x 0 = S.map e.toEmbedding := by
  have : movedSlots x 0 = ∅ := filter_eq_empty_iff.mpr fun i _ => by
    simp only [Moved,lt_irrefl,if_false,neg_zero,not_le]; exact hx i
  simp [pathAt,this]

/-- The score along the path. -/
theorem pathAt_score (hp : Function.Injective p) (hq : Function.Injective q)
    (hpS : ∀ i, p i ∈ S) (hqS : ∀ i, q i ∉ S) (v : Λ → ℝ) (e : P ≃ Λ) (x : ι → ℝ × ℝ) (s : ℝ) :
    ∑ y ∈ pathAt S p q e x s, v y = (∑ y ∈ S.map e.toEmbedding, v y)-
      ∑ i, if Moved (x i) s then v (e (p i))-v (e (q i)) else 0 := by
  unfold pathAt
  rw [sum_union,← sum_filter]
  · have hsub : ((movedSlots x s).image fun i => e (p i)) ⊆ S.map e.toEmbedding := by
      intro y hy
      obtain ⟨i,-,rfl⟩ := mem_image.mp hy
      exact mem_map_of_mem e.toEmbedding (hpS i)
    have h₁ := sum_sdiff hsub (f := v)
    rw [sum_image fun i _ j _ h => hp (e.injective h)] at h₁
    rw [sum_image fun i _ j _ h => hq (e.injective h)]
    change _ = _-∑ i ∈ movedSlots x s, _
    rw [sum_sub_distrib]
    linarith
  · refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨i,-,rfl⟩ := mem_image.mp hy'
    obtain ⟨r,hr,he⟩ := mem_map.mp (mem_sdiff.mp hy).1
    exact hqS i (e.injective he ▸ hr)

/-- The path has the size of `S`. -/
theorem pathAt_card (hp : Function.Injective p) (hq : Function.Injective q)
    (hpS : ∀ i, p i ∈ S) (hqS : ∀ i, q i ∉ S) (e : P ≃ Λ) (x : ι → ℝ × ℝ) (s : ℝ) :
    (pathAt S p q e x s).card = S.card := by
  have h := pathAt_score hp hq hpS hqS (fun _ => (1:ℝ)) e x s
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_self,ite_self,mul_zero,sub_zero,card_map] at h
  exact_mod_cast h

/-- The set of moved slots at a random time is measurable. -/
theorem movedSlots_measurable [MeasurableSpace (Finset ι)] {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ι → ℝ × ℝ} {s : Ω → ℝ} (hx : Measurable x) (hs : Measurable s) :
    Measurable fun ω => movedSlots (x ω) (s ω) := by
  have h₁ : Measurable fun ω => fun i => Moved (x ω i) (s ω) :=
    Measurable.of_eval fun i => measurable_to_prop (by
      have := (((measurable_pi_apply i).comp hx).prodMk hs) moved_measurable
      convert this using 1
      ext ω; simp)
  let F (m : ι → Prop) : Finset ι := by
    classical
    exact univ.filter m
  have h₂ : (fun ω => movedSlots (x ω) (s ω)) = F ∘ fun ω i => Moved (x ω i) (s ω) := by
    funext ω
    simp only [F,movedSlots,Function.comp_apply]
  rw [h₂]
  exact (measurable_of_finite F).comp h₁

theorem movedSlots_left (x : ι → ℝ × ℝ) (s : ℝ) :
    ∀ᶠ t in nhdsWithin s (Set.Iic s), movedSlots x t = movedSlots x s := by
  filter_upwards [Filter.eventually_all.mpr fun i => moved_left (x i) s] with t ht
  exact filter_congr fun i _ => ht i

end WindowPair
