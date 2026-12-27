module

public import PachTardos.Equality

@[expose] public section

/-! Pivots on the last two coordinates. P and M are the plus and minus
sections on insert a I. The last point has omission weight B. -/
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E F T : Finset α} {k : ℕ} {w : α → ℝ}
  {P M D : Finset (Finset α)} {a : α} {B : ℝ}

structure Feasible (J : Finset α) (r : ℕ) (P M : Finset (Finset α)) : Prop where
  ground : ∀ E ∈ P, E ⊆ J
  sub : M ⊆ P
  plus : ∀ E ∈ P, ∀ F ∈ P, (E ∪ F).card ≤ r
  minus : ∀ E ∈ M, ∀ F ∈ P, (E ∪ F).card < r

structure Shifted (I : Finset α) (a : α) (k : ℕ) (P M : Finset (Finset α)) : Prop
    extends Feasible (insert a I) (2*(k+1)) P M where
  last : ∀ E ∈ P, ∀ x ∈ E, E.erase x ∈ M
  penult : ∀ E ∈ P, a ∉ E → ∀ x ∈ E, insert a (E.erase x) ∈ P

def Optimal (w : α → ℝ) (B : ℝ) (J : Finset α) (r : ℕ) (P M : Finset (Finset α)) :=
  ∀ P' M', Feasible J r P' M' →
    weight w P' + B*weight w M' ≤ weight w P + B*weight w M

def upperPiv (I : Finset α) (k : ℕ) (P M : Finset (Finset α)) :=
  (I.powersetCard (k+1)).filter fun E => E ∈ P \ M

def lowerPiv (I : Finset α) (a : α) (k : ℕ) (P M : Finset (Finset α)) :=
  (I.powersetCard k).filter fun T => insert a T ∈ P \ M

lemma tight (h : Shifted I a k P M) (he : E ∈ P) (hf : F ∈ P)
    (ht : (E ∪ F).card = 2*(k+1)) : Disjoint E F ∧ F ∉ M := by
  constructor
  · refine disjoint_left.mpr fun x hx hx' => ?_
    have hh := h.minus _ (h.last E he x hx) _ hf
    have hu : E.erase x ∪ F = E ∪ F := by
      ext y
      by_cases hy : y = x
      · simp [hy,hx']
      · simp [hy]
    rw [hu,ht] at hh
    exact (lt_irrefl _ hh)
  · intro hm
    have hh := h.minus _ hm _ he
    rw [union_comm,ht] at hh
    exact lt_irrefl _ hh

lemma pivot_witness (ha : a ∉ I) (h : Shifted I a k P M) :
    witnesses (upperPiv I k P M) (lowerPiv I a k P M) := by
  intro E he x hx hn F hf hd
  obtain ⟨he,hep⟩ := mem_filter.mp he
  obtain ⟨hf,hfp⟩ := mem_filter.mp hf
  obtain ⟨hes,hec⟩ := mem_powersetCard.mp he
  obtain ⟨hfs,hfc⟩ := mem_powersetCard.mp hf
  have hna : a ∉ E := fun he => ha (hes he)
  have hp := h.penult E (mem_sdiff.mp hep).1 hna x hx
  have hm : insert a (E.erase x) ∈ M := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hes, by rw [card_erase_of_mem hx,hec]; rfl⟩,
      mem_sdiff.mpr ⟨hp,hh⟩⟩)
  have hs := h.minus _ hm _ (mem_sdiff.mp hfp).1
  have hu : a ∉ E.erase x ∪ F := by
    simp [hna,show a ∉ F from fun hf => ha (hfs hf)]
  rw [insert_union,card_insert_of_notMem hu,card_union_of_disjoint hd,card_erase_of_mem hx] at hs
  omega

lemma conflict (ha : a ∉ I) (h : Shifted I a k P M)
    (hd : D ⊆ upperPiv I k P M)
    (hw : ∀ E ∈ D, (bad E (lowerPiv I a k P M)).Nonempty)
    (he : E ∈ D) (hf : F ∈ P) (ht : (E ∪ F).card = 2*(k+1)) :
    F ∈ (neighbors (lowerPiv I a k P M) D).image (insert a) := by
  obtain ⟨hE,hp⟩ := mem_filter.mp (hd he)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
  obtain ⟨hdis,hm⟩ := tight h (mem_sdiff.mp hp).1 hf ht
  rw [card_union_of_disjoint hdis] at ht
  have hfc : F.card = k+1 := by omega
  have haf : a ∈ F := by
    by_contra hn
    have hsub : F ⊆ I := fun x hx => (mem_insert.mp (h.ground F hf hx)).resolve_left
      (fun heq => hn (heq ▸ hx))
    have hf' : F ∈ upperPiv I k P M :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hfc⟩,mem_sdiff.mpr ⟨hf,hm⟩⟩
    obtain ⟨x,hx⟩ := hw E he
    obtain ⟨hx,hn'⟩ := mem_filter.mp hx
    exact pivot_witness ha h E (hd he) x hx hn' F hf' (hdis.mono_left (erase_subset _ _))
  have hfi : F.erase a ⊆ I := fun x hx =>
    (mem_insert.mp (h.ground F hf (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  refine mem_image.mpr ⟨F.erase a,mem_filter.mpr ⟨?_, E,he,
    hdis.mono_right (erase_subset _ _)⟩,insert_erase haf⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hfi,by rw [card_erase_of_mem haf,hfc];rfl⟩,
    by rw [insert_erase haf]; exact mem_sdiff.mpr ⟨hf,hm⟩⟩

lemma promote (ha : a ∉ I) (h : Shifted I a k P M)
    (hd : D ⊆ upperPiv I k P M)
    (hw : ∀ E ∈ D, (bad E (lowerPiv I a k P M)).Nonempty) :
    Feasible (insert a I) (2*(k+1))
      (P \ (neighbors (lowerPiv I a k P M) D).image (insert a)) (M ∪ D) := by
  refine ⟨fun E he => h.ground E (mem_sdiff.mp he).1, ?_,
    fun E he F hf => h.plus E (mem_sdiff.mp he).1 F (mem_sdiff.mp hf).1, ?_⟩
  · intro E he
    rcases mem_union.mp he with hm | hd'
    · refine mem_sdiff.mpr ⟨h.sub hm,?_⟩
      intro hh
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hh
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ht).1).2).2 hm
    · obtain ⟨hr,hp⟩ := mem_filter.mp (hd hd')
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,?_⟩
      intro hh
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hh
      exact ha ((mem_powersetCard.mp hr).1 (mem_insert_self _ _))
  · intro E he F hf
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hf
    rcases mem_union.mp he with hm | hd'
    · exact h.minus E hm F hp
    have he' := (mem_sdiff.mp (mem_filter.mp (hd hd')).2).1
    exact lt_of_le_of_ne (h.plus E he' F hp) (fun ht => hn (conflict ha h hd hw hd' hp ht))

lemma removed_weight (ha : a ∉ I) (w : α → ℝ) (h : D ⊆ I.powersetCard k) :
    weight w (D.image (insert a)) = w a * weight w D := by
  have hn (T) (ht : T ∈ D) : a ∉ T := fun hh => ha ((mem_powersetCard.mp (h ht)).1 hh)
  unfold weight
  rw [sum_image, mul_sum]
  · exact sum_congr rfl fun T ht => prod_insert (hn T ht)
  · intro T ht F hf he
    have := congrArg (fun X : Finset α => X.erase a) he
    simpa [erase_insert (hn T ht),erase_insert (hn F hf)] using this

theorem pivot_flow (ha : a ∉ I) (h : Shifted I a k P M)
    (ho : Optimal w B (insert a I) (2*(k+1)) P M)
    (hd : D ⊆ upperPiv I k P M)
    (hw : ∀ E ∈ D, (bad E (lowerPiv I a k P M)).Nonempty) :
    B * weight w D ≤ w a * weight w (neighbors (lowerPiv I a k P M) D) := by
  let Z := neighbors (lowerPiv I a k P M) D
  have hz : Z ⊆ I.powersetCard k :=
    fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  have hsub : Z.image (insert a) ⊆ P := by
    intro E he
    obtain ⟨T,ht,rfl⟩ := mem_image.mp he
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ht).1).2).1
  have hdis : Disjoint M D := disjoint_left.mpr fun _ hm he =>
    (mem_sdiff.mp (mem_filter.mp (hd he)).2).2 hm
  have h1 : weight w (P \ Z.image (insert a)) + weight w (Z.image (insert a)) =
      weight w P := sum_sdiff hsub
  have h2 : weight w (M ∪ D) = weight w M + weight w D := sum_union hdis
  have h3 := ho _ _ (promote ha h hd hw)
  rw [h2,mul_add] at h3
  rw [← removed_weight ha w hz]
  change weight w (P \ Z.image (insert a)) + _ ≤ _ at h3
  linarith only [h3,h1]

lemma pivot_expands (ha : a ∉ I) (h : Shifted I a k P M)
    (ho : Optimal w B (insert a I) (2*(k+1)) P M)
    (hw : ∀ i ∈ I, 1 ≤ w i) (ha1 : 1 ≤ w a) (hab : w a ≤ B) :
    expands w I k (upperPiv I k P M) (lowerPiv I a k P M) := by
  intro D hd hh
  have hne (E) (he : E ∈ D) : (bad E (lowerPiv I a k P M)).Nonempty := by
    by_contra hn
    have hp := hh E he
    rw [missDown_eq,not_nonempty_iff_eq_empty.mp hn,sum_empty] at hp
    exact lt_irrefl _ hp
  have hn : 0 ≤ weight w D := sum_nonneg fun E he =>
    (wt_pos hw (mem_powersetCard.mp (mem_filter.mp (hd he)).1).1).le
  apply le_of_mul_le_mul_left _ (show 0 < w a by linarith)
  exact (mul_le_mul_of_nonneg_right hab hn).trans (pivot_flow ha h ho hd hne)
end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ}
  {P M : Finset (Finset α)} {a : α} {B : ℝ}

/-- Cost of projection, including the two strict sign cases and the tie. -/
theorem cost_of_projection (ha : a ∉ I) (h : Shifted I a k P M)
    (ho : Optimal w B (insert a I) (2*(k+1)) P M)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ w a)
    (ha1 : 1 ≤ w a) (hab : w a ≤ B) (hk : 2*k+1 ≤ I.card) :
    let C := upperPiv I k P M
    let L := lowerPiv I a k P M
    let loss := weight w C - w a*B*weight w L
    let diff := total w I (k+1) - w a*B*total w I k
    loss ≤ max 0 diff ∧
      ((1 < B ∨ 2*k+1 < I.card) → loss = max 0 diff →
        (C = I.powersetCard (k+1) ∧ L = I.powersetCard k ∧ 0 ≤ diff) ∨
        (C = ∅ ∧ L = ∅ ∧ diff ≤ 0)) := by
  have hc : upperPiv I k P M ⊆ I.powersetCard (k+1) := filter_subset _ _
  have hl : lowerPiv I a k P M ⊆ I.powersetCard k := filter_subset _ _
  have hwit := pivot_witness ha h
  have hflow := pivot_expands ha h ho hw ha1 hab
  refine ⟨projection hw hb ha1 hab hk hc hl hwit hflow, ?_⟩
  intro hcase he
  simpa only [sub_nonneg,sub_nonpos] using
    projection_equality hw hb ha1 hab hk hc hl hwit hflow hcase he
end PT.Rank
