module

public import PachTardos.Strict
public import PachTardos.Estimates

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E T : Finset α} {k : ℕ} {w : α → ℝ}
  {C L : Finset (Finset α)} {A B : ℝ}

lemma connected (hc : C ⊆ I.powersetCard (k+1))
    (hne : C.Nonempty)
    (hd : ∀ E ∈ C, ∀ x ∈ E, E.erase x ∈ L)
    (hu : ∀ T ∈ L, ∀ x ∈ I \ T, insert x T ∈ C) :
    C = I.powersetCard (k+1) := by
  refine Subset.antisymm hc ?_
  intro F hf
  obtain ⟨hs,hf'⟩ := mem_powersetCard.mp hf
  obtain ⟨E,he,hm⟩ := exists_min_image C (fun E => (E \ F).card) hne
  have he' := (mem_powersetCard.mp (hc he)).2
  by_cases h : E = F
  · rwa [← h]
  have h1 : ¬E ⊆ F := fun hh => h (eq_of_subset_of_card_le hh (by omega))
  have h2 : ¬F ⊆ E := fun hh => h (eq_of_subset_of_card_le hh (by omega)).symm
  obtain ⟨x,hx,hxf⟩ := not_subset.mp h1
  obtain ⟨y,hy,hye⟩ := not_subset.mp h2
  have hnew := hu _ (hd E he x hx) y
    (mem_sdiff.mpr ⟨hs hy, fun h => hye (mem_of_mem_erase h)⟩)
  have hlt : insert y (E.erase x) \ F ⊂ E \ F := by
    refine ⟨?_, fun h => ?_⟩
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (hz' hy).elim
      · exact mem_sdiff.mpr ⟨mem_of_mem_erase hz,hz'⟩
    · have hx' := (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hx,hxf⟩))).1
      rcases mem_insert.mp hx' with rfl | hh
      · exact hxf hy
      · exact notMem_erase _ _ hh
  exact (not_lt_of_ge (hm _ hnew) (card_lt_card hlt)).elim

lemma weight_eq_full (hw : ∀ i ∈ I, 1 ≤ w i) (hc : C ⊆ I.powersetCard k)
    (h : total w I k ≤ weight w C) : C = I.powersetCard k := by
  by_contra hn
  obtain ⟨E,he,hne⟩ := not_subset.mp (show ¬I.powersetCard k ⊆ C from fun hh => hn (Subset.antisymm hc hh))
  have hh := sum_pos (s := I.powersetCard k \ C) (f := wt w)
    (fun T ht => wt_pos hw (mem_powersetCard.mp (mem_sdiff.mp ht).1).1)
    ⟨E,mem_sdiff.mpr ⟨he,hne⟩⟩
  unfold weight total at h
  have heq := sum_sdiff hc (f := wt w)
  linarith

lemma nonneg_losses (hw : ∀ i ∈ I, 1 ≤ w i)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k) :
    0 ≤ R w I k C L ∧ 0 ≤ S₀ w I k C L := by
  unfold R S₀
  simp_rw [missDown_eq,missUp_eq]
  exact ⟨sum_nonneg fun E he => mul_nonneg (wt_pos hw (mem_powersetCard.mp (hc he)).1).le
    (sum_nonneg fun x hx => (down_pos hw (hc he) (mem_filter.mp hx).1).le),
    sum_nonneg fun T ht => mul_nonneg (wt_pos hw (mem_powersetCard.mp (hl ht)).1).le
    (sum_nonneg fun x hx => (up_pos hw (hl ht) (mem_filter.mp hx).1).le)⟩

lemma more_upper (hw : ∀ i ∈ I, 1 ≤ w i) (hk : 2*k+1 < I.card) :
    total w I k < total w I (k+1) := by
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) (k+1))
  rw [← count, total, mul_sum]
  refine sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr (by omega)) ?_
  intro T ht
  obtain ⟨hs,ht'⟩ := mem_powersetCard.mp ht
  rw [mul_comm]
  apply mul_lt_mul_of_pos_left _ (wt_pos hw hs)
  have h := card_sdiff_of_subset hs
  calc
    _ < ((I \ T).card : ℝ) := by exact_mod_cast (show k+1 < (I \ T).card by omega)
    _ = ∑ _x ∈ I \ T, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun x hx => hw x (mem_sdiff.mp hx).1

private lemma full_scalar {u v c l r s a : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : (c-r)/u = (l-s)/v) (hr : r ≤ a*s) (hn : 0 ≤ r) (hs : 0 ≤ s)
    (hb : l-s ≤ v) (h : a*v < u) (he : c-a*l = u-a*v) :
    u ≤ c ∧ v ≤ l := by
  have eq := (div_eq_div_iff hu.ne' hv.ne').mp ht
  have heq : l-s = v := by
    by_contra hne
    have hpos := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_le_of_ne hb hne))
    nlinarith only [eq, hpos, mul_le_mul_of_nonneg_right hr hv.le,
      congrArg (fun x => x*v) he]
  rw [heq, div_self hv.ne', div_eq_iff hu.ne', one_mul] at ht
  constructor <;> linarith

private lemma zero_scalar {u v c l r s a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : (c-r)/u = (l-s)/v) (hr : r ≤ b*s) (hs : 0 ≤ s)
    (hb : 0 ≤ l-s) (h : u ≤ a*v) (hlt : b < a) (he : c-a*l = 0) :
    r ≤ 0 ∧ s ≤ 0 := by
  have eq := (div_eq_div_iff hu.ne' hv.ne').mp ht
  have h0 : s = 0 := by
    by_contra hn
    have h' := hr.trans_lt (mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne hs (Ne.symm hn)))
    nlinarith only [eq, mul_lt_mul_of_pos_right h' hv, mul_le_mul_of_nonneg_right h hb,
      congrArg (fun x => x*v) he]
  rw [h0,mul_zero] at hr
  exact ⟨hr,h0.le⟩

theorem projection_equality (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (ha : 1 ≤ A) (hab : A ≤ B) (hk : 2*k+1 ≤ I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hwit : witnesses C L) (hflow : expands w I k C L)
    (hcase : 1 < B ∨ 2*k+1 < I.card)
    (he : weight w C - A*B*weight w L = max 0 (total w I (k+1) - A*B*total w I k)) :
    (C = I.powersetCard (k+1) ∧ L = I.powersetCard k ∧ A*B*total w I k ≤ total w I (k+1)) ∨
    (C = ∅ ∧ L = ∅ ∧ total w I (k+1) ≤ A*B*total w I k) := by
  have hki : k < I.card := by omega
  have hu := total_pos hw (show k+1 ≤ I.card from hki)
  have hv := total_pos hw hki.le
  have ht := traffic hw hki hc hl
  obtain ⟨hn,hs⟩ := nonneg_losses hw hc hl
  obtain ⟨h0,hv'⟩ := traffic_range (C := C) hw hki hl
  rcases lt_or_ge (A*B*total w I k) (total w I (k+1)) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h.le)] at he
    have hr := loss_le hw hc hl (a := A*B) (mul_nonneg (by linarith) (by linarith))
      hflow (fun _ he _ ht hd => local_comparison hw hb ha hab hk hc hl hwit he ht hd)
    obtain ⟨h1,h2⟩ := full_scalar hu hv ht hr hn hs hv' h he
    exact Or.inl ⟨weight_eq_full hw hc h1,weight_eq_full hw hl h2,h.le⟩
  rw [max_eq_left (sub_nonpos.mpr h)] at he
  have hb1 : 1 < B := by
    by_contra hn
    have h1 : B = 1 := by linarith
    have h2 : A = 1 := by linarith
    rw [h1,h2,one_mul,one_mul] at h
    exact (more_upper hw (hcase.resolve_left hn)).not_ge h
  obtain ⟨b,hlt,hr⟩ := strict_loss hw hb ha hab hb1 hk hc hl hwit hflow
  obtain ⟨hr0,hs0⟩ := zero_scalar hu hv ht hr hs h0 h hlt he
  rcases C.eq_empty_or_nonempty with hem | hne
  · right
    refine ⟨hem,?_,h⟩
    subst C
    by_contra hn'
    obtain ⟨T,ht'⟩ := nonempty_iff_ne_empty.mpr hn'
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (hl ht')
    have hh := card_sdiff_of_subset hsub
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (I \ T).card by omega)
    exact notMem_empty _ (lower_closed hw hl hs0 ht' hx)
  have hcf := connected hc hne (fun _ he _ hx => upper_closed hw hc hr0 he hx)
    (fun _ ht _ hx => lower_closed hw hl hs0 ht hx)
  subst C
  have hle : L = I.powersetCard k := by
    refine Subset.antisymm hl ?_
    intro T hT
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
    have hh := card_sdiff_of_subset hsub
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (I \ T).card by omega)
    obtain ⟨hxi,hxt⟩ := mem_sdiff.mp hx
    have hm : insert x T ∈ I.powersetCard (k+1) := mem_powersetCard.mpr
      ⟨insert_subset hxi hsub,by rw [card_insert_of_notMem hxt,hcard]⟩
    simpa [erase_insert hxt] using upper_closed hw hc hr0 hm (mem_insert_self x T)
  subst L
  exact Or.inl ⟨rfl,rfl,sub_nonneg.mp he.ge⟩
end PT.Rank
