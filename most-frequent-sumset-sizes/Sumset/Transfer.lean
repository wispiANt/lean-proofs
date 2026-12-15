module

public import Sumset.Packing
public import RequestProject.MainTheorem

@[expose] public section

open scoped Pointwise
open Finset
namespace Sumsets.Packing

variable {k h q : ℕ}

def failures (h k q : ℕ) :=
  ((kSubsets q k).filter fun X => (h • X).card ≠ M h k).card

lemma partition (h k q : ℕ) :
    sizeCount h k q (M h k) + failures h k q = q.choose k := sizeCount_add _ _ _

lemma fail_iff (hk : 1 ≤ k) (x : Row k) :
    (h • univ.image x).card ≠ M h k ↔ ∃ d ∈ coeffVectors h k, dot d x = 0 := by
  rw [card_nsmul_image]
  refine ⟨exists_orth_of_card_ne hk,fun hx he => ?_⟩
  obtain ⟨a,ha,b,hb,hab,he'⟩ := (equal_sum_criterion x).mpr hx
  exact hab ((card_sumsOf_eq_iff h hk x).mp he ha hb he')

lemma failures_mono (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ h) : failures t k q ≤ failures h k q := by
  apply card_le_card
  intro X hX
  obtain ⟨hX,he⟩ := mem_filter.mp hX
  have hcard := (mem_powersetCard.mp hX).2
  refine mem_filter.mpr ⟨hX,?_⟩
  rw [← image_setVec hcard,fail_iff hk] at he ⊢
  obtain ⟨d,hd,hz⟩ := he
  obtain ⟨hn,hs,hw,hg,hp⟩ := mem_coeffVectors.mp hd
  exact ⟨d,mem_coeffVectors.mpr ⟨hn,hs,hw.trans ht,hg,hp⟩,hz⟩

lemma failures_upper (hk : 4 ≤ k) (hq : 0 < q) (hhq : h ≤ q) :
    (failures h k q : ℤ) ≤ A k * (q:ℤ)^(k-1) * (h:ℤ)^(k-2) := by
  apply le_trans _ (first_moment hk hq hhq)
  apply Int.ofNat_le.mpr
  refine (card_kSubsets_filter_le q k _).trans ((card_le_card ?_).trans
    (card_image_le (f := Prod.snd)))
  intro x hx
  obtain ⟨hx,_,he⟩ := mem_filter.mp hx
  obtain ⟨d,hd,hz⟩ := (fail_iff (by omega : 1 ≤ k) x).mp he
  exact mem_image.mpr ⟨(d,x),mem_filter.mpr ⟨mem_product.mpr ⟨hd,hx⟩,hz⟩,rfl⟩

lemma outside (hk : 1 ≤ k) (hh : 1 ≤ h) {y : ℕ}
    (hy : y ∉ (range h).image (P h k)) :
    sizeCount h k q y ≤ (bad h k q).card := by
  refine (sizeCount_le_exceptional _ _ _ _ hy).trans ((card_kSubsets_filter_le q k _).trans
    ((card_le_card ?_).trans (card_image_le (f := Prod.snd))))
  intro x hx
  rw [mem_filter,card_nsmul_image] at hx
  have H : ¬ ∀ d ∈ coeffVectors h k, ∀ e ∈ coeffVectors h k, dot d x = 0 → dot e x = 0 → d = e :=
    fun hno => hx.2.2 (card_sumsOf_mem_P hh hk hx.2.1 hno)
  push_neg at H
  obtain ⟨d,hd,e,he,hz,hz',hne⟩ := H
  exact mem_image.mpr ⟨(d,x),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,hx.1⟩,hz⟩,e,he,hne,hz'⟩,rfl⟩

lemma unique_injective (hh : 1 ≤ h) {x d : Row k} (hw : 2 ≤ weight d)
    (hu : ∀ e ∈ coeffVectors h k, dot e x = 0 → e = d) : Function.Injective x := by
  have aux {i j : Fin k} (hij : i < j) : x i ≠ x j := by
    intro he
    obtain ⟨hm,h1⟩ := single_sub_single_mem h hh hij
    have e := hu _ hm (by rw [dot_single_sub_single,he,sub_self])
    rw [e] at h1
    omega
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (aux h he).elim
  · exact h
  · exact (aux h he.symm).elim

lemma transfer (hh : 1 ≤ h) (s : Finset (Row k))
    (hs : ∀ d ∈ s, d ∈ coeffVectors h k ∧ 2 ≤ weight d)
    (Q : Finset ℤ → Prop) [DecidablePred Q]
    (hQ : ∀ d ∈ s, ∀ x : Row k, dot d x = 0 →
      (∀ e ∈ coeffVectors h k, dot e x = 0 → e = d) → Q (univ.image x)) :
    (inc q s).card ≤ (bad h k q).card + k.factorial * ((kSubsets q k).filter Q).card := by
  let T := inc q s \ bad h k q
  have H {d x} (hhx : (d,x) ∈ T) :
      d ∈ s ∧ x ∈ tuples q k ∧ dot d x = 0 ∧
        ∀ e ∈ coeffVectors h k, dot e x = 0 → e = d := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hhx
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨hd,hx⟩ := mem_product.mp hp
    refine ⟨hd,hx,hz,fun e he hze => ?_⟩
    by_contra hne
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(hs d hd).1,hx⟩,hz⟩,
      e,he,Ne.symm hne,hze⟩)
  have hT : T.card ≤ k.factorial * ((kSubsets q k).filter Q).card := by
    apply le_trans _ (card_tuples_filter_le q k Q)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨d,x⟩ hx
      obtain ⟨hd,hx,hz,hu⟩ := H hx
      exact mem_filter.mpr ⟨hx,unique_injective hh (hs d hd).2 hu,hQ d hd x hz hu⟩
    · rintro ⟨d,x⟩ hx ⟨e,y⟩ hy he
      change x = y at he
      subst y
      obtain ⟨hd,_,hz,_⟩ := H hx
      rw [(H hy).2.2.2 d (hs d hd).1 hz]
  have hsub : inc q s ⊆ bad h k q ∪ T := by
    intro p hp
    by_cases hb : p ∈ bad h k q
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hb⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))

end Sumsets.Packing
