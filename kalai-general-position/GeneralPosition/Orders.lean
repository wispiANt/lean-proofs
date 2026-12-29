module

public import GeneralPosition.Statements

@[expose] public section

namespace Cascade.Orders
open Finset
noncomputable section
variable {A L : Type} [DecidableEq A] [DecidableEq L] (score : L → A → ℝ)

open Classical in
def first (S : Finset A) (T : Finset L) (x : A) : Finset L :=
  T.filter fun y => ∀ z ∈ S, z ≠ x → score y z < score y x

omit [DecidableEq L] in
theorem mem_first {S : Finset A} {T : Finset L} {x : A} {y : L} :
    y ∈ first score S T x ↔ y ∈ T ∧ ∀ z ∈ S, z ≠ x → score y z < score y x :=
  mem_filter

structure Ranking (S : Finset A) (T : Finset L) (j : ℕ) (b : A) (p : A → ℕ) : Prop where
  base : b ∈ S
  freq : j ≤ (first score S T b).card
  inj : Set.InjOn p ↑(S.erase b)
  bound : ∀ x ∈ S.erase b, j < p x
  lists : ∀ x ∈ S.erase b, ∃ U ⊆ T, p x ≤ U.card ∧
    ∀ y ∈ U, ∀ z ∈ S.erase b, p x ≤ p z → score y z < score y b

theorem rank (hinj : ∀ y, Set.InjOn (score y) ↑(S : Finset A))
    (T : Finset L) (j : ℕ) (hne : S.Nonempty)
    (hn : (S.card-1)*(S.card+2*j)+2*j ≤ 2*T.card) :
    ∃ b p, Ranking score S T j b p := by
  classical
  induction S using Finset.strongInductionOn generalizing T j with
  | _ S ih =>
    obtain ⟨a,ha⟩ := hne
    by_cases h1 : S.card = 1
    · have hs := eq_singleton_iff_unique_mem.mpr
        (show a ∈ S ∧ ∀ x ∈ S, x = a from
          ⟨ha,fun x hx => card_le_one.mp h1.le x hx a ha⟩)
      subst S
      have he : first score {a} T a = T := by ext; simp [mem_first]
      exact ⟨a,fun _ => 0,by constructor <;> simp [he]; omega⟩
    have hstep : ∃ x ∈ S, ∃ V ⊆ T, T.card ≤ V.card + j ∧
        ∀ b ∈ S.erase x, j+1 ≤ (first score (S.erase x) V b).card →
          j+1 ≤ (first score S T b).card := by
      by_cases h : ∃ x ∈ S, (first score S T x).card ≤ j
      · obtain ⟨x,hx,hsmall⟩ := h
        let V := T \ first score S T x
        refine ⟨x,hx,V,sdiff_subset,?_,?_⟩
        · unfold V
          rw [card_sdiff_of_subset (show first score S T x ⊆ T from filter_subset _ _)]
          omega
        intro b hb hh
        apply hh.trans
        apply card_le_card
        intro y hy
        obtain ⟨hy,hbest⟩ := (mem_first score).mp hy
        obtain ⟨hy,hnx⟩ := mem_sdiff.mp hy
        obtain ⟨hbx,hb⟩ := mem_erase.mp hb
        apply (mem_first score).mpr
        refine ⟨hy,fun z hz hzb => ?_⟩
        by_cases hzx : z = x
        · subst z
          by_contra! hle
          have hlt := hle.lt_of_ne (fun he => hbx (hinj y hb hx he))
          apply hnx
          refine (mem_first score).mpr ⟨hy,fun w hw hwx => ?_⟩
          by_cases hwb : w = b
          · exact hwb.symm ▸ hlt
          exact (hbest w (mem_erase.mpr ⟨hwx,hw⟩) hwb).trans hlt
        exact hbest z (mem_erase.mpr ⟨hzx,hz⟩) hzb
      push Not at h
      exact ⟨a,ha,T,Subset.rfl,by omega,fun b hb _ => h b (mem_erase.mp hb).2⟩
    obtain ⟨x,hx,V,hv,hsize,hstep⟩ := hstep
    have hc := card_erase_of_mem hx
    have hpos := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    have hbnd : ((S.erase x).card-1)*((S.erase x).card+2*(j+1))+2*(j+1) ≤ 2*V.card := by
      have h2 : S.card = ((S.erase x).card-1)+2 := by omega
      have h3 : S.card-1 = ((S.erase x).card-1)+1 := by omega
      rw [h3,h2] at hn
      rw [show (S.erase x).card + 2*(j+1) = ((S.erase x).card-1)+1+2*(j+1) by omega]
      nlinarith
    obtain ⟨b,p,hp⟩ := ih _ (erase_ssubset hx)
      (fun y => (hinj y).mono (coe_subset.mpr (erase_subset _ _))) V (j+1)
      (card_pos.mp (by omega)) hbnd
    have hf := hstep b hp.base hp.freq
    have hbx := (mem_erase.mp hp.base).1
    let q := Function.update p x (j+1)
    have hrest (z) (hz : z ∈ S.erase b) (hne : z ≠ x) :
        z ∈ (S.erase x).erase b := by simp only [mem_erase] at hz ⊢; tauto
    have hq (z) (hz : z ∈ S.erase b) (hne : z ≠ x) : j+1 < q z := by
      simpa [q,hne] using hp.bound z (hrest z hz hne)
    have hqx : q x = j+1 := by simp [q]
    refine ⟨b,q,⟨(mem_erase.mp hp.base).2,by omega,?_,?_,?_⟩⟩
    · intro u hu v hv he
      by_cases hux : u = x
      · by_contra h
        subst u
        have := hq v hv (Ne.symm h)
        omega
      by_cases hvx : v = x
      · subst v
        have := hq u hu hux
        omega
      exact hp.inj (hrest _ hu hux) (hrest _ hv hvx) (by simpa [q,hux,hvx] using he)
    · intro z hz
      by_cases h : z = x
      · simp [h,hqx]
      exact Nat.lt_trans (by omega) (hq z hz h)
    intro z hz
    by_cases h : z = x
    · subst z
      exact ⟨_,filter_subset _ _,hqx.trans_le hf,fun y hy w hw _ =>
        (mem_first score |>.mp hy).2 w (mem_erase.mp hw).2 (mem_erase.mp hw).1⟩
    obtain ⟨U,hu,hs,hl⟩ := hp.lists z (hrest z hz h)
    refine ⟨U,hu.trans hv,by simpa [q,h] using hs,fun y hy w hw hle => ?_⟩
    have hwx : w ≠ x := by
      intro he
      have := hq _ hz h
      rw [he,hqx] at hle
      omega
    exact hl y hy w (hrest w hw hwx) (by simpa [q,h,hwx] using hle)

theorem greedy {p : A → ℕ} {V : A → Finset L} [Nonempty L]
    (D : Finset A) (hi : Set.InjOn p ↑D) (hp : ∀ x ∈ D, 0 < p x)
    (hv : ∀ x ∈ D, p x ≤ (V x).card) :
    ∃ y : A → L, Set.InjOn y ↑D ∧ ∀ x ∈ D, y x ∈ V x := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hn : D.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.arbitrary _,by simp⟩
    obtain ⟨x,hx,hmax⟩ := D.exists_max_image p hn
    have hs := erase_subset x D
    obtain ⟨y,hy,he⟩ := ih _ (erase_ssubset hx) (hi.mono (coe_subset.mpr hs))
      (fun z hz => hp z (hs hz)) (fun z hz => hv z (hs hz))
    have hcard : D.card ≤ p x := by
      rw [← card_range (p x)]
      apply card_le_card_of_injOn (fun z => p z - 1)
      · intro z hz
        exact mem_range.mpr (by dsimp; have := hp z hz; have := hmax z hz; omega)
      intro u hu v hv he
      apply hi hu hv
      have := hp u hu
      have := hp v hv
      dsimp at he
      omega
    obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
      (show ((D.erase x).image y).card < (V x).card from
        card_image_le.trans_lt ((card_lt_card (erase_ssubset hx)).trans_le
          (hcard.trans (hv x hx))))
    refine ⟨Function.update y x l,?_,?_⟩
    · intro u hu v hv heq
      by_cases hux : u = x
      · subst u
        by_contra h
        exact hl' (mem_image.mpr ⟨v,mem_erase.mpr ⟨Ne.symm h,hv⟩,by
          simpa [Ne.symm h] using heq.symm⟩)
      by_cases hvx : v = x
      · subst v
        exact (hl' (mem_image.mpr ⟨u,mem_erase.mpr ⟨hux,hu⟩,by
          simpa [hux] using heq⟩)).elim
      exact hy (mem_erase.mpr ⟨hux,hu⟩) (mem_erase.mpr ⟨hvx,hv⟩)
        (by simpa [hux,hvx] using heq)
    intro z hz
    by_cases h : z = x
    · simpa [h]
    simpa [h] using he z (mem_erase.mpr ⟨h,hz⟩)

theorem ordered_choice [Nonempty L] (S : Finset A) (T : Finset L)
    (hinj : ∀ y ∈ T, Set.InjOn (score y) ↑S) (hne : S.Nonempty)
    (hn : S.card.choose 2 ≤ T.card) :
    ∃ (b : A) (y : A → L), b ∈ S ∧ Set.InjOn y ↑(S.erase b) ∧
      (∀ x ∈ S.erase b, y x ∈ T) ∧
      ∀ D ⊆ S.erase b, D.Nonempty → ∃ z ∈ D, ∀ x ∈ D, score (y x) z < score (y x) b := by
  classical
  have hn' : (S.card-1)*(S.card+2*0)+2*0 ≤ 2*T.card := by
    simp only [mul_zero,add_zero,mul_comm (S.card-1)]
    have he := Nat.choose_two_right S.card
    have hm : 2 ∣ S.card * (S.card-1) := by
      rcases Nat.even_or_odd S.card with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      exact dvd_mul_of_dvd_right (by obtain ⟨a,ha⟩ := h; omega) _
    omega
  obtain ⟨b,p,h⟩ := rank (fun y : ↥T => score y.val) (fun y => hinj y.val y.property)
    univ 0 hne (by simpa using hn')
  let V := fun x => T.filter fun y =>
    ∀ z ∈ S.erase b, p x ≤ p z → score y z < score y b
  have hv (x) (hx : x ∈ S.erase b) : p x ≤ (V x).card := by
    obtain ⟨U,_,hu,hbest⟩ := h.lists x hx
    apply hu.trans
    exact card_le_card_of_injOn Subtype.val
      (fun y hy => mem_filter.mpr ⟨y.property,hbest y hy⟩) Subtype.val_injective.injOn
  obtain ⟨y,hy,he⟩ := greedy _ h.inj h.bound hv
  refine ⟨b,y,h.base,hy,fun x hx => (mem_filter.mp (he x hx)).1,fun D hd hh => ?_⟩
  obtain ⟨z,hz,hmax⟩ := D.exists_max_image p hh
  exact ⟨z,hz,fun x hx => (mem_filter.mp (he x (hd hx))).2 z (hd hz) (hmax x hx)⟩

end
end Cascade.Orders
