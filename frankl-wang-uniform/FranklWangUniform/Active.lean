module

public import FranklWangUniform.ExcludeStar

@[expose] public section

namespace FranklWangUniform.TailData
open Finset
variable {p : EndpointParameters} (T : TailData p) {x W A Q : Finset (Fin p.n)}

def Core (T : TailData p) (Q W : Finset (Fin p.n)) :=
  W.card = 3 ∧ InitialIn W Q ∧
  ∀ A ∈ Q.powersetCard p.d, A ∈ T.legal ↔ (A ∩ W).card ≤ 1

theorem complement_legal (hq : Q.card = p.q) (ha : A ∈ Q.powersetCard p.d) :
    Q \ A ∈ Q.powersetCard p.l ∧ (Q \ A ∈ T.legalComplements Q ↔ A ∈ T.legal) := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  have e : Q \ (Q \ A) = A := by ext j; simp; grind
  exact ⟨mem_powersetCard.mpr ⟨sdiff_subset,by
    rw [card_sdiff_of_subset sa,hq,ca,EndpointParameters.q]; omega⟩,
    by simp [legalComplements,sdiff_subset,e]⟩

theorem active_core (hx : x ∈ T.single) (hp : T.BasePartition) (hz : T.surplus x = 0) :
    p.P = 0 ∧ ∃ W, T.Core (T.tail \ x) W := by
  have hq := T.active_card hx
  have h := (localScoreBound p _ (T.legalComplements (T.tail \ x)) hq (filter_subset _ _)
    (T.active_complements_intersect hx) (T.active_complements_increasing hx)).2
    T.active_complements_shifted
  have he : localScore p (T.tail \ x) (T.legalComplements (T.tail \ x)) =
      2*p.l/(p.q : ℚ) := by
    rw [T.localScore_eq_two_sub_phi,sub_eq_zero.mp hz]
    have h₀ : (0 : ℚ) < p.q := by
      exact_mod_cast (show 0 < p.q by have := p.two_le_d; unfold EndpointParameters.q; omega)
    field_simp
    simp only [EndpointParameters.q,Nat.cast_add]
    ring
  rcases h he with ⟨hg,W,hw,hi,eq⟩|⟨ht,W,hw,hi,eq⟩
  · obtain ⟨w,rfl⟩ := card_eq_one.mp hw
    have hm := hi.1 (mem_singleton_self w)
    exfalso
    apply T.exclude_star hx hp hg hm
    intro A ha hn
    obtain ⟨hc,he⟩ := T.complement_legal hq ha
    apply he.mp
    exact (mem_inter.mp (eq.symm ▸ mem_filter.mpr
      ⟨hc,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hm,hn⟩)⟩ :
      (T.tail \ x) \ A ∈ T.legalComplements (T.tail \ x) ∩ (T.tail \ x).powersetCard p.l)).1
  refine ⟨ht,W,hw,hi,?_⟩
  intro A ha
  obtain ⟨hc,he⟩ := T.complement_legal hq ha
  have e : ((T.tail \ x) \ A) ∩ W = W \ A := by
    have sub := hi.1
    ext j
    simp only [mem_inter,mem_sdiff]
    grind
  have u := congrArg (fun G : Family p.n => (T.tail \ x) \ A ∈ G) eq
  simp only [mem_inter,mem_filter,hc,and_true,true_and,e,he,card_sdiff,hw] at u
  exact (iff_of_eq u).trans (by omega)

theorem single_move (hx : x ∈ T.single) {i j} (hi : i ∈ x) (hj : j ∈ T.tail \ x)
    (hlt : i < j) : insert j (x.erase i) ∈ T.single := by
  obtain ⟨hx,hH⟩ := mem_filter.mp hx
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have e := T.shifted _ hH _ _ hlt (mem_insert_of_mem hi) (by simp [(T.mem_tail.mp hj).2,hn])
  rw [erase_insert_of_ne (T.mem_tail.mp (sx hi)).2.symm,insert_comm] at e
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hj ((erase_subset _ _).trans sx),
    by rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_add_one hi,cx]⟩,e⟩

theorem tie_large (he : p.P = 0) : 3 ≤ p.l := by
  by_contra! hn
  have hd := p.d_le_two_l
  rcases p.small (by omega) with ⟨a,b⟩|⟨a,b⟩|⟨a,b|b⟩|⟨a,b⟩ <;>
    norm_num [EndpointParameters.P,a,b] at he; omega

theorem core_initial (hx : x ∈ T.single) (hc : T.Core (T.tail \ x) W)
    (hl : 3 ≤ p.l) (all : ∀ z ∈ T.single, ∃ V, T.Core (T.tail \ z) V) :
    InitialIn W T.tail := by
  obtain ⟨cw,hw,rule⟩ := hc
  have sw := hw.1
  have hq := T.active_card hx
  have hq' : p.q = p.d+p.l := rfl
  have hd := p.l_lt_d
  refine ⟨sw.trans sdiff_subset,?_⟩
  intro j hj i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  by_cases hix : i ∈ x
  swap
  · exact hw.2 j hj i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,hix⟩,hn⟩)
  by_contra! he
  have lt := lt_of_le_of_ne he (by rintro rfl; contradiction)
  let Q := T.tail \ x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q \ W).card by
    unfold Q; rw [card_sdiff_of_subset sw]; omega)
  obtain ⟨hyq,hyn⟩ := mem_sdiff.mp hy
  have hy' := hw.2 j hj y hy
  let z := insert y (x.erase i)
  have hz : z ∈ T.single := T.single_move hx hix hyq (lt.trans hy')
  obtain ⟨V,cv,hv,rule'⟩ := all z hz
  have sq : Q.erase y ⊆ T.tail \ z := by
    intro a ha
    simp only [Q,z,mem_sdiff,mem_erase,mem_insert] at ha ⊢
    tauto
  have sw' : W ⊆ T.tail \ z := (subset_erase.mpr ⟨sw,hyn⟩).trans sq
  have hi' : i ∈ T.tail \ z := mem_sdiff.mpr ⟨hi,by simp [z,(lt.trans hy').ne]⟩
  have ne : ¬W ⊆ V := by
    intro e
    have eq := eq_of_subset_of_card_le e (by omega)
    subst V
    exact lt.not_ge (hv.2 j hj i (mem_sdiff.mpr ⟨hi',hn⟩)).le
  obtain ⟨w,hw',hwn⟩ := not_subset.mp ne
  obtain ⟨w',hh⟩ := card_pos.mp (show 0 < (W.erase w).card by rw [card_erase_of_mem hw']; omega)
  obtain ⟨ne',hw''⟩ := mem_erase.mp hh
  obtain ⟨S,ss,cs⟩ := exists_subset_card_eq (show p.d-2 ≤ ((Q \ W).erase y).card by
    rw [card_erase_of_mem hy,card_sdiff_of_subset sw,hq]; omega)
  have s₁ : S ⊆ Q.erase y := ss.trans (erase_subset_erase _ sdiff_subset)
  have s₂ (a) (ha : a ∈ S) : a ∉ V ∧ a ∉ W := by
    have h := mem_of_mem_erase (ss ha)
    exact ⟨fun e => (hw.2 w hw' a h).not_ge (hv.2 a e w (mem_sdiff.mpr ⟨sw' hw',hwn⟩)).le,
      (mem_sdiff.mp h).2⟩
  let A := insert w (insert w' S)
  have ca : A.card = p.d := by
    unfold A
    rw [card_insert_of_notMem (by simp [ne'.symm,show w ∉ S from fun h => (s₂ w h).2 hw']),
      card_insert_of_notMem (fun h => (s₂ w' h).2 hw'')]
    omega
  have l := (rule' A (mem_powersetCard.mpr ⟨insert_subset (sw' hw')
    (insert_subset (sw' hw'') (s₁.trans sq)),ca⟩)).mpr (by
      apply (card_le_card (show A ∩ V ⊆ {w'} from ?_)).trans (card_singleton _).le
      intro a ha
      simp only [A,mem_inter,mem_insert,mem_singleton] at ha ⊢
      grind)
  have h := (rule A (mem_powersetCard.mpr ⟨insert_subset (sw hw')
    (insert_subset (sw hw'') (s₁.trans (erase_subset _ _))),ca⟩)).mp l
  have h' : w = w' := card_le_one.mp h w (by simp [A,hw']) w' (by simp [A,hw''])
  exact ne' h'.symm

theorem common_core (he : T.H.card = (p.n-2).choose p.d) (hne : T.single.Nonempty) :
    p.P = 0 ∧ ∃ W, W.card = 3 ∧ W ⊆ T.tail ∧ ∀ x ∈ T.single, T.Core (T.tail \ x) W := by
  obtain ⟨_,hp,hz⟩ := tightness_of_shifted_maximum T missingSetCount localScoreBound doubleSectionSurplus he
  have all (x) (hx : x ∈ T.single) := (T.active_core hx hp (hz x hx)).2
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ht,W,hw⟩ := T.active_core hx hp (hz x hx)
  have hl := tie_large ht
  have iw := T.core_initial hx hw hl all
  refine ⟨ht,W,hw.1,iw.1,?_⟩
  intro y hy
  obtain ⟨V,hv⟩ := all y hy
  have iv := T.core_initial hy hv hl all
  have eq : V = W := by
    have e := hv.1.trans hw.1.symm
    by_contra ne
    obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬ V ⊆ W from fun h => ne (eq_of_subset_of_card_le h e.ge))
    obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬ W ⊆ V from fun h => ne (eq_of_subset_of_card_le h e.le).symm)
    exact (iv.2 a ha b (mem_sdiff.mpr ⟨iw.1 hb,hb'⟩)).not_ge
      (iw.2 b hb a (mem_sdiff.mpr ⟨iv.1 ha,ha'⟩)).le
  exact eq ▸ hv

end FranklWangUniform.TailData
