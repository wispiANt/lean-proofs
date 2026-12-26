module

public import FranklWangUniform.FailureCount
public import FranklWangUniform.Pairwise
public import FranklWangUniform.Averages

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section
variable {n j : ℕ} {D A B : Finset (Fin n)} {F : Family n}

theorem clique_intersection (hi : PairwiseIntersecting 2 F)
    (ha : A ∈ cliqueLayer D j F) (hb : B ∈ F) : 3 ≤ (A ∩ B).card := by
  obtain ⟨hm,hd⟩ := mem_filter.mp ha
  have hc := (mem_powersetCard.mp hm).2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
  have h := hi _ (hd v hv) _ hb
  have h' := h.trans (card_le_card (inter_subset_inter (erase_subset v A) (Subset.refl B)))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have he := hi _ (hd w (mem_inter.mp hw).1) _ hb
  have eq : A.erase w ∩ B = (A ∩ B).erase w := by ext; simp
  rw [eq,card_erase_of_mem hw] at he
  omega

/-- Adjoin a fresh element to the layer and include all cliques. -/
theorem augment (hu : F ⊆ D.powersetCard j) (hi : PairwiseIntersecting 2 F)
    {v : Fin n} (hv : v ∉ D) :
    ∃ G : Family n, G ⊆ (insert v D).powersetCard (j+1) ∧ PairwiseIntersecting 3 G ∧
      G.card = F.card + (cliqueLayer D j F).card := by
  let S := F.image (insert v)
  let C := cliqueLayer D j F
  have notin (A) (ha : A ∈ F) : v ∉ A := fun h => hv ((mem_powersetCard.mp (hu ha)).1 h)
  have cs (A) (ha : A ∈ C) := mem_powersetCard.mp (mem_filter.mp ha).1
  have sc : S.card = F.card := by
    apply card_image_iff.mpr
    intro A ha B hb h
    have e := congrArg (fun X : Finset (Fin n) => X.erase v) h
    simpa only [erase_insert (notin A ha),erase_insert (notin B hb)] using e
  have dis : Disjoint S C := by
    apply disjoint_left.mpr
    intro X hX hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    exact hv ((cs _ hx).1 (mem_insert_self _ _))
  refine ⟨S ∪ C, ?_, ?_, by rw [card_union_eq_card_add_card.mpr dis,sc]⟩
  · intro X hX
    apply mem_powersetCard.mpr
    rcases mem_union.mp hX with h|h
    · obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hu ha)
      exact ⟨insert_subset_insert _ hs,by rw [card_insert_of_notMem (notin A ha),hc]⟩
    exact ⟨(cs _ h).1.trans (subset_insert _ _),(cs _ h).2⟩
  have cross (A) (ha : A ∈ C) (B) (hb : B ∈ S) : 3 ≤ (A ∩ B).card := by
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hb
    exact (clique_intersection hi ha hx).trans
      (card_le_card (inter_subset_inter (Subset.refl A) (subset_insert _ _)))
  intro A ha B hb
  rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
  · obtain ⟨X,hx,rfl⟩ := mem_image.mp a
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp b
    have eq : insert v X ∩ insert v Y = insert v (X ∩ Y) := by ext; simp; tauto
    rw [eq,card_insert_of_notMem (fun h => notin X hx (mem_inter.mp h).1)]
    exact Nat.succ_le_succ (hi _ hx _ hy)
  · rw [inter_comm]; exact cross _ b _ a
  · exact cross _ a _ b
  · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by rw [(cs _ b).2]; omega)
    exact (clique_intersection hi a ((mem_filter.mp b).2 w hw)).trans
      (card_le_card (inter_subset_inter (Subset.refl A) (erase_subset _ _)))

namespace TailData
variable {p : EndpointParameters} (T : TailData p) {c : Finset (Fin p.n)}

theorem double_card (hc : c ∈ T.double) : (T.tail \ c).card = p.q+1 := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_filter.mp hc).1
  rw [card_sdiff_of_subset hs,T.tail_card,he]
  unfold EndpointParameters.n
  have := p.two_le_d
  omega

theorem double_intersection (hc : c ∈ T.double) :
    PairwiseIntersecting 2 (T.legalComplements (T.tail \ c)) := by
  intro A ha B hb
  obtain ⟨ha,hla⟩ := mem_filter.mp ha
  obtain ⟨hb,hlb⟩ := mem_filter.mp hb
  by_contra! lt
  obtain ⟨v,hv,hs⟩ : ∃ v ∈ T.tail \ c, A ∩ B ⊆ {v} := by
    by_cases he : A ∩ B = ∅
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.tail \ c).card by rw [T.double_card hc]; omega)
      exact ⟨v,hv,by simp [he]⟩
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    obtain ⟨v,hv⟩ := card_eq_one.mp (show (A ∩ B).card = 1 by omega)
    exact ⟨v,mem_powerset.mp ha (mem_inter.mp (hv.symm ▸ mem_singleton_self v : v ∈ A ∩ B)).1,
      hv.subset⟩
  apply T.active_no_cover (T.double_extension_single hc hv) hla hlb
  intro x hx
  have h := @hs x
  simp only [mem_sdiff,mem_union,mem_insert,mem_inter,mem_singleton] at h hx ⊢
  tauto

end TailData

def A₂ (l q : ℚ) := (l+1)*l / ((q+1)*q) * (1 + (1/4)*l/(l+2))
def A₃ (l q : ℚ) := (l+2)*(l+1)*l / ((q+2)*(q+1)*q) * (1 + (9/10)*l/(l+2))

theorem ratio_two (r : PairwiseRatioBound) (p : EndpointParameters)
    (hD : D.card = p.q+1) (hu : F ⊆ D.powersetCard (p.l+1)) (hi : PairwiseIntersecting 2 F) :
    (F.card : ℚ) / (↑((p.q+1).choose (p.l+1)) : ℚ) ≤ A₂ p.l p.q := by
  obtain ⟨G,hg,hI,he⟩ := relabel (show D.card = p.q+2-1 by omega) hu hi
  have b := r p 2 (Or.inl rfl) hg hI
  rw [density,inter_eq_left.mpr (show G ⊆ univ.powersetCard (p.l+2-1) from hg),
    card_univ,Fintype.card_fin,he] at b
  simp [Nat.descFactorial_succ] at b
  unfold A₂
  convert b using 1; ring

theorem ratio_three (r : PairwiseRatioBound) (p : EndpointParameters)
    (hD : D.card = p.q+2) (hu : F ⊆ D.powersetCard (p.l+2)) (hi : PairwiseIntersecting 3 F) :
    (F.card : ℚ) / (↑((p.q+2).choose (p.l+2)) : ℚ) ≤ A₃ p.l p.q := by
  obtain ⟨G,hg,hI,he⟩ := relabel (show D.card = p.q+3-1 by omega) hu hi
  have b := r p 3 (Or.inr rfl) hg hI
  rw [density,inter_eq_left.mpr (show G ⊆ univ.powersetCard (p.l+3-1) from hg),
    card_univ,Fintype.card_fin,he] at b
  simp [Nat.descFactorial_succ] at b
  unfold A₃
  convert b using 1; ring

theorem augment_ratio (p : EndpointParameters) (a b : ℚ) :
    (p.l+2 : ℚ) * (a / (p.q+1).choose (p.l+1)) +
      p.d * (b / (p.q+1).choose (p.l+2)) =
    (p.q+2 : ℚ) * ((a+b) / (p.q+2).choose (p.l+2)) := by
  have h := Nat.add_one_mul_choose_eq (p.q+1) (p.l+1)
  have e := Nat.choose_mul_succ_eq (p.q+1) (p.l+2)
  rw [show p.q+1+1-(p.l+2) = p.d by unfold EndpointParameters.q; omega] at e
  have hd := p.two_le_d
  have hq : p.q = p.d+p.l := rfl
  have h₁ : (0 : ℚ) < (p.q+1).choose (p.l+1) := by
    exact_mod_cast Nat.choose_pos (by omega : p.l+1 ≤ p.q+1)
  have h₂ : (0 : ℚ) < (p.q+1).choose (p.l+2) := by
    exact_mod_cast Nat.choose_pos (by omega : p.l+2 ≤ p.q+1)
  have h₃ : (0 : ℚ) < (p.q+2).choose (p.l+2) := by
    exact_mod_cast Nat.choose_pos (by omega : p.l+2 ≤ p.q+2)
  have e₁ : (p.q+2 : ℚ) * (p.q+1).choose (p.l+1) =
      (↑((p.q+2).choose (p.l+2)) : ℚ) * (p.l+2 : ℚ) := by exact_mod_cast h
  have e₂ : (↑((p.q+1).choose (p.l+2)) : ℚ) * (p.q+2 : ℚ) =
      (↑((p.q+2).choose (p.l+2)) : ℚ) * p.d := by exact_mod_cast e
  have u : (p.l+2 : ℚ) / (p.q+1).choose (p.l+1) =
      (p.q+2 : ℚ) / (p.q+2).choose (p.l+2) := by
    rw [div_eq_div_iff h₁.ne' h₃.ne',mul_comm,e₁]
  have v : (p.d : ℚ) / (p.q+1).choose (p.l+2) =
      (p.q+2 : ℚ) / (p.q+2).choose (p.l+2) := by
    rw [div_eq_div_iff h₂.ne' h₃.ne',mul_comm,← e₂,mul_comm]
  linear_combination a*u + b*v

namespace TailData
variable {p : EndpointParameters} (T : TailData p) {c : Finset (Fin p.n)}

def alpha (D : Finset (Fin p.n)) := density D (p.l+1) (T.legalComplements D)
def gamma (D : Finset (Fin p.n)) :=
  density D (p.l+2) (cliqueLayer D (p.l+1) (T.legalComplements D))

theorem pair_bounds (r : PairwiseRatioBound) (hc : c ∈ T.double) :
    T.alpha (T.tail \ c) ≤ A₂ p.l p.q ∧
    (p.l+2 : ℚ) * T.alpha (T.tail \ c) + p.d * T.gamma (T.tail \ c) ≤
      (p.q+2 : ℚ) * A₃ p.l p.q := by
  let D := T.tail \ c
  let F := T.legalComplements D ∩ D.powersetCard (p.l+1)
  have hu : F ⊆ D.powersetCard (p.l+1) := inter_subset_right
  have hi : PairwiseIntersecting 2 F := fun A ha B hb =>
    T.double_intersection hc A (mem_inter.mp ha).1 B (mem_inter.mp hb).1
  have hv : T.first ∉ D := fun h => (T.mem_tail.mp (mem_sdiff.mp h).1).1 rfl
  have he : D.card = p.q+1 := T.double_card hc
  have ce : cliqueLayer D (p.l+1) F = cliqueLayer D (p.l+1) (T.legalComplements D) := by
    ext Y
    simp only [cliqueLayer,mem_filter]
    apply and_congr_right
    intro hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
    apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    unfold F
    rw [mem_inter,and_iff_left_iff_imp]
    exact fun _ => mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,by
      rw [card_erase_of_mem hw,hc,Nat.add_sub_cancel]⟩
  obtain ⟨G,hg,hi',hg'⟩ := augment hu hi hv
  have hgD : (insert T.first D).card = p.q+2 := by rw [card_insert_of_notMem hv,he]
  have bound := ratio_three r p hgD hg hi'
  rw [hg',Nat.cast_add,ce] at bound
  change T.alpha D ≤ _ ∧ _ * T.alpha D + _ * T.gamma D ≤ _
  unfold alpha gamma density
  rw [he,inter_eq_left.mpr (show cliqueLayer D (p.l+1) (T.legalComplements D) ⊆
    D.powersetCard (p.l+2) from filter_subset _ _),augment_ratio]
  exact ⟨ratio_two r p he hu hi,mul_le_mul_of_nonneg_left bound (by positivity)⟩

end TailData
end
end FranklWangUniform
