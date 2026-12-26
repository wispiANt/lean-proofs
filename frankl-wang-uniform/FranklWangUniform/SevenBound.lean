module

public import FranklWangUniform.TwoCliques

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {Q A B T W X : Finset (Fin n)} {F : Family n}

theorem core_initial (hq : Q.card = 7) (ht : T.card = 3) (hs : T ⊆ Q)
    (hsh : ShiftedIn Q F) (he : F ∩ Q.powersetCard 3 = triFamily Q T) : InitialIn T Q := by
  refine ⟨hs,?_⟩
  intro i hi j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  by_contra! h
  have lt := lt_of_le_of_ne h (by rintro rfl; contradiction)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.erase i).card by rw [card_erase_of_mem hi,ht]; omega)
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Q \ insert j T).card by
    rw [card_sdiff_of_subset (insert_subset hj hs),card_insert_of_notMem hn,hq,ht]; decide)
  obtain ⟨hz,hnz⟩ := mem_sdiff.mp hz
  simp only [mem_insert,not_or] at hnz
  let D := insert z (T.erase x)
  have sd : D ⊆ Q := insert_subset hz ((erase_subset _ _).trans hs)
  have cd : D.card = 3 := by
    rw [show D = insert z (T.erase x) from rfl,card_insert_of_notMem
      (fun e => hnz.2 (mem_of_mem_erase e)),card_erase_of_mem hx,ht]
  have hd : D ∈ F ∩ Q.powersetCard 3 := by
    rw [he]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sd,cd⟩,?_⟩
    unfold D
    rw [insert_inter_of_notMem hnz.2,inter_eq_left.mpr (erase_subset _ _),card_erase_of_mem hx,ht]
  have hiD : i ∈ D := mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hi⟩)
  have hjD : j ∉ D := by simp [D,hn,Ne.symm hnz.1]
  have h' : insert j (D.erase i) ∈ F ∩ Q.powersetCard 3 := mem_inter.mpr
    ⟨hsh _ (mem_inter.mp hd).1 _ hj _ hiD lt hjD,mem_powersetCard.mpr
      ⟨insert_subset hj ((erase_subset _ _).trans sd),by
        rw [card_insert_of_notMem (fun e => hjD (mem_of_mem_erase e)),card_erase_of_mem hiD,cd]⟩⟩
  rw [he] at h'
  have u := (mem_filter.mp h').2
  have e : insert j (D.erase i) ∩ T = (T.erase x).erase i := by
    ext; simp [D]; grind
  rw [e,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hi⟩),card_erase_of_mem hx,ht] at u
  omega

theorem core_cliques (hq : Q.card = 7) (ht : T.card = 3) (hs : T ⊆ Q)
    (h : F ∩ Q.powersetCard 3 ⊆ triFamily Q T) : (cliqueLayer Q 3 F).card ≤ 4 := by
  have sub : cliqueLayer Q 3 F ⊆ (Q \ T).image (fun x => insert x T) := by
    intro A ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    have hit (x) (hx : x ∈ A) : 2 ≤ (A.erase x ∩ T).card :=
      (mem_filter.mp (h (mem_inter.mpr ⟨hd x hx,mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans sa,by rw [card_erase_of_mem hx,ca]⟩⟩))).2
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A ∩ T).card from
      lt_of_lt_of_le (by omega : 0 < 2) ((hit x hx).trans
        (card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl))))
    have e := hit y (mem_inter.mp hy).1
    rw [show A.erase y ∩ T = (A ∩ T).erase y by ext; simp,card_erase_of_mem hy] at e
    have st : T ⊆ A := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
    obtain ⟨z,hz⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset st]; omega : (A \ T).card = 1)
    have hz' := mem_sdiff.mp (show z ∈ A \ T by simp [hz])
    exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨sa hz'.1,hz'.2⟩,eq_of_subset_of_card_le
      (insert_subset hz'.1 st) (by rw [card_insert_of_notMem hz'.2]; omega)⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_sdiff_of_subset hs,hq,ht]))

theorem seven_two (hq : Q.card = 7) (hi : PairwiseIntersecting 1 F)
    (hsh : ShiftedIn Q F) (ha : A ∈ cliqueLayer Q 3 F) (hb : B ∈ cliqueLayer Q 3 F)
    (hne : A ≠ B) :
    2*(F ∩ Q.powersetCard 3).card + (cliqueLayer Q 3 F).card ≤ 30 ∧
    (2*(F ∩ Q.powersetCard 3).card + (cliqueLayer Q 3 F).card = 30 → TriangleLayer Q F 3) := by
  obtain ⟨ht,hw,hs⟩ := core_size ha hb hi hne
  have st : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have bad (X) (hx : X ∈ F ∩ Q.powersetCard 3) (h : (X ∩ (A ∩ B)).card < 2) :
      X ⊆ A ∪ B ∧ (X ∩ (A ∩ B)).card + 1 = 2 := by
    obtain ⟨hx,hc⟩ := mem_inter.mp hx
    exact common_or_inside (mem_powersetCard.mp hc).2
      (by rw [inter_comm]; exact clique_hits hi ha hx)
      (by rw [inter_comm]; exact clique_hits hi hb hx) h
  have h := count_bad hq ht hw st hs hi bad
  by_cases e : F ∩ Q.powersetCard 3 ⊆ triFamily Q (A ∩ B)
  · have g := core_cliques hq ht (st.trans hs) e
    refine ⟨by omega,fun eq => ?_⟩
    have hf := eq_of_subset_of_card_le e ((tri_card hq ht (st.trans hs)).trans (by omega))
    exact ⟨_,ht,core_initial hq ht (st.trans hs) hsh hf,hf⟩
  obtain ⟨X,hx,hn⟩ := not_subset.mp e
  have hp := card_pos.mpr (show ((F ∩ Q.powersetCard 3) \ triFamily Q (A ∩ B)).Nonempty from
    ⟨X,mem_sdiff.mpr ⟨hx,hn⟩⟩)
  have hl : (X ∩ (A ∩ B)).card < 2 := by
    by_contra! u; exact hn (mem_filter.mpr ⟨(mem_inter.mp hx).2,u⟩)
  have sub : cliqueLayer Q 3 F ⊆ (A ∪ B).powersetCard 4 := by
    intro Y hy
    have cy := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    refine mem_powersetCard.mpr ⟨?_,cy⟩
    by_cases ht' : (Y ∩ (A ∩ B)).card < 3
    · exact (common_or_inside cy (two_cliques hi ha hy) (two_cliques hi hb hy) ht').1
    have sty : A ∩ B ⊆ Y := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
    have uy := clique_hits hi hy (mem_inter.mp hx).1
    have le : (Y ∩ (A ∪ B)).card ≤ 4 := (card_le_card inter_subset_left).trans_eq cy
    have u := card_union_add_card_inter (A ∩ B) (Y ∩ X)
    have s : (A ∩ B) ∪ (Y ∩ X) ⊆ Y ∩ (A ∪ B) := union_subset
      (subset_inter sty st) (inter_subset_inter Subset.rfl (bad X hx hl).1)
    have v := card_le_card s
    have r := card_le_card (show (A ∩ B) ∩ (Y ∩ X) ⊆ X ∩ (A ∩ B) by intro z hz; simp only [mem_inter] at hz ⊢; tauto)
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
  have g := card_le_card sub
  rw [card_powersetCard,hw] at g
  norm_num [Nat.choose] at g
  exact ⟨by omega,by omega⟩

theorem seven_counts (hq : Q.card = 7) (hi : PairwiseIntersecting 1 F)
    (hs : ShiftedIn Q F) :
    2*(F ∩ Q.powersetCard 3).card + (cliqueLayer Q 3 F).card ≤ 30 ∧
    (2*(F ∩ Q.powersetCard 3).card + (cliqueLayer Q 3 F).card = 30 →
      StarLayer Q F 3 ∨ TriangleLayer Q F 3) := by
  by_cases h : 1 < (cliqueLayer Q 3 F).card
  · obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp h
    obtain ⟨le,e⟩ := seven_two hq hi hs ha hb hne
    exact ⟨le,fun h => .inr (e h)⟩
  by_cases hf : 15 ≤ (F ∩ Q.powersetCard 3).card
  · obtain ⟨hstar,he⟩ := seven_star hq hi hs hf
    have h' : PairwiseIntersecting 1 (F ∩ Q.powersetCard 3) :=
      fun _ ha _ hb => hi _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1
    have hu := ekr_on inter_subset_right h' (by omega)
    rw [hq] at hu
    norm_num [Nat.choose] at hu
    rw [he,card_empty]
    exact ⟨by omega,fun _ => .inl hstar⟩
  exact ⟨by omega,by omega⟩

theorem seven_local {p : EndpointParameters} (hd : p.d = 4) (hl : p.l = 3)
    (hq : Q.card = p.q) (hi : PairwiseIntersecting 1 F) (hs : ShiftedIn Q F) :
    localScore p Q F ≤ 2*p.l/(p.q : ℚ) ∧
    (localScore p Q F = 2*p.l/(p.q : ℚ) → StarLayer Q F 3 ∨ TriangleLayer Q F 3) := by
  have hq' : p.q = 7 := by rw [EndpointParameters.q,hd,hl]
  have hp : penaltyRanks p = ∅ := by rw [penaltyRanks,hl,hd]; decide
  have e : cliqueLayer Q 3 F ∩ Q.powersetCard 4 = cliqueLayer Q 3 F :=
    inter_eq_left.mpr (filter_subset _ _)
  have h := seven_counts (hq.trans hq') hi hs
  have le : 2*((F ∩ Q.powersetCard 3).card : ℚ)+(cliqueLayer Q 3 F).card ≤ 30 :=
    by exact_mod_cast h.1
  norm_num [localScore,hp,hl,hd,density,e,hq,hq',Nat.choose]
  refine ⟨by linarith,fun he => h.2 ?_⟩
  exact_mod_cast (show 2*((F ∩ Q.powersetCard 3).card : ℚ)+(cliqueLayer Q 3 F).card = 30
    by linarith)

end
end FranklWangUniform.Local
