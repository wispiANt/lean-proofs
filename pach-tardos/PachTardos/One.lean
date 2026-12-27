module

public import PachTardos.FairOne

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma Depends.mono (h : Depends I A) (hs : I ⊆ J) : Depends J A := by
  intro X
  exact (h X).trans (by rw [h (X ∩ J),inter_assoc,inter_eq_right.mpr hs])

lemma cut_uses (hs : s < I.card) (h : Depends J (cut I s)) : I ⊆ J := by
  intro i hi
  by_contra hn
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq
    (show s ≤ (I.erase i).card by rw [card_erase_of_mem hi];omega)
  have he' := he.trans (erase_subset _ _)
  have hx : I \ E ∈ cut I s := by
    have hh : I \ (I \ E) = E := by ext j; simp; exact fun e => he' e
    simp [cut,hh,hc]
  have hy := (mem_filter.mp ((h _).mp hx)).2
  have hsub : insert i E ⊆ I \ ((I \ E) ∩ J) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | e
    · simp [hi,hn]
    simp [he' e,e]
  have hh := (card_le_card hsub).trans hy
  rw [card_insert_of_notMem (fun e => notMem_erase _ _ (he e)),hc] at hh
  omega

lemma cut_increasing (I : Finset (Fin n)) (s : ℕ) : LST.Increasing (cut I s) := by
  intro X hx Y hy
  exact mem_filter.mpr ⟨mem_univ _,(card_le_card (sdiff_subset_sdiff Subset.rfl hy)).trans
    (mem_filter.mp hx).2⟩

lemma fair_majority (hp : capped p) (hc : I.card = 1+2*s) (hf : I ⊆ fair p) :
    mass p (cut I s) = 1/2 := by
  have hn : 1 ≤ n := by
    have h : I.card ≤ n := by simpa using I.card_le_univ
    omega
  refine ((fair_eq hp hn).mpr ⟨cut_increasing _ _,?_,(depends_cut I s).mono hf⟩).2
  ext X
  have he : I \ Xᶜ = I ∩ X := by ext; simp
  simp only [LST.mem_dual,cut,mem_filter,mem_univ,true_and,he]
  have := card_sdiff_add_card_inter I X
  omega

lemma fair_first (hp : capped p) : fair p = first n (fair p).card := by
  apply before_first
  intro i hi j hj
  by_contra! h
  exact (mem_sdiff.mp hj).2 (mem_fair.mpr
    (le_antisymm (hp.2 j).2 ((mem_fair.mp hi).ge.trans (hp.1 h))))

lemma G_top (hp : capped p) (hi : top p a) : G p 1 0 = p a := by
  let i : Fin n := ⟨0,by have := a.isLt;omega⟩
  have he : first n (1+2*0) = {i} := by
    ext j
    simp [i,Fin.ext_iff]
  rw [G,H,he,star_mass]
  exact le_antisymm (hi _) (hp.1 (Fin.le_def.mpr (Nat.zero_le _)))

lemma G_le (hp : capped p) (hi : top p a) (hs : 1+2*s ≤ n) : G p 1 s ≤ p a :=
  one_value hp hi (cut_cross (by rw [first_card hs];omega))

lemma winning_one (hp : capped p) (hi : top p a) :
    wins p 1 s ↔ s = 0 ∨ 1+2*s ≤ (fair p).card := by
  have hn : 1 ≤ n := by have := a.isLt;omega
  constructor
  · intro hw
    have he := le_antisymm (G_le hp hi hw.1) ((G_top hp hi).ge.trans (hw.2 0 (by omega)))
    have hc := first_card hw.1
    have h : cross 1 (cut (first n (1+2*s)) s) (cut (first n (1+2*s)) s) :=
      cut_cross (by omega)
    by_cases hf : fair p = ∅
    · have hh := (one_shape hp hi).mp ⟨h,he⟩
      rw [shape,if_pos rfl,if_pos hf] at hh
      obtain ⟨j,_,hj⟩ := hh
      have hu := card_le_card (cut_uses (I := first n (1+2*s)) (s := s) (J := {j})
        (by omega) (by rw [hj];exact depends_cut _ _))
      rw [card_singleton] at hu
      left;omega
    right
    rw [(fair_top hp hi).mp hf] at he
    have hu := ((fair_eq hp hn).mp ⟨h,he⟩).2.2
    exact hc.ge.trans (card_le_card (cut_uses (by omega) hu))
  rintro (rfl | h)
  · exact ⟨by omega,fun _ hr => (G_le hp hi hr).trans (G_top hp hi).ge⟩
  have hn' : (fair p).card ≤ n := by simpa using (fair p).card_le_univ
  have hs : first n (1+2*s) ⊆ fair p := (first_sub h).trans (fair_first hp).ge
  have he := fair_majority hp (first_card (h.trans hn')) hs
  exact ⟨h.trans hn',fun _ hr => (G_le hp hi hr).trans ((hp.2 a).2.trans he.ge)⟩

/-- OneFamily for positive probabilities. -/
theorem oneFamily_proof : OneFamily := by
  intro n p t hp ht hn
  obtain ⟨j,hj⟩ := top_exists hp (ht.trans hn)
  refine ⟨wins_exists p hn,?_,?_⟩
  · intro s hw
    rcases ht.eq_or_lt with h | h
    · subst t
      have he (i) (hi : top p i) : G p 1 s = p i :=
        le_antisymm (G_le hp hi hw.1) ((G_top hp hi).ge.trans (hw.2 0 (by omega)))
      refine ⟨?_,fun X => by rw [he j hj];exact one_shape hp hj,fun _ => he⟩
      rw [he j hj]
      refine ⟨⟨_,star_cross j,star_mass p j⟩,?_⟩
      rintro v ⟨X,hX,rfl⟩
      exact one_value hp hj hX
    exact ⟨(single_many hp h hw).1,(single_many hp h hw).2,by intro;omega⟩
  rintro rfl s
  exact winning_one hp hj
end PT
