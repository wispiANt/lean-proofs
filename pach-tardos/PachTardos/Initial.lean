module

public import PachTardos.Extend

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C T I E F : Finset α}
  {A D : Finset (Finset α)} {w : α → ℝ} {r : ℕ}

lemma augment (hw : ∀ i ∈ I, 1 ≤ w i) (ha : A ⊆ I.powerset)
    (hd : D ⊆ I.powerset) (ho : Rank.best w I r A D) (ht : admissible r A D)
    (hp : 0 < weight w D) (he : E ⊆ I) (hh : ∀ F ∈ D, (E ∪ F).card ≤ r) :
    E ∈ A := by
  by_contra hn
  have ht' : admissible r (insert E A) D := by
    intro X hx Y hy
    rcases mem_insert.mp hx with rfl | h
    · exact hh Y hy
    · exact ht X h Y hy
  have h := le_of_mul_le_mul_right
    (ho _ _ (insert_subset (mem_powerset.mpr he) ha) hd ht') hp
  unfold weight at h
  rw [sum_insert hn] at h
  linarith only [h,wt_pos hw he]

lemma downward (hw : ∀ i ∈ I, 1 ≤ w i) (ha : A ⊆ I.powerset)
    (hd : D ⊆ I.powerset) (ho : Rank.best w I r A D) (ht : admissible r A D)
    (hp : 0 < weight w D) : downset A := by
  intro E he F hf
  apply augment hw ha hd ho ht hp (hf.trans (mem_powerset.mp (ha he)))
  intro G hg
  exact (card_le_card (union_subset_union hf (Subset.refl G))).trans (ht E he G hg)

lemma mutual_maximal (hw : ∀ i ∈ C ∪ T, 1 ≤ w i) (ha : A ⊆ (C ∪ T).powerset)
    (hd : D ⊆ (C ∪ T).powerset) (ho : Rank.best w (C ∪ T) r A D) (ht : admissible r A D)
    (hp : 0 < weight w A) (hq : 0 < weight w D)
    {K : ℤ} (hr : (r:ℤ) = K + T.card) : maximal C T K A D := by
  intro X Y hx hy hu hax hdy
  have h := (admissible_iff hr).mpr hu
  have ht' : admissible r D A := fun E he F hf => by rw [union_comm]; exact ht F hf E he
  exact ⟨Subset.antisymm hax fun E he => augment hw ha hd ho ht hq (mem_powerset.mp (hx he))
    (fun F hf => h _ he _ (hdy hf)),
    Subset.antisymm hdy fun E he => augment hw hd ha (RankBest_symm ho) ht' hp
      (mem_powerset.mp (hy he)) (fun F hf => by rw [union_comm];exact h _ (hax hf) _ he)⟩

lemma initial_count (h : Disjoint C T) (ha : A ⊆ (C ∪ T).powerset)
    (hd : D ⊆ (C ∪ T).powerset) (hm : moves C T A)
    (ht : admissible T.card A D) (he : E ∈ A) (hf : F ∈ D) :
    (C ∩ E).card + (C ∩ F).card ≤ ((T \ E) \ (T ∩ F)).card := by
  suffices aux : ∀ n : ℕ, ∀ E ∈ A, (C ∩ E).card ≤ n →
      (C ∩ E).card + (C ∩ F).card ≤ ((T \ E) \ (T ∩ F)).card from
    aux _ E he le_rfl
  intro n
  induction n with
  | zero =>
    intro E he hn
    have hu := union_count h (mem_powerset.mp (ha he)) (mem_powerset.mp (hd hf))
    simp only [left,right] at hu
    have hle := card_le_card (show C ∩ F ⊆ (C ∩ E) ∪ (C ∩ F) from subset_union_right)
    have := ht E he F hf
    omega
  | succ n ih =>
    intro E he hn
    have hu := union_count h (mem_powerset.mp (ha he)) (mem_powerset.mp (hd hf))
    simp only [left,right] at hu
    have hle := ht E he F hf
    by_cases hc : (C ∩ E).card = 0
    · have := card_le_card (show C ∩ F ⊆ (C ∩ E) ∪ (C ∩ F) from subset_union_right)
      omega
    have hsub := card_le_card (show C ∩ E ⊆ (C ∩ E) ∪ (C ∩ F) from subset_union_left)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C ∩ E).card by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((T \ E) \ (T ∩ F)).card by omega)
    have hxe := (mem_sdiff.mp hx).1
    have hi' : i ∉ T := fun hh => disjoint_left.mp h (mem_inter.mp hi).1 hh
    have hx' : x ∉ C := fun hh => disjoint_left.mp h hh (mem_sdiff.mp hxe).1
    have he' := hm E he i hi x hxe
    have hh : C ∩ insert x (E.erase i) = (C ∩ E).erase i := by
      ext z
      by_cases hz : z = x <;> simp [hz,hx',and_left_comm]
    have hh' : (T \ insert x (E.erase i)) \ (T ∩ F) = ((T \ E) \ (T ∩ F)).erase x := by
      ext z
      by_cases hz : z = i
      · simp [hz,hi']
      · simp [hz,and_left_comm,and_assoc]
    have hy := ih _ he' (by rw [hh,card_erase_of_mem hi];omega)
    rw [hh,hh',card_erase_of_mem hi,card_erase_of_mem hx] at hy
    omega

lemma initial_symmetric (h : Disjoint C T) (hw : ∀ i ∈ C ∪ T, 1 ≤ w i)
    (ha : A ⊆ (C ∪ T).powerset) (hd : D ⊆ (C ∪ T).powerset)
    (hm : moves C T A) (ht : admissible T.card A D)
    (ho : Rank.best w (C ∪ T) T.card A D) (hq : 0 < weight w D) :
    symmetric C T A := by
  intro E he X hx hh
  apply augment hw ha hd ho ht hq hx
  intro F hf
  have hu := union_count h hx (mem_powerset.mp (hd hf))
  rw [hh] at hu
  have hc := initial_count h ha hd hm ht he hf
  have hle := card_union_le (C ∩ X) (C ∩ F)
  have eq := congrArg Prod.snd hh
  simp only [left,right] at hu eq
  omega
end PT.Height
