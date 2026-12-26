module

public import FranklWangUniform.Tail

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section
variable {n : ℕ} (U : Finset (Fin n)) (j : ℕ)

/-- Change the order of choosing a marked point and a layer member.
The point is omitted in the left-hand representation. -/
theorem marked_sum (f : Finset (Fin n) → Fin n → ℕ) :
    (∑ v ∈ U, ∑ A ∈ (U.erase v).powersetCard j, f (insert v A) v) =
    ∑ Y ∈ U.powersetCard (j+1), ∑ v ∈ Y, f Y v := by
  have h (v) (hv : v ∈ U) :
      (∑ A ∈ (U.erase v).powersetCard j, f (insert v A) v) =
      ∑ Y ∈ (U.powersetCard (j+1)).filter (v ∈ ·), f Y v := by
    refine sum_bij' (fun A _ => insert v A) (fun Y _ => Y.erase v) ?_ ?_ ?_ ?_ (by intros; rfl)
    · intro A ha
      obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
      have hn : v ∉ A := fun h => notMem_erase _ _ (hs h)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (hs.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem hn,he]⟩,mem_insert_self _ _⟩
    · intro Y hy
      obtain ⟨h,hv'⟩ := mem_filter.mp hy
      obtain ⟨hs,he⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hv',he]; simp⟩
    · intro A ha
      exact erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp ha).1 h))
    · intro Y hy
      exact insert_erase (mem_filter.mp hy).2
  rw [sum_congr rfl h]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y hy
  rw [← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hy).1]

private theorem bool_sum {α : Type} (P : α → Prop) [DecidablePred P] (S : Finset α) :
    (∑ x ∈ S, if P x then 1 else 0 : ℕ) = (S.filter P).card := by simp

theorem deletion_count (F : Family n) :
    (∑ Y ∈ U.powersetCard (j+1), (Y.filter fun v => Y.erase v ∈ F).card) =
      (F ∩ U.powersetCard j).card * (U.card-j) := by
  simp_rw [← bool_sum]
  rw [← marked_sum U j (fun Y v => if Y.erase v ∈ F then 1 else 0)]
  have e (v : Fin n) (_ : v ∈ U) :
      (∑ A ∈ (U.erase v).powersetCard j, if (insert v A).erase v ∈ F then 1 else 0) =
      ∑ A ∈ F ∩ U.powersetCard j, if v ∉ A then 1 else 0 := by
    have eq : ((U.erase v).powersetCard j).filter (· ∈ F) =
        (F ∩ U.powersetCard j).filter (v ∉ ·) := by
      ext A
      simp only [mem_filter,mem_inter,mem_powersetCard,subset_erase]
      tauto
    rw [bool_sum (fun A : Finset (Fin n) => v ∉ A),← eq,← bool_sum]
    apply sum_congr rfl
    intro A hA
    rw [erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hA).1 h))]
  rw [sum_congr rfl e,sum_comm]
  refine (sum_congr rfl (g := fun _ => U.card-j) ?_).trans (by simp)
  intro A hA
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_inter.mp hA).2
  rw [bool_sum,← sdiff_eq_filter,card_sdiff_of_subset hs,he]

namespace TailData
variable {p : EndpointParameters} (T : TailData p) (D : Finset (Fin p.n))

theorem mean_count :
    (∑ v ∈ D, (T.legalComplements (D.erase v) ∩ (D.erase v).powersetCard j).card) =
      (T.legalComplements D ∩ D.powersetCard (j+1)).card * (j+1) := by
  let F := T.legalComplements D
  have h (v) (hv : v ∈ D) :
      (T.legalComplements (D.erase v) ∩ (D.erase v).powersetCard j).card =
      ∑ A ∈ (D.erase v).powersetCard j, if insert v A ∈ F then 1 else 0 := by
    rw [bool_sum]
    congr 1
    ext A
    rw [mem_inter,mem_filter,and_comm]
    apply and_congr_right
    intro ha
    have hs := (mem_powersetCard.mp ha).1
    have hd : D \ insert v A = D.erase v \ A := by ext; simp; tauto
    simp only [F,legalComplements,mem_filter,mem_powerset,hd,hs,
      insert_subset hv (hs.trans (erase_subset _ _)),true_and]
  rw [sum_congr rfl h,marked_sum D j (fun Y _ => if Y ∈ F then 1 else 0)]
  have g (Y) (hy : Y ∈ D.powersetCard (j+1)) :
      (∑ _v ∈ Y, if Y ∈ F then 1 else 0) = if Y ∈ F then j+1 else 0 := by
    simp [sum_const,(mem_powersetCard.mp hy).2]
  rw [sum_congr rfl g, ← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul]

theorem mean_density (hj : j < D.card) :
    (∑ v ∈ D, density (D.erase v) j (T.legalComplements (D.erase v))) =
      D.card * density D (j+1) (T.legalComplements D) := by
  have he (v) (hv : v ∈ D) :
      density (D.erase v) j (T.legalComplements (D.erase v)) =
      (T.legalComplements (D.erase v) ∩ (D.erase v).powersetCard j).card /
        ((D.card-1).choose j : ℚ) := by rw [density,card_erase_of_mem hv]
  have c := Nat.add_one_mul_choose_eq (D.card-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.card)] at c
  have h₁ : (0 : ℚ) < (D.card-1).choose j := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ D.card-1)
  have h₂ : (0 : ℚ) < D.card.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  rw [sum_congr rfl he,← sum_div,← Nat.cast_sum,mean_count,density,← mul_div_assoc,
    div_eq_div_iff h₁.ne' h₂.ne']
  exact_mod_cast calc
    _ = (T.legalComplements D ∩ D.powersetCard (j+1)).card * (D.card.choose (j+1) * (j+1)) := by ring
    _ = _ := by rw [← c]; ring

end TailData

/-- A marked point may rescue a single failed deletion, but never two. -/
def rescued (Y : Finset (Fin n)) (F : Family n) :=
  Y.filter fun v => ∀ w ∈ Y.erase v, Y.erase w ∈ F

theorem rescued_bound (Y : Finset (Fin n)) (F : Family n) (hY : Y ∈ U.powersetCard (j+1)) :
    j * (rescued Y F).card ≤ (Y.filter fun v => Y.erase v ∈ F).card +
      (if Y ∈ cliqueLayer U j F then (j-1)*(j+1) else 0) := by
  have hc := (mem_powersetCard.mp hY).2
  split
  next h =>
    have eq : Y.filter (fun v => Y.erase v ∈ F) = Y := filter_true_of_mem (mem_filter.mp h).2
    have le : (rescued Y F).card ≤ Y.card := card_le_card (filter_subset _ _)
    rw [eq,hc]
    calc
      _ ≤ j * (j+1) := Nat.mul_le_mul_left _ (le.trans_eq hc)
      _ ≤ _ := by cases j <;> simp; ring_nf; omega
  next hn =>
    obtain ⟨v,hv,hbad⟩ : ∃ v ∈ Y, Y.erase v ∉ F := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hY,h⟩)
    have hs : rescued Y F ⊆ {v} := by
      intro w hw
      rw [mem_singleton]
      by_contra h
      exact hbad ((mem_filter.mp hw).2 v (mem_erase.mpr ⟨Ne.symm h,hv⟩))
    by_cases he : rescued Y F = ∅
    · simp [he]
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr he
    have hsub : Y.erase w ⊆ Y.filter fun v => Y.erase v ∈ F := by
      intro a ha
      exact mem_filter.mpr ⟨mem_of_mem_erase ha,(mem_filter.mp hw).2 a ha⟩
    have l := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mp hw).1,hc,Nat.add_sub_cancel] at l
    have one := card_le_card hs
    rw [card_singleton] at one
    exact (Nat.mul_le_mul_left j one).trans (by simpa using l)

namespace TailData
variable {p : EndpointParameters} (T : TailData p) (D : Finset (Fin p.n))

theorem clique_count :
    (∑ v ∈ D, (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v))).card) =
      ∑ Y ∈ D.powersetCard (j+1+1), (rescued Y (T.legalComplements D)).card := by
  let f (Y : Finset (Fin p.n)) (v : Fin p.n) : ℕ :=
    if ∀ w ∈ Y.erase v, Y.erase w ∈ T.legalComplements D then 1 else 0
  have e (v) (hv : v ∈ D) :
      (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v))).card =
      ∑ A ∈ (D.erase v).powersetCard (j+1), f (insert v A) v := by
    unfold f
    rw [bool_sum]
    congr 1
    ext A
    rw [cliqueLayer,mem_filter,mem_filter]
    apply and_congr_right
    intro ha
    have hs := (mem_powersetCard.mp ha).1
    have hn : v ∉ A := fun h => notMem_erase _ _ (hs h)
    rw [erase_insert hn]
    apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    have hsub := (erase_subset w A).trans hs
    have hsub' : (insert v A).erase w ⊆ D :=
      (erase_subset _ _).trans (insert_subset hv (hs.trans (erase_subset _ _)))
    have hdiff : D \ (insert v A).erase w = D.erase v \ A.erase w := by
      have ne : v ≠ w := fun h => hn (h ▸ hw)
      ext x
      simp only [mem_sdiff,mem_insert,mem_erase]
      grind
    simp only [legalComplements,mem_filter,mem_powerset,hsub,hsub',hdiff,true_and]
  rw [sum_congr rfl e,marked_sum D (j+1) f]
  simp only [f,rescued,bool_sum]

theorem clique_count_le :
    (j+1) * (∑ v ∈ D, (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v))).card) ≤
      (T.legalComplements D ∩ D.powersetCard (j+1)).card * (D.card-(j+1)) +
      (cliqueLayer D (j+1) (T.legalComplements D)).card * (j*(j+1+1)) := by
  rw [T.clique_count, mul_sum, ← deletion_count]
  have e : (D.powersetCard (j+1+1)).filter (· ∈ cliqueLayer D (j+1) (T.legalComplements D)) =
      cliqueLayer D (j+1) (T.legalComplements D) := by
    rw [filter_mem_eq_inter]; exact inter_eq_right.mpr (filter_subset _ _)
  have h := sum_le_sum (s := D.powersetCard (j+1+1))
    (fun Y hy => rescued_bound D (j+1) Y (T.legalComplements D) hy)
  rwa [sum_add_distrib,← sum_filter,e,sum_const,smul_eq_mul,Nat.add_sub_cancel] at h


theorem mean_clique_le (hj : j+1 < D.card) :
    ((j : ℚ)+1) * (∑ v ∈ D, density (D.erase v) (j+1)
        (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v)))) ≤
      D.card * (density D (j+1) (T.legalComplements D) +
        j * density D (j+1+1) (cliqueLayer D (j+1) (T.legalComplements D))) := by
  let F := T.legalComplements D
  let C := cliqueLayer D (j+1) F
  let K := (D.card-1).choose (j+1)
  have hk : (0 : ℚ) < K := by
    exact_mod_cast Nat.choose_pos (by omega : j+1 ≤ D.card-1)
  have h₁ : (0 : ℚ) < D.card.choose (j+1) := by exact_mod_cast Nat.choose_pos hj.le
  have h₂ : (0 : ℚ) < D.card.choose (j+1+1) := by exact_mod_cast Nat.choose_pos hj
  have c := Nat.add_one_mul_choose_eq (D.card-1) (j+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.card)] at c
  have e : (D.card : ℚ) * K = D.card.choose (j+1+1) * (↑(j+1+1 : ℕ) : ℚ) := by
    exact_mod_cast c
  have e' : (D.card : ℚ) * K = D.card.choose (j+1) * (↑(D.card-(j+1) : ℕ) : ℚ) := by
    rw [e]
    exact_mod_cast Nat.choose_succ_right_eq _ _
  have a (v) (hv : v ∈ D) :
      density (D.erase v) (j+1) (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v))) =
      (cliqueLayer (D.erase v) j (T.legalComplements (D.erase v))).card / (K : ℚ) := by
    rw [density,card_erase_of_mem hv,inter_eq_left.mpr]
    exact filter_subset _ _
  rw [sum_congr rfl a,← sum_div,← Nat.cast_sum,← mul_div_assoc,div_le_iff₀ hk,
      mul_right_comm,mul_add]
  have s : (D.card : ℚ) * K * density D (j+1) F =
      (F ∩ D.powersetCard (j+1)).card * (↑(D.card-(j+1) : ℕ) : ℚ) := by
    rw [e',density]
    field_simp
  have t : (D.card : ℚ) * K * (j * density D (j+1+1) C) =
      C.card * ((j : ℚ) * (↑(j+1+1 : ℕ) : ℚ)) := by
    rw [e,density,inter_eq_left.mpr (show C ⊆ D.powersetCard (j+1+1) from filter_subset _ _)]
    field_simp
  rw [s,t]
  exact_mod_cast T.clique_count_le j D

end TailData
end
end FranklWangUniform
