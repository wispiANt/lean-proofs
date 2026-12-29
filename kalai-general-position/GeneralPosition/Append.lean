module

public import GeneralPosition.Price

@[expose] public section

open Finset
namespace Cascade.Row
noncomputable section
variable {d : ℕ} {X S A P : Finset (Point d)} {x : Point d}
    {R : Row X x S} {p : Point d → ℝ}

theorem Change.start (E : R.Change A) : ∃ p, R.Prices A p ∧ E.Tight p := by
  have hp : 0 < ∑ y ∈ A, E.u y := sum_pos E.pos (card_pos.mp (by rw [E.size]; omega))
  let p := fun _ : Point d => E.M / ∑ y ∈ A, E.u y
  have ht : E.Tight p := by
    unfold Tight p
    rw [← sum_mul,mul_div_cancel₀ _ hp.ne']
  refine ⟨p,⟨E.sub,fun B hb hc => ?_⟩,ht⟩
  have he : B = A := eq_of_subset_of_card_le hb (by rw [E.size,hc.1,R.supp.rank])
  subst B
  exact ⟨E,le_of_eq (Eq.symm ht)⟩

theorem Prices.append (h : R.Prices P p)
    (ha : A ⊆ P) (hc : Input x S A) {y : Point d} (hy : y ∈ X \ S) (hn : y ∉ P) :
    ∃ q, R.Prices (insert y P) q ∧ (∀ z ∈ P, q z = p z) ∧
      ∃ B ⊆ insert y P, y ∈ B ∧ ∃ E : R.Change B, E.Tight q := by
  classical
  let J := ((insert y P).powerset).filter fun B => y ∈ B ∧ Input x S B
  have hd := insert_subset hy h.1
  have hu : UniformRow (project x S) (insert y P) :=
    fun D hD => R.uniform D (hD.trans hd)
  obtain ⟨B,hB,hyB,hcB⟩ := hu.through (ha.trans (subset_insert _ _)) hc y (mem_insert_self ..)
  have hh (B : ↥J) : B.val ⊆ insert y P ∧ y ∈ B.val ∧ Input x S B.val := by
    simpa only [J,mem_filter,mem_powerset] using B.property
  let E := fun B : ↥J => Classical.choice
    (R.change_exists ((hh B).1.trans hd) (hh B).2.2)
  let cost := fun B : ↥J => (E B).M - ∑ z ∈ B.val.erase y, (E B).u z * p z
  let bound := fun B : ↥J => cost B / (E B).u y
  have hj : B ∈ J := mem_filter.mpr ⟨mem_powerset.mpr hB,hyB,hcB⟩
  obtain ⟨K,_,hm⟩ := univ.exists_max_image bound ⟨⟨B,hj⟩,mem_univ _⟩
  let q := Function.update p y (bound K)
  have he (z) (hz : z ∈ P) : q z = p z :=
    Function.update_of_ne (fun h : z = y => hn (h ▸ hz)) _ _
  have hs (D : ↥J) : ∑ z ∈ D.val, (E D).u z * q z =
      bound K * (E D).u y + ∑ z ∈ D.val.erase y, (E D).u z * p z := by
    rw [← add_sum_erase _ _ (hh D).2.1,mul_comm,show q y = _ from Function.update_self ..]
    congr 1
    apply sum_congr rfl
    intro z hz
    rw [he z ((mem_insert.mp ((hh D).1 (mem_erase.mp hz).2)).resolve_left
      (mem_erase.mp hz).1)]
  refine ⟨q,⟨hd,fun D hD hd' => ?_⟩,he,K.val,(hh K).1,(hh K).2.1,E K,?_⟩
  · by_cases hyD : y ∈ D
    · let i : ↥J := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,hyD,hd'⟩⟩
      refine ⟨E i,?_⟩
      change (E i).M ≤ ∑ z ∈ i.val, (E i).u z * q z
      rw [hs]
      exact sub_le_iff_le_add.mp ((div_le_iff₀ ((E i).pos _ hyD)).mp (hm i (mem_univ _)))
    have hsub : D ⊆ P := fun z hz => (mem_insert.mp (hD hz)).resolve_left
      (fun he => hyD (he ▸ hz))
    obtain ⟨F,hF⟩ := h.2 D hsub hd'
    exact ⟨F,hF.trans_eq (sum_congr rfl fun z hz => by rw [he z (hsub hz)])⟩
  unfold Change.Tight
  rw [hs,show cost K / (E K).u y * (E K).u y = cost K from
    div_mul_cancel₀ _ ((E K).pos _ (hh K).2.1).ne']
  exact sub_add_cancel _ _

theorem Change.input (E : R.Change A) : Input x S A :=
  ⟨by rw [R.supp.rank]; exact E.size,E.u,E.pos,E.rel⟩

theorem Change.many (E : R.Change A) (ha : A ⊆ P) (hp : P ⊆ X \ S) :
    ∃ p, R.Prices P p ∧ ∃ I : Finset (Finset (Point d)),
      I.card + rowRank (S : Set (Point d)) = P.card ∧
      ∀ B ∈ I, B ⊆ P ∧ ∃ F : R.Change B, F.Tight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hh : P ⊆ A
    · obtain rfl := Subset.antisymm ha hh
      obtain ⟨p,hp,ht⟩ := E.start
      refine ⟨p,hp,{A},by rw [card_singleton,E.size];omega,fun B hb => ?_⟩
      rw [mem_singleton] at hb; subst B
      exact ⟨Subset.rfl,E,ht⟩
    obtain ⟨y,hy,hn⟩ := not_subset.mp hh
    have ha' : A ⊆ P.erase y := fun z hz =>
      mem_erase.mpr ⟨fun he => hn (he ▸ hz),ha hz⟩
    obtain ⟨p,hp',I,hi,hI⟩ := ih _ (erase_ssubset hy) ha' ((erase_subset y P).trans hp)
    obtain ⟨q,hq,he,B,hB,hyB,F,hF⟩ := hp'.append ha' E.input (hp hy) (notMem_erase _ _)
    rw [insert_erase hy] at hq hB
    have hnB : B ∉ I := fun hb => notMem_erase y P ((hI B hb).1 hyB)
    refine ⟨q,hq,insert B I,?_,fun D hD => ?_⟩
    · rw [card_insert_of_notMem hnB]
      rw [card_erase_of_mem hy] at hi
      have := card_pos.mpr (show P.Nonempty from ⟨y,hy⟩)
      omega
    rcases mem_insert.mp hD with rfl|hh
    · exact ⟨hB,F,hF⟩
    obtain ⟨hd,G,hg⟩ := hI D hh
    exact ⟨hd.trans (erase_subset _ _),G,hg.extend fun z hz => he z (hd hz)⟩

end
end Cascade.Row
