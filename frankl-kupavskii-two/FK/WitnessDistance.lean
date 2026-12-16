module

public import FK.Basic

@[expose] public section

open Finset
namespace FK

variable {n k d : ℕ} {S : Finset (Fin n)} {G : Finset (Finset (Fin n))}

/-- A dependence among the incidence vectors at level d also vanishes on
lower levels. Each extension by one point counts each containing set k-j times. -/
private theorem lower_incidence (hu : G ⊆ S.powersetCard k) (hd : d ≤ k)
    (c : G → ℚ) (top : ∀ T ∈ S.powersetCard d, (∑ Y : G, if T ⊆ Y.val then c Y else 0) = 0)
    {j : ℕ} (hj : j ≤ d) :
    ∀ T ∈ S.powersetCard j, (∑ Y : G, if T ⊆ Y.val then c Y else 0) = 0 := by
  induction hj using Nat.decreasingInduction with
  | self => exact top
  | of_succ j lt ih =>
    intro T ht
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    have eq : (∑ a ∈ S \ T, ∑ Y : G, if insert a T ⊆ Y.val then c Y else 0) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain ⟨as',at'⟩ := mem_sdiff.mp ha
      exact ih _ (mem_powersetCard.mpr ⟨insert_subset as' ts,by rw [card_insert_of_notMem at',tc]⟩)
    rw [sum_comm] at eq
    have pos : (0 : ℚ) < ↑(k-j) := by exact_mod_cast (show 0 < k-j by omega)
    apply (mul_eq_zero.mp (show (↑(k-j) : ℚ) * _ = 0 from ?_)).resolve_left pos.ne'
    refine Eq.trans ?_ eq
    rw [mul_sum]
    apply sum_congr rfl
    intro Y _
    obtain ⟨ys,yc⟩ := mem_powersetCard.mp (hu Y.property)
    by_cases ty : T ⊆ Y.val
    · have e : (S \ T).filter (fun a => a ∈ Y.val) = Y.val \ T := by
        ext a
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ys h.1,h.2⟩,h.1⟩⟩
      simp only [insert_subset_iff,ty,and_true,ite_true]
      rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_sdiff_of_subset ty,yc,tc]
    · simp [insert_subset_iff,ty]

private theorem isolate_incidence (hu : G ⊆ S.powersetCard k) (X Y : G) :
    (∑ T ∈ (S \ X.val).powerset, if T ⊆ Y.val then (-1 : ℚ)^T.card else 0) =
      if Y = X then 1 else 0 := by
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp (hu Y.property)
  have e : (S \ X.val).powerset.filter (fun T => T ⊆ Y.val) = (Y.val \ X.val).powerset := by
    ext T
    simp only [mem_filter,mem_powerset,subset_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ys,h.2⟩,h.1⟩⟩
  have iden : Y.val \ X.val = ∅ ↔ Y = X := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by
      rw [yc,(mem_powersetCard.mp (hu X.property)).2])),by rintro rfl; exact Subset.refl _⟩
  rw [← sum_filter,e]
  simp only [← iden]
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := Y.val \ X.val))

/-- A family larger than the (d-1)-st layer contains two members at distance
at least d. Otherwise inclusion-exclusion isolates each incidence vector. -/
theorem witness_distance (hu : G ⊆ S.powersetCard k) (hp : 1 ≤ d) (hd : d ≤ k)
    (ht : S.card.choose (d-1) < G.card) :
    ∃ X ∈ G, ∃ Y ∈ G, d ≤ (Y \ X).card := by
  by_contra! close
  let v : G → ↥(S.powersetCard (d-1)) → ℚ :=
    fun Y T => if T.val ⊆ Y.val then 1 else 0
  have li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc X
    have top : ∀ T ∈ S.powersetCard (d-1), (∑ Y : G, if T ⊆ Y.val then c Y else 0) = 0 := by
      intro T ht'
      have h := congrFun hc ⟨T,ht'⟩
      simpa [Finset.sum_apply,v,mul_ite] using h
    have allT : ∀ T ∈ (S \ X.val).powerset,
        (∑ Y : G, if T ⊆ Y.val then c Y else 0) = 0 := by
      intro T ht'
      obtain ⟨ts,tx⟩ := subset_sdiff.mp (mem_powerset.mp ht')
      by_cases small : T.card ≤ d-1
      · exact lower_incidence hu (by omega) c top small T (mem_powersetCard.mpr ⟨ts,rfl⟩)
      apply sum_eq_zero
      intro Y _
      apply ite_eq_right
      intro ty
      have := card_le_card (subset_sdiff.mpr ⟨ty,tx⟩)
      have := close X X.property Y Y.property
      omega
    have z : (∑ T ∈ (S \ X.val).powerset,
        (-1 : ℚ)^T.card * ∑ Y : G, if T ⊆ Y.val then c Y else 0) = 0 :=
      sum_eq_zero fun T ht' => by rw [allT T ht',mul_zero]
    simp_rw [mul_sum] at z
    rw [sum_comm] at z
    have e (Y : G) : (∑ T ∈ (S \ X.val).powerset,
        (-1 : ℚ)^T.card * (if T ⊆ Y.val then c Y else 0)) =
        (if Y = X then 1 else 0) * c Y := by
      rw [← isolate_incidence hu X Y,sum_mul]
      simp [mul_ite,ite_mul]
    simp_rw [e] at z
    simpa [ite_mul] using z
  have b := li.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,card_powersetCard] at b
  omega

end FK
