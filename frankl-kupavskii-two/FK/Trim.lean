module

public import FK.Bound
public import FK.MixedCount

@[expose] public section

open Finset UniformEMC EMC EMC.Marked
namespace FK

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

theorem coordCap_bound (hk : 7 ≤ k) (hn : n = 3*k+1)
    (havg : avg (layer k univ) (ind F) = density k) (i : Fin n) :
    coeff k (ind F) i ≤ coordCap k := by
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro e
    have q := congrArg Fin.val e
    unfold j at q
    split at q <;> simp only at q <;> omega
  refine (Mixed.coord_cap hn (by omega) hij havg).trans (sub_le_self _ ?_)
  unfold avg
  refine div_nonneg (sum_nonneg fun X _ => ?_) (by positivity)
  unfold miss ind
  split <;> norm_num

private theorem small_block (hk : 7 ≤ k) (hn : n = 3*k+1) :
    (k+2).choose k ≤ hmSize n k := by
  have h₁ : (k+2).choose k ≤ (n-1).choose (k-1) := calc
    _ ≤ (2*(k-1)).choose k := Nat.choose_le_choose _ (by omega)
    _ ≤ (2*(k-1)).choose (2*(k-1)/2) := Nat.choose_le_middle _ _
    _ ≤ _ := by rw [show 2*(k-1)/2=k-1 by omega]; exact Nat.choose_le_choose _ (by omega)
  have h₂ := Nat.choose_le_choose (k-1) (show n-2-k ≤ n-2 by omega)
  have p (m : ℕ) (hm : 1 ≤ m) : m.choose k = (m-1).choose (k-1) + (m-1).choose k := by
    simpa only [Nat.sub_add_cancel hm,Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      Nat.choose_succ_succ' (m-1) (k-1)
  have q := p (n-1) (by omega)
  rw [show n-1-1=n-2 by omega] at q
  unfold hmSize
  rw [p n (by omega)]
  omega

private theorem first_witness (hk : 7 ≤ k) (hn : n = 3*k+1)
    (hu : ∀ X ∈ F, X.card = k) (hs : Shifted F)
    (hw : ∃ X ∈ F, Disjoint X (block n 2)) :
    ∃ X ∈ F, Disjoint X (block n 2) ∧ X ⊆ block n (k+2) := by
  let W := F.filter fun X => Disjoint X (block n 2)
  obtain ⟨Y,hy,dy⟩ := hw
  obtain ⟨X,hx,min⟩ := exists_min_image W (fun A => ∑ i ∈ A, (i : ℕ))
    ⟨Y,mem_filter.mpr ⟨hy,dy⟩⟩
  obtain ⟨xf,dx⟩ := mem_filter.mp hx
  refine ⟨X,xf,dx,?_⟩
  by_contra bad
  obtain ⟨j,hj,bj⟩ := not_subset.mp bad
  let T := block n (k+2) \ block n 2
  have ct : T.card = k := by
    unfold T
    rw [card_sdiff_of_subset,card_block (by omega),card_block (by omega)]
    · omega
    · intro x hx
      simp [block] at hx ⊢
      omega
  have ns : ¬ T ⊆ X := by
    intro t
    have e : T = X := eq_of_subset_of_card_le t (by rw [ct,hu _ xf])
    exact bj (mem_sdiff.mp (e.symm ▸ hj : j ∈ T)).1
  obtain ⟨i,it,hi⟩ := not_subset.mp ns
  obtain ⟨ib,ni⟩ := mem_sdiff.mp it
  have hij : i < j := by
    simp [block] at ib bj
    exact Fin.lt_def.mpr (by omega)
  have m : insert i (X.erase j) ∈ W := mem_filter.mpr ⟨hs X xf i j hij hj hi,
    disjoint_insert_left.mpr ⟨ni,dx.mono_left (erase_subset _ _)⟩⟩
  have lt := sum_shiftSet_lt hij hj hi
  rw [shiftSet,ite_eq_left ⟨hj,hi⟩] at lt
  exact (min _ m).not_gt lt

/-- Trim a shifted counterexample while protecting all members in the first
`k+2` points. Only sets outside that block compete for deletion. -/
theorem trim (hk : 7 ≤ k) (hn : n = 3*k+1) (hu : ∀ X ∈ F, X.card = k)
    (hs : Shifted F) (hw : ∃ X ∈ F, Disjoint X (block n 2)) (hf : hmSize n k < F.card) :
    ∃ G ⊆ F, Shifted G ∧ G.card = hmSize n k + 1 ∧ ∃ X ∈ G, Disjoint X (block n 2) := by
  induction eq : F.card using Nat.strong_induction_on generalizing F with
  | h m ih =>
    by_cases stop : F.card = hmSize n k + 1
    · exact ⟨F,Subset.rfl,hs,stop,hw⟩
    let P := F.filter fun X => ¬ X ⊆ block n (k+2)
    have ne : P.Nonempty := by
      by_contra empty
      have sub : F ⊆ (block n (k+2)).powersetCard k := by
        intro X hx
        exact mem_powersetCard.mpr ⟨by_contra fun b => empty ⟨X,mem_filter.mpr ⟨hx,b⟩⟩,hu X hx⟩
      have q := card_le_card sub
      rw [card_powersetCard,card_block (by omega)] at q
      exact hf.not_ge (q.trans (small_block hk hn))
    obtain ⟨A,ha,hmax⟩ := exists_max_image P (fun X => ∑ x ∈ X, (x : ℕ)) ne
    obtain ⟨af,ap⟩ := mem_filter.mp ha
    have se : Shifted (F.erase A) := by
      intro X hx i j hij hj hi
      have xf := (mem_erase.mp hx).2
      refine mem_erase.mpr ⟨?_,hs X xf i j hij hj hi⟩
      intro e
      have xp : X ∈ P := by
        refine mem_filter.mpr ⟨xf,fun t => ap ?_⟩
        rw [← e]
        refine insert_subset ?_ ((erase_subset _ _).trans t)
        have := t hj
        simp [block] at this ⊢
        omega
      have lt := sum_shiftSet_lt hij hj hi
      rw [shiftSet,ite_eq_left ⟨hj,hi⟩,e] at lt
      exact (hmax X xp).not_gt lt
    obtain ⟨X,xf,dx,xp⟩ := first_witness hk hn hu hs hw
    have xe : X ∈ F.erase A := mem_erase.mpr ⟨fun e => ap (e ▸ xp),xf⟩
    have ca := card_erase_of_mem af
    obtain ⟨G,sub,g⟩ := ih _ (by omega : (F.erase A).card < m)
      (fun Y hy => hu Y (mem_of_mem_erase hy)) se ⟨X,xe,dx⟩ (by omega) rfl
    exact ⟨G,sub.trans (erase_subset _ _),g⟩

end FK
