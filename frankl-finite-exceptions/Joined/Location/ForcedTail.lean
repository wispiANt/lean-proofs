module

public import Joined.Location.RegressionOrder

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Conditioning a uniform slice on including x is uniform on the
remaining labels, with x adjoined deterministically. -/
theorem inclusion_conditioned_slice {α : Type*} [DecidableEq α] (M : Finset α) (k : ℕ)
    (hk : 0 < k) (hkM : k ≤ M.card) (x : α) (hx : x ∈ M) (g : Finset α → ℝ) :
    smean M k (fun X => if x ∈ X then g X else 0)/((k:ℝ)/M.card) =
      smean (M.erase x) (k-1) (fun X => g (insert x X)) := by
  have hKN : (0:ℝ) < k := by exact_mod_cast hk
  have hM : (0:ℝ) < M.card := by exact_mod_cast M.card_pos.mpr ⟨x,hx⟩
  have hcar : ((M.powersetCard k).filter (fun X => x ∈ X)).card =
      (M.erase x).card.choose (k-1) := by
    have h := card_filter_powersetCard_subset ({x}:Finset α) M k
      (singleton_subset_iff.mpr hx) (by simpa using Nat.succ_le_of_lt hk)
    simp_rw [singleton_subset_iff,card_singleton] at h
    rwa [card_erase_of_mem hx]
  have hSum :
      (∑ X ∈ (M.powersetCard k).filter (fun X => x ∈ X), g X) =
        ∑ X ∈ (M.erase x).powersetCard (k-1), g (insert x X) := by
    symm
    apply sum_bij (fun X _ => insert x X)
    · intro X hX
      obtain ⟨hXM,hXk⟩ := mem_powersetCard.mp hX
      have hxX : x ∉ X := fun h => (mem_erase.mp (hXM h)).1 rfl
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hx (hXM.trans (erase_subset _ _)),by rw [card_insert_of_notMem hxX,hXk]; omega⟩,
        mem_insert_self _ _⟩
    · intro X hX Y hY hEq
      have hxX : x ∉ X := fun he => (mem_erase.mp ((mem_powersetCard.mp hX).1 he)).1 rfl
      have hxY : x ∉ Y := fun he => (mem_erase.mp ((mem_powersetCard.mp hY).1 he)).1 rfl
      simpa only [erase_insert hxX,erase_insert hxY] using congrArg (fun S : Finset α => S.erase x) hEq
    · intro Y hY
      obtain ⟨hYM,hxY⟩ := mem_filter.mp hY
      obtain ⟨hYsub,hYk⟩ := mem_powersetCard.mp hYM
      exact ⟨Y.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ hYsub,
        by rw [card_erase_of_mem hxY,hYk]⟩,insert_erase hxY⟩
    · intros
      rfl
  have hchoose : (k:ℝ)*M.card.choose k = (M.card:ℝ)*(M.erase x).card.choose (k-1) := by
    have h := Nat.add_one_mul_choose_eq (M.card-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M.card),Nat.sub_add_cancel hk] at h
    rw [
      card_erase_of_mem hx]
    exact_mod_cast (Nat.mul_comm k _).trans h.symm
  have hC : (0:ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hkM
  have hC' : (0:ℝ) < (M.erase x).card.choose (k-1) := by
    exact_mod_cast Nat.choose_pos (by rw [card_erase_of_mem hx]; omega : k-1 ≤ (M.erase x).card)
  rw [smean_eq,smean_eq,← sum_filter,hSum]
  field_simp
  linear_combination -hchoose*(∑ X ∈ powersetCard (k - 1) (M.erase x), g (insert x X))

theorem largest_label_forced_mean {L d : ℕ} (M : Row L) (g : Test L)
    (hg : ShiftedTest (d := d) g) (hd : 0 < d) (hdM : d < M.card)
    (x : Fin L) (hx : x ∈ M) (hmax : ∀ i ∈ M, i ≤ x) :
    smean M d g ≤ smean (M.erase x) (d-1) (fun X => g (insert x X)) := by
  rw [← inclusion_conditioned_slice M d hd hdM.le x hx]
  exact largest_label_conditioning M g hg hd hdM x hx hmax

/-- Forcing any number of the largest available labels improves the
uniform mean while preserving the rank. -/
theorem largest_labels_forced_mean {L : ℕ} (Q M : Row L) (k : ℕ) (g : Test L)
    (hQ : Q ⊆ M) (hkQ : Q.card ≤ k) (hkM : k ≤ M.card)
    (hTop : ∀ q ∈ Q, ∀ x ∈ M \ Q, x ≤ q)
    (hg : ∀ X ⊆ M, X.card = k → ∀ x ∈ X, ∀ y ∈ M, y ∉ X → x < y →
      g X ≤ g (rightShift X x y)) :
    smean M k g ≤ smean (M \ Q) (k-Q.card) (fun X => g (X ∪ Q)) := by
  classical
  induction Q using Finset.strongInduction generalizing M k g with
  | H Q ih =>
    by_cases hQE : Q = ∅
    · subst Q
      simp
    by_cases hFull : k = M.card
    · have hc : k-Q.card = (M \ Q).card := by rw [card_sdiff_of_subset hQ,hFull]
      rw [hc,hFull,smean_eq,smean_eq,powersetCard_self,powersetCard_self,Nat.choose_self,
        Nat.choose_self,Nat.cast_one,sum_singleton,sum_singleton,div_one,div_one,sdiff_union_of_subset hQ]
    let q := Q.max' (nonempty_iff_ne_empty.mpr hQE)
    have hq : q ∈ Q := max'_mem _ _
    have hqM := hQ hq
    have hMax (z : Fin L) (hz : z ∈ M) : z ≤ q := by
      by_cases h : z ∈ Q
      · exact le_max' _ _ h
      · exact hTop q hq z (mem_sdiff.mpr ⟨hz,h⟩)
    have hk₀ : 0 < k := (card_pos.mpr ⟨q,hq⟩).trans_le hkQ
    have hk₁ : k < M.card := lt_of_le_of_ne hkM hFull
    have hStart := largest_label_conditioning_on M g hg hk₀ hk₁ q hqM hMax
    rw [inclusion_conditioned_slice M k hk₀ hkM q hqM g] at hStart
    have hCardQ : (Q.erase q).card = Q.card-1 := card_erase_of_mem hq
    have hCardM : (M.erase q).card = M.card-1 := card_erase_of_mem hqM
    have hDiff : M.erase q \ Q.erase q = M \ Q := by
      ext z
      simp only [mem_sdiff,mem_erase]
      constructor
      · rintro ⟨⟨hn,hz⟩,hN⟩
        exact ⟨hz,fun hh => hN ⟨hn,hh⟩⟩
      · rintro ⟨hz,hN⟩
        exact ⟨⟨fun he => hN (he ▸ hq),hz⟩,fun h => hN h.2⟩
    let g' (X : Row L) := g (insert q X)
    have hg' : ∀ X ⊆ M.erase q, X.card = k-1 → ∀ x ∈ X, ∀ y ∈ M.erase q,
        y ∉ X → x < y → g' X ≤ g' (rightShift X x y) := by
      intro X hXM hXd x hx y hy hny hxy
      have hXq : q ∉ X := fun h => (mem_erase.mp (hXM h)).1 rfl
      have hxq : x ≠ q := fun e => hXq (e ▸ hx)
      have hyq := (mem_erase.mp hy).1
      have hX : (insert q X).card = k := by rw [card_insert_of_notMem hXq,hXd]; omega
      have h := hg (insert q X) (insert_subset hqM (hXM.trans (erase_subset _ _))) hX
        x (mem_insert_of_mem hx) y (mem_erase.mp hy).2
        (fun h => (mem_insert.mp h).elim hyq hny) hxy
      unfold g'
      have he : rightShift (insert q X) x y = insert q (rightShift X x y) := by
        unfold rightShift
        rw [erase_insert_of_ne hxq.symm,insert_comm]
      rwa [he] at h
    have hStep := ih (Q.erase q) (erase_ssubset hq) (M.erase q) (k-1) g'
      (erase_subset_erase _ hQ) (by rw [hCardQ]; omega) (by rw [hCardM]; omega)
      (fun z hz x hx => hTop z (mem_erase.mp hz).2 x (hDiff ▸ hx)) hg'
    have hQpos : 0 < Q.card := card_pos.mpr ⟨q,hq⟩
    rw [hDiff,hCardQ,show k-1-(Q.card-1) = k-Q.card by omega] at hStep
    refine hStart.trans (hStep.trans_eq ?_)
    apply smean_congr
    intro X _ _
    dsimp [g']
    rw [union_comm X,← insert_union,insert_erase hq,union_comm]


end Window.Location
