module

public import Joined.ChainStepWitness
public import Joined.Last.LevelsD
public import Joined.SliceOrbits

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem ordered_prefix_map_labels {n : ℕ} (e σ : Equiv.Perm (Fin n)) (k : ℕ) :
    orderedPrefix (e.trans σ) k = (orderedPrefix e k).map σ.toEmbedding := by
  ext x
  simp only [orderedPrefix_mem,mem_map_equiv,Equiv.symm_trans_apply]

private theorem ordered_prefix_subset {n : ℕ} (e : Equiv.Perm (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    orderedPrefix e k ⊆ orderedPrefix e l := by
  intro x hx
  simp only [orderedPrefix_mem] at hx ⊢
  exact hx.trans_le hkl

private theorem ordered_prefix_card_at {n : ℕ} (e : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (orderedPrefix e k).card = k := by
  change (univ.filter fun x => (e.symm x).val < k).card = _
  exact prefix_permutation_card e hk

/-- Equal-size supersets of the observed labels can be interchanged by
a relabelling that leaves every observed label fixed individually. -/
theorem perm_fix_subset_map_of_card {n : ℕ} (A B C : Row n)
    (hAB : A ⊆ B) (hAC : A ⊆ C) (hBC : B.card = C.card) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x ∈ A, σ x = x) ∧ B.map σ.toEmbedding = C := by
  have hInter : (A ∩ B).card = (A ∩ C).card := by
    rw [inter_eq_left.mpr hAB,inter_eq_left.mpr hAC]
  obtain ⟨e,heA,heB⟩ := WindowSlices.slice_pair_orbit rfl hBC hInter
  have hit (x : Fin n) : e x ∈ A ↔ x ∈ A := by
    nth_rewrite 1 [← heA]
    simp only [mem_map_equiv,Equiv.symm_apply_apply]
  have hit' (x : Fin n) : e.symm x ∈ A ↔ x ∈ A := by
    rw [← hit (e.symm x),Equiv.apply_symm_apply]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x => if x ∈ A then x else e x
      invFun := fun x => if x ∈ A then x else e.symm x
      left_inv := fun x => by by_cases h : x ∈ A <;> simp [h,hit]
      right_inv := fun x => by by_cases h : x ∈ A <;> simp [h,hit'] }
  refine ⟨σ,fun x hx => by simp [σ,hx],?_⟩
  ext x
  rw [mem_map_equiv,← heB,mem_map_equiv]
  by_cases hx : x ∈ A
  · have hxB := hAB hx
    have hxE := hAB ((hit' x).mpr hx)
    simp [σ,hx,hxB,hxE]
  · simp [σ,hx]

/-- The history records precisely the labels seen, in their original
positions. At later times this history retains all earlier observations. -/
def finiteOrderHistory {n : ℕ} (k : ℕ) (e : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun x => if x.val < k then some (e x) else none

theorem finite_order_history_nested {n : ℕ} {k l : ℕ} (hkl : k ≤ l)
    {p q : Equiv.Perm (Fin n)} (h : finiteOrderHistory l p = finiteOrderHistory l q) :
    finiteOrderHistory k p = finiteOrderHistory k q := by
  funext x
  by_cases hk : x.val < k
  · have hl := hk.trans_le hkl
    simpa only [finiteOrderHistory,if_pos hl,if_pos hk] using congrFun h x
  · simp [finiteOrderHistory,hk]

theorem prefix_eq_of_history_eq {n : ℕ} {k : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : finiteOrderHistory k p = finiteOrderHistory k q) :
    orderedPrefix p k = orderedPrefix q k := by
  have hEq (x : Fin n) (hx : x.val < k) : p x = q x := by
    have H := congrFun h x
    simpa [finiteOrderHistory,hx] using H
  ext x
  constructor
  · intro hx
    have hp : (p.symm x).val < k := (orderedPrefix_mem p x).mp hx
    have he : q (p.symm x) = x := (hEq _ hp).symm.trans (p.apply_symm_apply x)
    rw [orderedPrefix_mem,← he,q.symm_apply_apply]
    exact hp
  · intro hx
    have hq : (q.symm x).val < k := (orderedPrefix_mem q x).mp hx
    have he : p (q.symm x) = x := (hEq _ hq).trans (q.apply_symm_apply x)
    rw [orderedPrefix_mem,← he,p.symm_apply_apply]
    exact hq

private theorem history_eq_after_fix {n : ℕ} {k : ℕ} (e σ : Equiv.Perm (Fin n))
    (hFix : ∀ x ∈ orderedPrefix e k, σ x = x) :
    finiteOrderHistory k (e.trans σ) = finiteOrderHistory k e := by
  funext x
  by_cases hk : x.val < k
  · have hMem : e x ∈ orderedPrefix e k := by simpa only [orderedPrefix_mem,e.symm_apply_apply]
    simp only [finiteOrderHistory,if_pos hk,Equiv.trans_apply,hFix _ hMem]
  · simp [finiteOrderHistory,hk]

private theorem order_terminal_uniform_of_preserved_history {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (e : Equiv.Perm (Fin n)) (S : Finset (Equiv.Perm (Fin n))) (he : e ∈ S)
    (hPrefix : ∀ p ∈ S, orderedPrefix p k = orderedPrefix e k)
    (hStable : ∀ p ∈ S, ∀ σ : Equiv.Perm (Fin n), (∀ x ∈ orderedPrefix e k, σ x = x) → p.trans σ ∈ S)
    (F : Row n → ℝ) :
    (𝔼 p ∈ S, F (orderedPrefix p l)) =
    𝔼 Y ∈ (slice n l).filter (orderedPrefix e k ⊆ ·), F Y := by
  classical
  let A := orderedPrefix e k
  let T := (slice n l).filter (A ⊆ ·)
  let q₀ := (S.filter (fun p => orderedPrefix p l = orderedPrefix e l)).card
  have hMap (p : Equiv.Perm (Fin n)) (hp : p ∈ S) : orderedPrefix p l ∈ T := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ordered_prefix_card_at p hl⟩,?_⟩
    change orderedPrefix e k ⊆ orderedPrefix p l
    rw [← hPrefix p hp]
    exact ordered_prefix_subset p hkl
  have hq : 0 < q₀ := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  have hFiber (Y : Row n) (hY : Y ∈ T) :
      (S.filter (fun p => orderedPrefix p l = Y)).card = q₀ := by
    obtain ⟨hY₁,hY₂⟩ := mem_filter.mp hY
    have hYC := (mem_powersetCard.mp hY₁).2
    obtain ⟨σ,hFix,hσ⟩ := perm_fix_subset_map_of_card A (orderedPrefix e l) Y
      (ordered_prefix_subset e hkl) hY₂ ((ordered_prefix_card_at e hl).trans hYC.symm)
    let P : Equiv.Perm (Equiv.Perm (Fin n)) :=
      { toFun := fun p => p.trans σ
        invFun := fun p => p.trans σ.symm
        left_inv := by intro p; apply Equiv.ext; intro x; simp
        right_inv := by intro p; apply Equiv.ext; intro x; simp }
    symm
    apply card_bij (fun p _ => P p)
    · intro p hp
      obtain ⟨hpS,hpl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hStable p hpS σ hFix,by
          change orderedPrefix (p.trans σ) l = Y
          rw [ordered_prefix_map_labels,hpl,hσ]⟩
    · exact fun p _ q _ he => P.injective he
    · intro p hp
      obtain ⟨hpS,hpl⟩ := mem_filter.mp hp
      have hFix' (x : Fin n) (hx : x ∈ A) : σ.symm x = x :=
        (σ.symm_apply_eq).mpr (hFix x hx).symm
      refine ⟨P.symm p,mem_filter.mpr ⟨hStable p hpS σ.symm hFix',?_⟩,P.apply_symm_apply p⟩
      change orderedPrefix (p.trans σ.symm) l = orderedPrefix e l
      rw [ordered_prefix_map_labels,hpl,← hσ,map_map]
      simp
  exact Last.Lev.expect_fiber (orderedPrefix · l) hMap hq hFiber F

/-- Given the complete prefix history, the terminal set in the uniform
order is a uniform superset of the observed prefix. -/
theorem order_history_terminal_uniform {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    (𝔼 p ∈ univ.filter (fun p => finiteOrderHistory k p = finiteOrderHistory k e),
      F (orderedPrefix p l)) =
    𝔼 Y ∈ (slice n l).filter (orderedPrefix e k ⊆ ·), F Y := by
  classical
  apply order_terminal_uniform_of_preserved_history hkl hl e _ (by simp) _ _ F
  · exact fun p hp => prefix_eq_of_history_eq (mem_filter.mp hp).2
  · intro p hp σ hFix
    have hpH := (mem_filter.mp hp).2
    have hpA := prefix_eq_of_history_eq hpH
    exact mem_filter.mpr ⟨mem_univ _,(history_eq_after_fix p σ
      (fun x hx => hFix x (by rwa [hpA] at hx))).trans hpH⟩

/-- Conditioning only on the set of already observed labels leaves the
same uniform law on terminal supersets as conditioning on their order. -/
theorem order_prefix_set_terminal_uniform {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = orderedPrefix e k),
      F (orderedPrefix p l)) =
    𝔼 Y ∈ (slice n l).filter (orderedPrefix e k ⊆ ·), F Y := by
  classical
  apply order_terminal_uniform_of_preserved_history hkl hl e _ (by simp) _ _ F
  · exact fun p hp => (mem_filter.mp hp).2
  · intro p hp σ hFix
    have hp' := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ordered_prefix_map_labels,hp']
    ext x
    rw [mem_map]
    exact ⟨fun ⟨y,hy,he⟩ => by
      have hxy : y = x := (hFix y hy).symm.trans he
      exact hxy ▸ hy,
      fun hx => ⟨x,hx,hFix x hx⟩⟩

end WindowRanks
