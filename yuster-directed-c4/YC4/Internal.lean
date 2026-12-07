module

public import YC4.Defs

@[expose] public section

/-! # internal-cluster lemma

Pure finite digraph combinatorics; no Mathlib support for `C₄`-free digraphs. -/

namespace YusterC4

open Finset

/-- Lemma 4.1 (one removal): in a nonempty `T`, a vertex `v` of minimum mutual degree `d`
in `T` has at least `d - 2` partners `w ∈ T`, both live, with neither arc present. -/
theorem one_removal (W : Type) [Fintype W] [DecidableEq W] (R : W → W → Prop) [DecidableRel R]
    (hirr : ∀ v, ¬ R v v)
    (hC4 : ∀ a b c d : W, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (R a b ∧ R b c ∧ R c d ∧ R d a))
    (T : Finset W) (v : W) (hv : v ∈ T)
    (hmin : ∀ u ∈ T, #(T.filter fun w => R v w ∧ R w v) ≤ #(T.filter fun w => R u w ∧ R w u)) :
    #(T.filter fun w => R v w ∧ R w v) ≤
      #(T.filter fun w => w ≠ v ∧ (∃ x, R v x) ∧ (∃ x, R w x) ∧ ¬ R v w ∧ ¬ R w v) + 2 := by
  by_cases hd : #(T.filter fun w => R v w ∧ R w v) ≤ 2
  · omega
  obtain ⟨u, hu⟩ : (T.filter fun w => R v w ∧ R w v).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨huT, hvu, huv⟩ := mem_filter.mp hu
  let U := T.filter fun w => R u w ∧ R w u
  have hu_deg : #(T.filter fun w => R v w ∧ R w v) ≤ U.card := hmin u huT
  obtain ⟨w, hw⟩ : (U.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (show v ∈ U from mem_filter.mpr ⟨hv, huv, hvu⟩)]
    omega
  obtain ⟨hwv, hwU⟩ := mem_erase.mp hw
  obtain ⟨hwT, huw, hwu⟩ := mem_filter.mp hwU
  have hvu' : v ≠ u := fun e => hirr v (e ▸ hvu)
  have huw' : u ≠ w := fun e => hirr u (e ▸ huw)
  let Z := T.filter fun z => R w z ∧ R z w
  have hw_deg : #(T.filter fun w => R v w ∧ R w v) ≤ Z.card := hmin w hwT
  have hz_card : Z.card ≤ #((Z.erase u).erase v) + 2 := by
    have erase_bound (A : Finset W) (a : W) : A.card ≤ (A.erase a).card + 1 := by
      by_cases ha : a ∈ A
      · rw [Finset.card_erase_of_mem ha]; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    have := erase_bound Z u
    have := erase_bound (Z.erase u) v
    omega
  have hsub : (Z.erase u).erase v ⊆ T.filter (fun z => z ≠ v ∧
      (∃ x, R v x) ∧ (∃ x, R z x) ∧ ¬ R v z ∧ ¬ R z v) := by
    intro z hz
    obtain ⟨hzv, hzu, hzZ⟩ := by simpa only [mem_erase] using hz
    obtain ⟨hzT, hwz, hzw⟩ := mem_filter.mp hzZ
    have hwz' : w ≠ z := fun e => hirr w (e ▸ hwz)
    refine mem_filter.mpr ⟨hzT, hzv, ⟨u, hvu⟩, ⟨w, hzw⟩, ?_, ?_⟩
    · intro hvz
      exact hC4 z w u v hwz'.symm hzu hzv huw'.symm hwv hvu'.symm ⟨hzw, hwu, huv, hvz⟩
    · intro hzvR
      exact hC4 v u w z hvu' hwv.symm hzv.symm huw' hzu.symm hwz' ⟨hvu, huw, hwz, hzvR⟩
  exact hw_deg.trans (hz_card.trans (Nat.add_le_add_right (card_le_card hsub) 2))

private theorem internal_card_filter_insert {W : Type} [DecidableEq W]
    (P : W → Prop) [DecidablePred P] {v : W} {U : Finset W} (hv : v ∉ U) :
    #((insert v U).filter P) = #(U.filter P) + (if P v then 1 else 0) := by
  by_cases h : P v
  · have hmem : v ∉ U.filter P := fun hm => hv (mem_filter.mp hm).1
    simp [Finset.filter_insert, h, hmem]
  · simp [Finset.filter_insert, h]

private theorem internal_sum_ite {W : Type} (P : W → Prop) [DecidablePred P] (U : Finset W) :
    (∑ w ∈ U, if P w then (1 : ℕ) else 0) = #(U.filter P) :=
  Finset.sum_boole P U

/-- Lemma 4.2 (one cluster). -/
theorem internalClusterBound : InternalClusterBound := by
  intro W _ _ R _ hirr hC4
  classical
  let Dead (v : W) := ∀ w, ¬ R v w
  let arcs (T : Finset W) : ℕ := ∑ u ∈ T, #(T.filter (R u))
  have harcs : #(univ.filter fun e : W × W => R e.1 e.2) = arcs univ := by
    unfold arcs
    rw [← internal_sum_ite (fun e : W × W => R e.1 e.2) univ,
      ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    exact internal_sum_ite (R u) univ
  rw [harcs, ← Finset.card_univ (α := W)]
  change arcs univ + (#(univ.filter Dead)).choose 2 ≤ (#(univ : Finset W)).choose 2 + 2 * #(univ : Finset W)
  suffices h : ∀ T : Finset W, arcs T + (#(T.filter Dead)).choose 2 ≤ T.card.choose 2 + 2 * T.card from h univ
  intro T
  refine Finset.strongInductionOn T ?_
  intro T ih
  by_cases hT : T.Nonempty
  · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image T
      (fun u => #(T.filter fun w => R u w ∧ R w u)) hT
    let U := T.erase v
    have hvU : v ∉ U := notMem_erase v T
    have hTU : insert v U = T := insert_erase hv
    have hprev := ih U (erase_ssubset hv)
    let bothArcs (w : W) := R v w ∧ R w v
    let missing (w : W) := w ≠ v ∧ (∃ x, R v x) ∧ (∃ x, R w x) ∧ ¬ R v w ∧ ¬ R w v
    have hrem := one_removal W R hirr hC4 T v hv hmin
    change #(T.filter bothArcs) ≤ #(T.filter missing) + 2 at hrem
    have hnmutual : ¬ bothArcs v := fun h => hirr v h.1
    have hnmissing : ¬ missing v := fun h => h.1 rfl
    rw [← hTU, internal_card_filter_insert bothArcs hvU, internal_card_filter_insert missing hvU] at hrem
    simp only [ite_eq_right hnmutual, ite_eq_right hnmissing, Nat.add_zero] at hrem
    -- Each incident pair pays for its arcs, or for being dead–dead, or for being missing and live–live.
    have hpairs : #(U.filter (R v)) + #(U.filter fun w => R w v) +
        (if Dead v then #(U.filter Dead) else 0) + #(U.filter missing) ≤ U.card + #(U.filter bothArcs) := by
      have hp : ∀ w ∈ U, (if R v w then 1 else 0) + (if R w v then 1 else 0) +
          (if Dead v ∧ Dead w then 1 else 0) + (if missing w then 1 else 0) ≤
          (1 : ℕ) + (if bothArcs w then 1 else 0) := by
        intro w _
        by_cases hvw : R v w <;> by_cases hwv : R w v
        · have hd : ¬ Dead v := fun h => h w hvw
          simp [bothArcs, missing, hvw, hwv, hd]
        · have hd : ¬ Dead v := fun h => h w hvw
          simp [bothArcs, missing, hvw, hwv, hd]
        · have hd : ¬ Dead w := fun h => h v hwv
          simp [bothArcs, missing, hvw, hwv, hd]
        · by_cases hdv : Dead v
          · have hl : ¬ ∃ x, R v x := fun ⟨x, hx⟩ => hdv x hx
            by_cases hdw : Dead w <;> simp [bothArcs, missing, hvw, hwv, hdv, hdw, hl]
          · by_cases hm : missing w <;> simp [bothArcs, hvw, hwv, hdv, hm]
      have hs := Finset.sum_le_sum hp
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hs
      rw [internal_sum_ite (R v) U, internal_sum_ite (fun w => R w v) U,
        internal_sum_ite (fun w => Dead v ∧ Dead w) U, internal_sum_ite missing U,
        internal_sum_ite bothArcs U] at hs
      by_cases hdv : Dead v <;> simpa [hdv] using hs
    have hA : arcs T = arcs U + #(U.filter (R v)) + #(U.filter fun w => R w v) := by
      rw [← hTU]
      unfold arcs
      rw [sum_insert hvU]
      simp_rw [internal_card_filter_insert _ hvU]
      rw [Finset.sum_add_distrib, internal_sum_ite]
      simp only [ite_eq_right (hirr v), Nat.add_zero]
      omega
    have hD : (#(T.filter Dead)).choose 2 = (#(U.filter Dead)).choose 2 +
        (if Dead v then #(U.filter Dead) else 0) := by
      rw [← hTU, internal_card_filter_insert Dead hvU]
      by_cases hd : Dead v
      · simp only [ite_eq_left hd]
        rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
      · simp [hd]
    have hc : T.card = U.card + 1 := by rw [← hTU, card_insert_of_notMem hvU]
    have hchoose : T.card.choose 2 = U.card.choose 2 + U.card := by
      rw [hc]
      simp [Nat.choose_succ_succ', Nat.add_comm]
    rw [hA, hD, hchoose, hc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp [arcs]

end YusterC4
