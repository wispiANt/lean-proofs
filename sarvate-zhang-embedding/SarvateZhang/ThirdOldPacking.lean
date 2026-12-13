module

public import SarvateZhang.SelectedSkolem
public import SarvateZhang.ReflectionLocalBase
import all SarvateZhang.ReflectionLocalBase
import all SarvateZhang.EmptyLayer

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem map_singleton_sum {I X : Type*} (Q : Finset I) (B : I → X) :
    (∑ i ∈ Q, ({B i} : Multiset X)) = Q.val.map B := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert i Q hi ih =>
    rw [Finset.sum_insert hi, ih]
    simp [hi]

private theorem degree_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (T : Blocks V) (x : V) :
    (∑ y : W, if e x = y then 0 else pairMultiplicity (T.map (Finset.map e.toEmbedding)) (e x) y) =
      ∑ y : V, if x = y then 0 else pairMultiplicity T x y := by
  rw [← Equiv.sum_comp e (fun y =>
    if e x = y then 0 else pairMultiplicity (T.map (Finset.map e.toEmbedding)) (e x) y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := pairMultiplicity_map e.toEmbedding T x y
  simp only [Equiv.toEmbedding_apply] at h
  rw [h]
  simp only [Equiv.apply_eq_iff_eq]

private theorem exists_spareHubTriangles {n r u : ℕ} [NeZero n] {a : ℕ → ℕ}
    (ha : IsSkolemTriples r a) (hr : 3 * r + 1 < n) (hu : 7 * u ≤ n)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 r) :
    ∃ (hub : Fin (6 * u / 2) ↪ Fin n) (H : Blocks (Fin n)),
      IsTripleSystem H ∧
      (∀ {x y : Fin n}, x ≠ y → pairMultiplicity H x y ≤
        ∑ d' ∈ selectedSkolemClasses r a {d},
          diffCount (d' : ZMod n) (ZMod.finEquiv n x) (ZMod.finEquiv n y)) ∧
      (∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else pairMultiplicity H x y) =
        if x ∈ Set.range hub then 2 else 0) := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := skolem_facts (n := n) ha hr hd
  let aa : ZMod n := d
  let bb : ZMod n := (r + a d : ℕ)
  let P : Finset (ZMod n) := {0, aa, aa + bb}
  have hP : P.card = 3 := card_baseTriple h0 h1 (h2 ▸ h3)
  obtain ⟨Q, hQc, hQ⟩ := exists_disjoint_development P hP u (by simpa [ZMod.card] using hu)
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let B (i : ZMod n) := (translate i P).map e.symm.toEmbedding
  have hB (i : ZMod n) : (B i).card = 3 := by simp [B, card_translate, hP]
  have hBdisj (i : ZMod n) (hi : i ∈ Q) (j : ZMod n) (hj : j ∈ Q) (hij : i ≠ j) : Disjoint (B i) (B j) := by
    simp only [B, Finset.disjoint_map]
    exact hQ i hi j hj hij
  let U := Q.biUnion B
  have hUc : U.card = 3 * u := by
    rw [show U = _ from rfl, Finset.card_biUnion hBdisj]
    simp [hB, hQc, Nat.mul_comm]
  let hubE : Fin (6 * u / 2) ≃ U := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hUc]
    omega)
  let hub : Fin (6 * u / 2) ↪ Fin n := hubE.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hU (x : Fin n) : x ∈ Set.range hub ↔ x ∈ U := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (hubE j).property
    · intro hx
      exact ⟨hubE.symm ⟨x, hx⟩, by simp [hub]⟩
  let H := ∑ i ∈ Q, ({B i} : Blocks (Fin n))
  refine ⟨hub, H, isTripleSystem_sum _ _ (fun i _ => isTripleSystem_iff_mem.mpr (by simp [hB])), ?_, ?_⟩
  · intro x y hxy
    have hsub : H ≤ (devTriple aa bb).map (Finset.map e.symm.toEmbedding) := by
      change (∑ i ∈ Q, ({B i} : Multiset (Finset (Fin n)))) ≤ _
      rw [map_singleton_sum Q B]
      change Q.val.map (fun i => (translate i P).map e.symm.toEmbedding) ≤
        (((Finset.univ : Finset (ZMod n)).val.map fun i => translate i P).map (Finset.map e.symm.toEmbedding))
      rw [Multiset.map_map]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))
    have hle : pairMultiplicity H x y ≤
        pairMultiplicity ((devTriple aa bb).map (Finset.map e.symm.toEmbedding)) x y :=
      Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
    have hp := pairMultiplicity_map e.symm.toEmbedding (devTriple aa bb) (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    rw [hp, show devTriple aa bb = selectedSkolemBlocks n r a {d} by simp [selectedSkolemBlocks, aa, bb],
      selectedSkolem_counts ha hr (Finset.singleton_subset_iff.mpr hd) (fun h => hxy (e.injective h))] at hle
    exact hle
  · intro x
    simpa [hU, U, H] using disjointTrianglePacking_degree B Q (fun i _ => hB i) hBdisj x

/-- Choose b Skolem developments and u disjoint triangles in the third
old layer. Its distinguished vertices may be prescribed by the hub map. -/
theorem exists_thirdOldPacking {n r u b : ℕ} [NeZero n]
    (hn : n % 2 = 1) (hsize : 4 * u ≤ n) (hr : 3*r+1 ≤ (n-1)/2)
    (hb : b+1 ≤ r) (hsmall : n < 7*u → b+3 ≤ r)
    (hub : Fin (6*u/2) ↪ Fin n) :
    ∃ T : Blocks (Fin n), IsTripleSystem T ∧
      (∀ {x y : Fin n}, x ≠ y → pairMultiplicity T x y ≤ 1) ∧
      (∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) =
        6*b + if x ∈ Set.range hub then 2 else 0) := by
  classical
  obtain ⟨a, ha⟩ := exists_skolemTriples r
  let I := Finset.Icc 1 r
  let D := Finset.Icc 1 ((n - 1) / 2)
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have hsub {Q : Finset ℕ} (hQ : Q ⊆ I) : selectedSkolemClasses r a Q ⊆ D :=
    (selectedSkolemClasses_mono hQ).trans (skolemClasses_subset ha hr)
  obtain ⟨Q, L, hub₀, H, hQ, hQc, hL, hQL, hH, hHp, hHd⟩ :
    ∃ (Q L : Finset ℕ) (hub₀ : Fin (6*u/2) ↪ Fin n) (H : Blocks (Fin n)),
      Q ⊆ I ∧ Q.card = b ∧ L ⊆ D ∧ Disjoint (selectedSkolemClasses r a Q) L ∧ IsTripleSystem H ∧
      (∀ {x y : Fin n}, x ≠ y → pairMultiplicity H x y ≤ ∑ d ∈ L, diffCount (d : ZMod n) (e x) (e y)) ∧
      ∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else pairMultiplicity H x y) =
        if x ∈ Set.range hub₀ then 2 else 0 := by
    by_cases h : n < 7*u
    · obtain ⟨Q, hQ, hQc, hQL⟩ := exists_selectedSkolem_avoiding_three ha (hsmall h)
      obtain ⟨hub₀, H, hH, hHp, hHd⟩ := exists_consecutiveHubTriangles (n := n) (u := u) hsize
      have hL : ({1,2,3} : Finset ℕ) ⊆ D := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨Q, {1,2,3}, hub₀, H, hQ, hQc, hL, hQL, hH, hHp, hHd⟩
    · have hcI : I.card = r := by simp [I, Nat.card_Icc]
      obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (s := I) (by omega : b ≤ I.card)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (I \ Q).card by
        rw [Finset.card_sdiff_of_subset hQ, hcI, hQc]
        omega)
      obtain ⟨hdI, hdQ⟩ := Finset.mem_sdiff.mp hd
      have hds : ({d} : Finset ℕ) ⊆ I := Finset.singleton_subset_iff.mpr hdI
      obtain ⟨hub₀, H, hH, hHp, hHd⟩ := exists_spareHubTriangles (n := n) (u := u) ha (by omega) (by omega) hdI
      exact ⟨Q, selectedSkolemClasses r a {d}, hub₀, H, hQ, hQc, hsub hds,
        selectedSkolemClasses_disjoint ha hQ hds (by simpa [Finset.disjoint_singleton_right] using hdQ),
        hH, hHp, hHd⟩
  let P := (selectedSkolemBlocks n r a Q).map (Finset.map e.symm.toEmbedding)
  have hP : IsTripleSystem P := (isTripleSystem_map _ _).mpr (selectedSkolem_isTripleSystem ha (by omega) hQ)
  have hPc {x y : Fin n} (hxy : x ≠ y) :
      pairMultiplicity P x y = ∑ d ∈ selectedSkolemClasses r a Q, diffCount (d : ZMod n) (e x) (e y) := by
    have hp := pairMultiplicity_map e.symm.toEmbedding (selectedSkolemBlocks n r a Q) (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    rw [show P = _ from rfl, hp, selectedSkolem_counts ha (by omega) hQ (fun h => hxy (e.injective h))]
  have hdegP (x : Fin n) :
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity P x y) = 6*b := by
    have he (y : Fin n) : (if x = y then 0 else pairMultiplicity P x y) =
        ∑ d ∈ selectedSkolemClasses r a Q, (if x = y then 0 else diffCount (d : ZMod n) (e x) (e y)) := by
      by_cases h : x = y
      · simp [h]
      · simp [h, hPc h]
    simp only [he]
    rw [Finset.sum_comm]
    have hh (d : ℕ) (hd : d ∈ selectedSkolemClasses r a Q) :
        (∑ y : Fin n, if x = y then 0 else diffCount (d : ZMod n) (e x) (e y)) = 2 := by
      simp only [← e.apply_eq_iff_eq (x := x)]
      rw [Equiv.sum_comp e (fun y => if e x = y then 0 else diffCount (d : ZMod n) (e x) y)]
      have hd' := Finset.mem_Icc.mp (hsub hQ hd)
      exact sum_diffCount_row _ _ (zmod_natCast_ne_zero hd'.1 (by omega))
    rw [Finset.sum_const_nat hh, selectedSkolemClasses_card ha hQ, hQc]
    omega
  let U := P + H
  have hUp {x y : Fin n} (hxy : x ≠ y) : pairMultiplicity U x y ≤ 1 := by
    rw [show U = P + H from rfl, pairMultiplicity_add, hPc hxy]
    apply (Nat.add_le_add_left (hHp hxy) _).trans
    rw [← Finset.sum_union hQL]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hsub hQ) hL)
      (fun _ _ _ => Nat.zero_le _)).trans (by
        rw [show D = _ from rfl, sum_diffCount_odd hn (fun h => hxy (e.injective h))])
  have hUd (x : Fin n) :
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity U x y) =
        6 * b + (if x ∈ Set.range hub₀ then 2 else 0) := by
    have h (y : Fin n) : (if x = y then 0 else pairMultiplicity U x y) =
        (if x = y then 0 else pairMultiplicity P x y) + (if x = y then 0 else pairMultiplicity H x y) := by
      by_cases h : x = y <;> simp [U, h]
    rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, hdegP, hHd]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair hub₀ hub hub₀.injective hub.injective
  refine ⟨U.map (Finset.map σ.toEmbedding), (isTripleSystem_map _ _).mpr (hP.add hH), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨y, rfl⟩ := σ.surjective y
    change pairMultiplicity _ (σ.toEmbedding x) (σ.toEmbedding y) ≤ 1
    rw [pairMultiplicity_map]
    exact hUp (fun h => hxy (congrArg σ h))
  · intro x
    obtain ⟨x, rfl⟩ := σ.surjective x
    rw [degree_map_equiv σ, hUd]
    have hiff : σ x ∈ Set.range hub ↔ x ∈ Set.range hub₀ := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, σ.injective ((hσ i).trans hi)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, (hσ i).symm⟩
    by_cases hx : x ∈ Set.range hub₀ <;> simp [hiff, hx]

#print axioms exists_thirdOldPacking

end SarvateZhang
