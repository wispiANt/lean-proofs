module

public import SarvateZhang.PrismLayer
public import SarvateZhang.MatchingLayers
public import SarvateZhang.MixedFactorAssembly
public import SarvateZhang.MixedDistributionBudget
public import SarvateZhang.CappedWeights

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- The mixed allocation argument needs only the uniform local matching
at index three. The extra doubled edge is supplied independently at index four. -/
theorem countingBound_mixed_of_matchingThree {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 30 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs0 : countingBound m n lam % 6 = 0) (hl : lam % 6 = 1) (hl7 : 7 ≤ lam)
    (hlocal : let s := countingBound m n lam
      ∀ p : Fin s → Fin s, Function.Involutive p → (∀ x, p x ≠ x) →
        ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => if p x = y then 1 else 0) B) :
    IsMinimum m n lam (countingBound m n lam) := by
  classical
  obtain ⟨d, hm, hd, _, hdCost⟩ := mixedAllocation_budget h hlarge hwithin hs0 hl
  set s := countingBound m n lam
  obtain ⟨p, τ, π, hmP, hpCount, htriCap, hπ, hpLow, hpHigh⟩ :=
    mixedDistribution_budget hs0 hlarge hl hl7 hd hm hdCost
  let v := s / 3
  have hv : 3 * v = s := by omega
  have hv2 : v % 2 = 0 := by omega
  let A := Fin v
  let F := Fin (v - 1)
  obtain ⟨base, hfix, hinv, hcover⟩ := roundRobinPartners (s := v) hv2 (by omega)
  let f₀ : F := ⟨0, by omega⟩
  let R := {j : F × ZMod 3 // j ≠ (f₀, 0)}
  let C := ZMod 3 ⊕ R
  letI : Fintype C := inferInstanceAs (Fintype (ZMod 3 ⊕ R))
  have hR : Fintype.card R = s - 4 := by
    letI : Fintype {z : F × ZMod 3 // z = (f₀, 0)} :=
      Fintype.ofSubsingleton ⟨(f₀, 0), rfl⟩
    change Fintype.card {z : F × ZMod 3 // ¬ z = (f₀, 0)} = _
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {z : F × ZMod 3 // z = (f₀, 0)} = 1 :=
      Fintype.card_unique
    rw [h1, Fintype.card_prod, ZMod.card]
    have hcF : Fintype.card F = v - 1 := Fintype.card_fin _
    rw [hcF]
    omega
  have hC : Fintype.card C = s - 1 := by
    change Fintype.card (ZMod 3 ⊕ R) = _
    rw [Fintype.card_sum, ZMod.card, hR]
    omega
  have hh := prismFactorization (A := A) base f₀ (fun c x => hinv c x) hfix
    (fun _ _ => hcover _ _)
  let e : A × ZMod 3 ≃ Fin s := Fintype.equivOfCardEq (by
    change Fintype.card (Fin v × ZMod 3) = Fintype.card (Fin s)
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega)
  let color (c : C) (x : Fin s) := e (prismFactor base f₀ c (e.symm x))
  have hfixC (c : C) (x : Fin s) : color c x ≠ x := by
    intro he
    apply hh.2.1 c (e.symm x)
    simpa only [color, Equiv.symm_apply_apply] using congrArg e.symm he
  have hinvC (c : C) : Function.Involutive (color c) := by
    intro x
    simp only [color, Equiv.symm_apply_apply, hh.1 c _, Equiv.apply_symm_apply]
  have hfactC {x y : Fin s} (hxy : x ≠ y) : ∃! c : C, color c x = y := by
    obtain ⟨c, hc, hu⟩ := hh.2.2 (e.symm x) (e.symm y) (fun he => hxy (e.symm.injective he))
    refine ⟨c, by simp [color, hc], fun d hd => hu d ?_⟩
    simpa only [color, Equiv.symm_apply_apply] using congrArg e.symm hd
  obtain ⟨rest, hrest, hrestsum⟩ := exists_capped_weights (fun _ : R => (lam - 1) / 2)
    (by simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hR] using hpHigh)
  let reserve : C → ℕ
    | .inl _ => π
    | .inr c => rest c
  have hres (c : C) : 2 * reserve c ≤ lam := by
    change 2 * reserve c ≤ lam
    rcases c with r | c
    · change 2 * π ≤ lam
      omega
    · change 2 * rest c ≤ lam
      have := hrest c
      omega
  have hsum : (∑ c : C, reserve c) = p := by
    change (∑ c : ZMod 3 ⊕ R, reserve c) = p
    rw [Fintype.sum_sum_type]
    change (∑ _r : ZMod 3, π) + (∑ c : R, rest c) = p
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ZMod.card, hrestsum]
    omega
  obtain ⟨ρ, hρ, hρsum⟩ := exists_capped_weights (fun _ : A => π) (p := τ) (by
    have hcardA : Fintype.card A = v := Fintype.card_fin _
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardA]
    have hx : 3 * (v * π) = π * s := by rw [← hv]; ring
    omega)
  let block (a : A) : Finset (Fin s) :=
    Finset.univ.map ⟨fun i : ZMod 3 => e (a, i), fun i j h => congrArg Prod.snd (e.injective h)⟩
  have hbcard (a : A) : (block a).card = 3 := by simp [block, ZMod.card]
  have hmem (a b : A) (i : ZMod 3) : e (a, i) ∈ block b ↔ a = b := by
    simp only [block, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (congrArg Prod.fst (e.injective hj)).symm
    · rintro rfl
      exact ⟨i, rfl⟩
  let T : Blocks (Fin s) := ∑ a, ρ a • ({block a} : Blocks (Fin s))
  have hT : IsTripleSystem T := isTripleSystem_sum _ _ fun a _ =>
    (show IsTripleSystem ({block a} : Blocks (Fin s)) from
      isTripleSystem_iff_mem.mpr (by simp [hbcard])).nsmul _
  have hTcard : T.card = τ := by
    simp [T, hρsum]
  have hcT (x y : A) (i j : ZMod 3) :
      pairMultiplicity T (e (x, i)) (e (y, j)) = if x = y then ρ x else 0 := by
    rw [show T = _ from rfl, pairMultiplicity_sum]
    have hsingle (a : A) : pairMultiplicity (ρ a • ({block a} : Blocks (Fin s))) (e (x, i)) (e (y, j)) =
        ρ a * (if x = a ∧ y = a then 1 else 0) := by
      rw [pairMultiplicity_nsmul]
      simp only [pairMultiplicity, Multiset.filter_singleton, hmem]
      split_ifs <;> simp
    simp only [hsingle]
    by_cases h : x = y
    · subst y
      simp only [and_self, mul_ite, mul_one, mul_zero, ite_true]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · have he (a : A) : ¬ (x = a ∧ y = a) := fun he => h (he.1.trans he.2.symm)
      simp [he, h]
  have hnew {x y : Fin s} (hxy : x ≠ y) :
      pairMultiplicity T x y ≤ ∑ c, reserve c * (if color c x = y then 1 else 0) := by
    obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective y
    rw [hcT]
    by_cases h : x = y
    · subst y
      have hij : i ≠ j := fun hh => hxy (congrArg (fun t => e (x, t)) hh)
      obtain ⟨r, hr, _⟩ := prismPartner_inside (base f₀) (hfix f₀) x hij
      have he : color (.inl r) (e (x, i)) = e (x, j) := by simp [color, prismFactor, hr]
      have hle : reserve (.inl r) * (if color (.inl r) (e (x, i)) = e (x, j) then 1 else 0) ≤
          ∑ c, reserve c * (if color c (e (x, i)) = e (x, j) then 1 else 0) :=
        Finset.single_le_sum
          (f := fun c : C => reserve c * (if color c (e (x, i)) = e (x, j) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Sum.inl r : C))
      simp only [he, ite_true, mul_one, reserve] at hle
      simpa only [ite_true] using (hρ x).trans hle
    · simp [h]
  apply isMinimum_of_works h
  exact works_of_mixed_factor_pairs hs0 hlarge h.2.2.1 (by have := h.2.2.1; omega)
    hl hl7 color hC hfixC hinvC hfactC reserve hres hsum hmP hpCount T hT hTcard hnew
    (fun c => hlocal (color c) (hinvC c) (hfixC c))

#print axioms countingBound_mixed_of_matchingThree

end SarvateZhang
