module

public import SarvateZhang.SymmetricEdges

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Turn a reserved set of matching factor pairs into one doubled edge
per main factor, after covering the selected triangles twice. -/
theorem works_of_mixed_factor_pairs {n s m lam p τ : ℕ} {C : Type*} [Fintype C]
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n % 6 = 5) (hnsize : s + 5 ≤ n)
    (hl : lam % 6 = 1) (hl7 : 7 ≤ lam)
    (color : C → Fin s → Fin s) (hcard : Fintype.card C = s - 1)
    (hfix : ∀ c x, color c x ≠ x) (hinv : ∀ c, Function.Involutive (color c))
    (hfact : ∀ {x y : Fin s}, x ≠ y → ∃! c, color c x = y)
    (reserve : C → ℕ) (hres : ∀ c, 2 * reserve c ≤ lam) (hsum : ∑ c, reserve c = p)
    (hm : 2 * p + m = lam * (s - 1)) (hp : p * (s / 2) = m + 3 * τ)
    (T : Blocks (Fin s)) (hT : IsTripleSystem T) (hTcard : T.card = τ)
    (hcover : ∀ {x y : Fin s}, x ≠ y →
      pairMultiplicity T x y ≤ ∑ c, reserve c * (if color c x = y then 1 else 0))
    (hlocal : ∀ c, ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill 3 (fun x y => if color c x = y then 1 else 0) B) :
    Works m n lam s := by
  classical
  let w (c : C) := lam - 2 * reserve c
  have hw (c : C) : w c + 2 * reserve c = lam := Nat.sub_add_cancel (hres c)
  let I := Σ c : C, Fin (w c)
  have hI : Fintype.card I = m := by
    have hc : (∑ c, (w c + 2 * reserve c)) = lam * (s - 1) := by
      rw [Finset.sum_congr rfl (fun c _ => hw c), Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hcard, Nat.mul_comm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hc
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    omega
  let main : Fin m ≃ I := Fintype.equivOfCardEq (by simp [hI])
  let cost (x y : Fin s) := ∑ c, reserve c * (if color c x = y then 1 else 0 : ℕ)
  let G (x y : Fin s) := if x = y then 0 else cost x y - pairMultiplicity T x y
  have hsym (x y : Fin s) : G x y = G y x := by
    by_cases h : x = y
    · subst y
      rfl
    · have he (c : C) : color c x = y ↔ color c y = x :=
        ⟨fun h => h ▸ hinv c x, fun h => h ▸ hinv c y⟩
      simp [G, cost, h, Ne.symm h, he, pairMultiplicity_comm T x y]
  have hsupply (x y : Fin s) (hxy : x ≠ y) : G x y + pairMultiplicity T x y = cost x y := by
    simp only [G, hxy, ite_false]
    exact Nat.sub_add_cancel (hcover hxy)
  have hG (x y : Fin s) :
      G x y + (if x = y then 0 else pairMultiplicity T x y) = cost x y := by
    by_cases hxy : x = y
    · subst y
      simp [G, cost, hfix]
    · simp only [hxy, ite_false]
      exact hsupply x y hxy
  have hGM :
      (∑ x : Fin s, ∑ y : Fin s, G x y) +
        (∑ x : Fin s, ∑ y : Fin s, (if x = y then 0 else pairMultiplicity T x y)) =
          ∑ x : Fin s, ∑ y : Fin s, cost x y := by
    simp only [← Finset.sum_add_distrib, hG]
  have hTtotal :
      (∑ x : Fin s, ∑ y : Fin s, (if x = y then 0 else pairMultiplicity T x y)) = 6 * τ := by
    rw [← hTcard, ← sum_pairMultiplicity_ordered T hT Finset.univ (fun _ _ => Finset.subset_univ _)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x = y <;> simp [h, eq_comm]
  have hcost (x : Fin s) : (∑ y : Fin s, cost x y) = p := by
    unfold cost
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have he (c : C) : (∑ y : Fin s, if color c x = y then (1 : ℕ) else 0) = 1 := by simp
    simp [he, hsum]
  have hGc :
      (∑ x : Fin s, ∑ y : Fin s, (if x = y then 0 else G x y)) = 2 * m := by
    have hd : 2 * (s / 2) = s := by omega
    have he : s * p = 2 * m + 6 * τ := by
      calc
        _ = (2 * (s / 2)) * p := congrArg (fun k => k * p) hd.symm
        _ = 2 * (p * (s / 2)) := by ac_rfl
        _ = _ := by rw [hp]; ring
    rw [hTtotal] at hGM
    simp only [hcost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, he] at hGM
    have hh (x y : Fin s) : (if x = y then 0 else G x y) = G x y := by
      by_cases h : x = y <;> simp [G, h]
    simp only [hh]
    omega
  obtain ⟨E, hE⟩ := exists_doubledEdge_indexing G hsym hGc
  let quota (i : Fin m) (x y : Fin s) :=
    (if color (main i).1 x = y then 1 else 0) + doubleEdgeQuota (E i).val.1 (E i).val.2 x y
  choose B hB using fun i : Fin m => localMixed_of_matchingThree hs hs30 hn hnsize hl hl7
    (ne_of_lt (E i).property) (color (main i).1) (hlocal (main i).1)
  apply works_of_localFills (quota := quota) B hB (2 • T) (hT.nsmul 2)
  intro x y hxy
  have hmain :
      (∑ i : Fin m, (if color (main i).1 x = y then 1 else 0 : ℕ)) =
        ∑ c : C, w c * (if color c x = y then 1 else 0 : ℕ) := by
    rw [Equiv.sum_comp main (fun i => if color i.1 x = y then (1 : ℕ) else 0), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : color c x = y <;> simp [h]
  obtain ⟨c, hc, huni⟩ := hfact hxy
  have he (d : C) : color d x = y ↔ d = c := ⟨fun h => huni d h, fun h => h.symm ▸ hc⟩
  simp only [quota, Finset.sum_add_distrib, hE hxy, pairMultiplicity_nsmul, hmain]
  have hg := hsupply x y hxy
  simp [cost, he] at hg ⊢
  have h := hw c
  omega

#print axioms works_of_mixed_factor_pairs

end SarvateZhang
