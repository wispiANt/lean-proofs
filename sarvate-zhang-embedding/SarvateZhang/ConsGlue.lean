module

public import SarvateZhang.ConsTemplates

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

private def groupEmb {m n s : ℕ} (i : Fin m) : (Fin n ⊕ Fin s) ↪ OldNew m n s :=
  ⟨Sum.map (fun x => (i, x)) id, by
    rintro (a | a) (b | b) h <;> simpa using h⟩

private theorem outside_group {m n s : ℕ} (i : Fin m) (a : Fin m × Fin n)
    (ha : a.1 ≠ i) : (Sum.inl a : OldNew m n s) ∉ Set.range (groupEmb i) := by
  rintro ⟨b | b, h⟩
  · exact ha (congrArg Prod.fst (Sum.inl.inj h).symm)
  · cases h

private theorem outside_new {m n s : ℕ} (a : Fin m × Fin n) :
    (Sum.inl a : OldNew m n s) ∉ Set.range (Function.Embedding.inr : Fin s ↪ OldNew m n s) := by
  rintro ⟨b, h⟩
  cases h

/-- Assemble local fills with a single budget for the new-only pairs. -/
theorem works_of_localFills {m n s k : ℕ} {quota : Fin m → Fin s → Fin s → ℕ}
    (A : Fin m → Blocks (Fin n ⊕ Fin s)) (hA : ∀ i, IsLocalFill k (quota i) (A i))
    (N : Blocks (Fin s)) (hN : IsTripleSystem N)
    (hquota : ∀ x y, x ≠ y → (∑ i, quota i x y) + pairMultiplicity N x y = k) :
    Works m n k s := by
  let L (i : Fin m) := (A i).map (Finset.map (groupEmb i : _ ↪ OldNew m n s))
  let R := N.map (Finset.map (Function.Embedding.inr : _ ↪ OldNew m n s))
  apply works_of_leave (D := (∑ i, L i) + R)
  refine ⟨(isTripleSystem_sum _ _ (fun i _ => (isTripleSystem_map _ _).2 (hA i).1)).add
    ((isTripleSystem_map _ _).2 hN), ?_⟩
  have oldR (a : Fin m × Fin n) (y) : pairMultiplicity R (.inl a) y = 0 :=
    pairMultiplicity_map_of_not_mem_range _ _ (outside_new a) y
  have oldL (i : Fin m) (a : Fin m × Fin n) (y) (h : a.1 ≠ i) :
      pairMultiplicity (L i) (.inl a) y = 0 :=
    pairMultiplicity_map_of_not_mem_range _ _ (outside_group i a h) y
  have firstOld (a : Fin m × Fin n) (y : OldNew m n s) (hy : (Sum.inl a : OldNew m n s) ≠ y) :
      (∑ i, pairMultiplicity (L i) (.inl a) y) + pairMultiplicity R (.inl a) y =
        leaveMultiplicity k (.inl a) y := by
    rw [oldR, add_zero]
    have hsum : (∑ i, pairMultiplicity (L i) (.inl a) y) = pairMultiplicity (L a.1) (.inl a) y :=
      Finset.sum_eq_single a.1 (fun i _ hi => oldL i a y hi.symm) (by simp)
    rw [hsum]
    cases y with
    | inl b =>
      by_cases hab : a.1 = b.1
      · have hbb : b = (a.1, b.2) := Prod.ext hab.symm rfl
        have hp : a.2 ≠ b.2 := fun h => hy (congrArg Sum.inl (Prod.ext hab h))
        have hmap := pairMultiplicity_map (groupEmb a.1) (A a.1) (.inl a.2) (.inl b.2)
        change pairMultiplicity (L a.1) (.inl a) (.inl (a.1, b.2)) = _ at hmap
        rw [← hbb] at hmap
        rw [hmap, (hA a.1).2 _ _ (fun h => hp (Sum.inl.inj h))]
        simp [leaveMultiplicity, hab, localMultiplicity]
      · rw [pairMultiplicity_comm, oldL _ _ _ (Ne.symm hab)]
        simp [leaveMultiplicity, hab]
    | inr b =>
      exact (pairMultiplicity_map (groupEmb a.1) (A a.1) (.inl a.2) (.inr b)).trans
        ((hA a.1).2 _ _ (by simp))
  intro x y hxy
  rw [pairMultiplicity_add, pairMultiplicity_sum]
  cases x with
  | inl a => exact firstOld a y hxy
  | inr a =>
    cases y with
    | inl b =>
      simp_rw [pairMultiplicity_comm _ (Sum.inr a : OldNew m n s) (Sum.inl b)]
      exact firstOld b (.inr a) hxy.symm
    | inr b =>
      have hab : a ≠ b := fun h => hxy (congrArg Sum.inr h)
      have hh (i : Fin m) : pairMultiplicity (L i) (.inr a) (.inr b) = quota i a b :=
        (pairMultiplicity_map (groupEmb i) (A i) (.inr a) (.inr b)).trans
          ((hA i).2 _ _ (fun h => hab (Sum.inr.inj h)))
      simp only [hh, show pairMultiplicity R (.inr a) (.inr b) = pairMultiplicity N a b from
        pairMultiplicity_map Function.Embedding.inr N a b]
      exact hquota a b hab

/-- The two-point condition attains a completion at size two. -/
theorem works_two {m n lam : ℕ} (h : OpenClass m n lam) (h₂ : TwoPointCondition m lam) :
    Works m n lam 2 := by
  obtain ⟨hm, _, hn, _⟩ := h
  obtain ⟨hm₆, hrle⟩ := h₂
  obtain ⟨P, hP⟩ := twoPointMatching hn
  obtain ⟨Q, hQ⟩ := noNewTwo hn
  let r := lam % 6
  let a := lam - m*r
  let i₀ : Fin m := ⟨0, by omega⟩
  let e (i : Fin m) := r + if i = i₀ then a else 0
  have htotal : m*r + a = lam := Nat.add_sub_of_le hrle
  have ha : a % 6 = 0 := by
    have hmprod : (m*r) % 6 = r := by rw [Nat.mul_mod, hm₆, one_mul]; simp [r]
    have hmod := congrArg (· % 6) htotal
    rw [Nat.add_mod, hmprod] at hmod
    change (r + a % 6) % 6 = r at hmod
    omega
  have hrbound : r ≤ m*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ m by omega)
  have hibound (i) : e i ≤ lam := by
    by_cases hi : i = i₀ <;> simp only [e, hi, if_true, if_false] <;> omega
  have hshort (i) : 6 * ((lam - e i)/6) = lam - e i := by
    have hmod : e i % 6 = r := by
      by_cases hi : i = i₀ <;> simp [e, hi, Nat.add_mod r a, ha, r]
    dsimp [r] at hmod
    have hb := hibound i
    omega
  have hsum : (∑ i, e i) = lam := by
    simp [e, Finset.sum_add_distrib, htotal]
  refine works_of_localFills (quota := fun i _ _ => e i)
    (fun i => e i • P + ((lam - e i)/6) • Q) ?_ (0 : Blocks (Fin 2)) ?_ ?_
  · intro i
    refine ⟨(hP.1.nsmul _).add (hQ.1.nsmul _), ?_⟩
    intro x y hxy
    rw [pairMultiplicity_add, pairMultiplicity_nsmul, pairMultiplicity_nsmul,
      hP.2 _ _ hxy, hQ.2 _ _ hxy]
    have hh := hshort i
    have hb := hibound i
    cases x <;> cases y <;> simp [localMultiplicity, Nat.mul_comm _ 6] <;> omega
  · simp [IsTripleSystem]
  · intro x y _
    simpa [pairMultiplicity] using hsum

private def center {m : ℕ} (i : Fin m) : Fin 4 := ⟨i.val % 4, by omega⟩

private def centerCount (m : ℕ) (v : Fin 4) : ℕ := ∑ i : Fin m, if center i = v then 1 else 0

private theorem balanced (m : ℕ) (v : Fin 4) : m/4 ≤ centerCount m v := by
  classical
  let f : Fin (m/4) ↪ Fin m :=
    ⟨fun i => ⟨4*i.val+v.val, by have := i.isLt; have := v.isLt; omega⟩, by
      intro a b h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change 4*a.val+v.val = 4*b.val+v.val at hh
      omega⟩
  unfold centerCount
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : Finset.univ.map f ⊆ Finset.univ.filter (fun i => center i = v) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    change (4*i.val + v.val) % 4 = v.val
    have := v.isLt
    omega
  simpa using Finset.card_le_card hsub

private theorem count_complement (m : ℕ) (x y : Fin 4) (hxy : x ≠ y) :
    (∑ v : Fin 4, if v ≠ x ∧ v ≠ y then centerCount m v else 0) +
    centerCount m x + centerCount m y = m := by
  have total : (∑ v, centerCount m v) = m := by
    unfold centerCount
    rw [Finset.sum_comm]
    simp
  rw [Fin.sum_univ_four] at total ⊢
  fin_cases x <;> fin_cases y <;> simp_all <;> omega

private theorem omit_pair (x y v : Fin 4) :
    pairMultiplicity ({Finset.univ.erase v} : Blocks (Fin 4)) x y =
      if v ≠ x ∧ v ≠ y then 1 else 0 := by
  have he : (x ≠ v ∧ y ≠ v) ↔ (v ≠ x ∧ v ≠ y) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [pairMultiplicity, Multiset.filter_singleton, Finset.mem_erase, Finset.mem_univ,
    and_true, he]
  split <;> simp_all

/-- Balanced centers attain size four, including when size two also works. -/
theorem works_four {m n lam : ℕ} (h : OpenClass m n lam) (h₄ : m ≤ 2*lam) :
    Works m n lam 4 := by
  obtain ⟨_, hm, hn, hl⟩ := h
  have hpar : (m : ℤ) % 2 = (lam : ℤ) % 2 := by
    have hm' : m % 2 = 1 := by omega
    have hl' : lam % 2 = 1 := by omega
    omega
  let delta : ℤ := ((lam : ℤ) - m)/2
  have hdelta : 2*delta = (lam : ℤ) - m := by dsimp [delta]; omega
  let c := centerCount m
  let d (v : Fin 4) : ℕ := ((c v : ℤ) + delta).toNat
  have hd (v) : (d v : ℤ) = (c v : ℤ) + delta := by
    have hb := balanced m v
    change m/4 ≤ c v at hb
    change ((↑(c v) + delta).toNat : ℤ) = (↑(c v) + delta)
    omega
  choose S hS using (fun v => fourPointStar hn v)
  obtain ⟨Q, hQ⟩ := noNewFour hn
  let N : Blocks (Fin 4) := ∑ v, d v • ({Finset.univ.erase v} : Blocks (Fin 4))
  refine works_of_localFills (quota := fun i => starQuota (center i))
    (fun i => S (center i) + ((lam-1)/2) • Q) ?_ N ?_ ?_
  · intro i
    refine ⟨(hS _).1.add (hQ.1.nsmul _), ?_⟩
    intro x y hxy
    rw [pairMultiplicity_add, pairMultiplicity_nsmul, (hS _).2 _ _ hxy, hQ.2 _ _ hxy]
    cases x <;> cases y <;> simp [localMultiplicity] <;> omega
  · apply isTripleSystem_sum
    intro v _
    apply IsTripleSystem.nsmul
    apply isTripleSystem_iff_mem.mpr
    intro b hb
    rw [Multiset.mem_singleton.mp hb, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  · intro x y hxy
    have hstars : (∑ i : Fin m, starQuota (center i) x y) = c x + c y := by
      simp only [starQuota, Finset.sum_add_distrib, c, centerCount]
    dsimp only [N]
    rw [hstars, pairMultiplicity_sum]
    simp_rw [pairMultiplicity_nsmul, omit_pair, mul_ite, mul_one, mul_zero]
    have hrest : (∑ v : Fin 4, if v ≠ x ∧ v ≠ y then c v else 0) + c x + c y = m :=
      count_complement m x y hxy
    rw [Fin.sum_univ_four] at hrest ⊢
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    have h3 := hd 3
    fin_cases x <;> fin_cases y <;> simp at hxy hrest ⊢ <;> omega

#print axioms works_two
#print axioms works_four

end SarvateZhang
