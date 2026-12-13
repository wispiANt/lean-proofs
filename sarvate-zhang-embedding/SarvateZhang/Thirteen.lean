module

public import SarvateZhang.ConsGlue
public import SarvateZhang.LowerBounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

private def doubleQuota (a b x y : Fin 8) : ℕ :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2 else 0

/-- The consecutive triangles removed from the first two difference classes. -/
private def nearTriangles (n : ℕ) [NeZero n] : List (Finset (Fin n ⊕ Fin 8)) :=
  let tri (a b c : ℕ) : Finset (Fin n ⊕ Fin 8) :=
    {.inl (Fin.ofNat n a), .inl (Fin.ofNat n b), .inl (Fin.ofNat n c)}
  [tri (n-2) (n-1) 0, tri 0 1 2] ++
    (List.range ((n-5)/3)).map (fun i => tri (3*i+3) (3*i+4) (3*i+5))

/-- Cyclic mixed triples restricted to the surviving starts of a difference class. -/
private def survivingClass {n : ℕ} [NeZero n] (d : Fin n) (x : Fin 8)
    (keep : Fin n → Bool) : List (Finset (Fin n ⊕ Fin 8)) :=
  ((List.finRange n).filter keep).map (fun i => {.inl i, .inl (i+d), .inr x})

/-- The first two difference classes minus the edges of the consecutive triangles. -/
private def nearResidual (n : ℕ) [NeZero n] (x : Fin 8) : List (Finset (Fin n ⊕ Fin 8)) :=
  survivingClass 1 x (fun i => i.val % 3 == 2) ++ survivingClass 2 x (fun i => i.val % 3 != 0)

/-- Develop the long-class removals twice; use the remaining three classes twice each. -/
private def doubleBase (n : ℕ) [NeZero n] (d e f : Fin n) (rem : List (Fin n × Fin n)) :
    Blocks (Fin n ⊕ Fin 8) :=
  let long : List (Finset (Fin n ⊕ Fin 8)) := rem.flatMap (fun (a,b) =>
    (List.finRange n).map (fun i => {.inl i, .inl (i+a), .inl (i+b)}))
  let twice := nearTriangles n ++ long ++ [{.inl 0, .inr 0, .inr 1}]
  let whole (d : Fin n) (x : Fin 8) := survivingClass d x (fun _ => true)
  ↑(twice ++ twice ++ nearResidual n 0 ++ nearResidual n 1 ++
    whole d 2 ++ whole d 3 ++ whole e 4 ++ whole e 5 ++ whole f 6 ++ whole f 7)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem double11 : IsLocalFill 2 (doubleQuota 0 1) (doubleBase 11 3 4 5 []) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

-- Check triple sizes separately, then certify one row of pair multiplicities
-- at a time. Each closed row gets its own kernel-checked decision proof.
private theorem double17 : IsLocalFill 2 (doubleQuota 0 1) (doubleBase 17 5 6 8 [(3,7)]) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> intro x <;> fin_cases x <;> decide +kernel

private theorem double23 : IsLocalFill 2 (doubleQuota 0 1) (doubleBase 23 8 9 10 [(3,7),(5,11)]) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> intro x <;> fin_cases x <;> decide +kernel

private theorem double29 : IsLocalFill 2 (doubleQuota 0 1)
    (doubleBase 29 10 13 14 [(3,7),(5,11),(8,17)]) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> intro x <;> fin_cases x <;> decide +kernel

private theorem canonicalDouble {n : ℕ} (hm : n % 6 = 5) (hn : 11 ≤ n) :
    ∃ A : Blocks (Fin n ⊕ Fin 8), IsLocalFill 2 (doubleQuota 0 1) A := by
  rcases (show n = 11 ∨ n = 17 ∨ n = 23 ∨ n = 29 ∨ 35 ≤ n from by omega) with
    rfl | rfl | rfl | rfl | hl
  · exact ⟨_, double11⟩
  · exact ⟨_, double17⟩
  · exact ⟨_, double23⟩
  · exact ⟨_, double29⟩
  · exact oneHoleTransfer (t := n-11) double11 (by omega) (by omega) (by omega) (by omega)

private theorem doubleFill {n : ℕ} (hm : n % 6 = 5) (hn : 11 ≤ n)
    (a b : Fin 8) (hab : a ≠ b) :
    ∃ A : Blocks (Fin n ⊕ Fin 8), IsLocalFill 2 (doubleQuota a b) A := by
  obtain ⟨B, hB⟩ := canonicalDouble hm hn
  let p := Equiv.swap (0 : Fin 8) a
  have hp : p 0 = a := Equiv.swap_apply_left _ _
  have ha : p 1 ≠ a := fun h => (by decide : (1 : Fin 8) ≠ 0) (p.injective (h.trans hp.symm))
  let e := p.trans (Equiv.swap (p 1) b)
  have e0 : e 0 = a := by
    change Equiv.swap (p 1) b (p 0) = a
    rw [hp, Equiv.swap_apply_of_ne_of_ne ha.symm hab]
  have e1 : e 1 = b := Equiv.swap_apply_left _ _
  let E : (Fin n ⊕ Fin 8) ≃ Fin n ⊕ Fin 8 := Equiv.sumCongr (Equiv.refl _) e
  refine ⟨B.map (Finset.map E.toEmbedding), (isTripleSystem_map _ _).2 hB.1, ?_⟩
  intro x y hxy
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  rw [show E x = E.toEmbedding x from rfl, show E y = E.toEmbedding y from rfl,
    pairMultiplicity_map, hB.2 _ _ (fun h => hxy (congrArg E h))]
  cases x <;> cases y <;> try rfl
  change doubleQuota 0 1 _ _ = doubleQuota a b _ _
  simp [doubleQuota, ← e0, ← e1, e.injective.eq_iff]

/-- The seven nonzero translations of the three-bit vertex labels give the factors. -/
private def mate (i : Fin 13) (x : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (x.val ^^^ (1 + (i.val+1)/2))

private def matchingQuota (i : Fin 13) (x y : Fin 8) : ℕ := if mate i x = y then 1 else 0

private theorem mates_involutive : ∀ i, Function.Involutive (mate i) := by
  unfold Function.Involutive
  decide +kernel

private theorem mates_fixedFree : ∀ i x, mate i x ≠ x := by decide +kernel

/-- The four pairs of the first factor are 01, 23, 45, 67. The first eight
triangles decompose its complement; the last two triangles are used twice. -/
private def newTriangles : Blocks (Fin 8) :=
  ↑([{0,2,4}, {1,3,5}, {0,3,6}, {1,2,7}, {0,5,7}, {1,4,6}, {2,5,6}, {3,4,7},
    {0,1,2}, {0,1,2}, {3,4,5}, {3,4,5}] : List (Finset (Fin 8)))

private theorem newTriangles_valid : IsTripleSystem newTriangles := by
  unfold IsTripleSystem
  rw [← Multiset.card_eq_zero]
  decide +kernel

/-- One slot for every edge not in the two extra triangles, plus the first factor. -/
private def slots : List (Fin 8 × Fin 8) :=
  [(0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7),
   (2,3), (2,4), (2,5), (2,6), (2,7), (3,6), (3,7), (4,6), (4,7), (5,6), (5,7), (6,7),
   (0,1), (2,3), (4,5), (6,7)]

private def slot (i : Fin 13) (j : Fin 2) : Fin 8 × Fin 8 :=
  slots[2*i.val+j.val]'(by
    have hi := i.isLt
    have hj := j.isLt
    change 2*i.val+j.val < 26
    omega)

private theorem slot_distinct : ∀ i j, (slot i j).1 ≠ (slot i j).2 := by decide +kernel

private def slotQuota (i : Fin 13) (j : Fin 2) := doubleQuota (slot i j).1 (slot i j).2

private def groupQuota (i : Fin 13) (x y : Fin 8) : ℕ :=
  matchingQuota i x y + slotQuota i 0 x y + slotQuota i 1 x y

private theorem new_budget : ∀ x y : Fin 8, x ≠ y →
    (∑ i : Fin 13, groupQuota i x y) + pairMultiplicity newTriangles x y = 5 := by
  decide +kernel

/-- Each of the thirteen groups takes one matching and two double slots. -/
theorem works_thirteen_groups_index_five {n : ℕ} (hm : n % 6 = 5) (hn : 11 ≤ n) :
    Works 13 n 5 8 := by
  choose P hP using (fun i => oneMatching hm (s := 8) (by omega) hn
    (mate i) (mates_involutive i) (mates_fixedFree i))
  choose Q hQ using (fun i j => doubleFill hm hn (slot i j).1 (slot i j).2 (slot_distinct i j))
  refine works_of_localFills (quota := groupQuota) (fun i => P i + Q i 0 + Q i 1) ?_
    newTriangles newTriangles_valid new_budget
  intro i
  refine ⟨((hP i).1.add (hQ i 0).1).add (hQ i 1).1, ?_⟩
  intro x y hxy
  rw [pairMultiplicity_add, pairMultiplicity_add, (hP i).2 _ _ hxy,
    (hQ i 0).2 _ _ hxy, (hQ i 1).2 _ _ hxy]
  cases x <;> cases y <;> rfl

theorem thirteen_groups_index_five' {n : ℕ} (h : OpenClass 13 n 5) (hn : 11 ≤ n) :
    IsMinimum 13 n 5 8 := by
  refine ⟨works_thirteen_groups_index_five h.2.2.1 hn, ?_⟩
  intro s hs
  change Works 13 n 5 s at hs
  change 8 ≤ s
  have hr := (works_extra_residues h hs).2 (by decide)
  by_contra! hlt
  have he : s = 2 ∨ s = 4 := by omega
  rcases he with rfl | rfl
  · have ht := (two_point_necessary h hs).2
    omega
  · have ht := four_point_necessary h hs
    omega

#print axioms doubleFill
#print axioms works_thirteen_groups_index_five
#print axioms thirteen_groups_index_five'

end SarvateZhang
