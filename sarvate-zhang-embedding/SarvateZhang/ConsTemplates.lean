module

public import SarvateZhang.ConsLocal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

/-- On distinct pairs this counts one incidence exactly on a spoke. The sum
form also makes it possible to sum quotas over the centers. -/
def starQuota (c x y : Fin 4) : ℕ := (if c = x then 1 else 0) + (if c = y then 1 else 0)

private def starThree (c : Fin 4) : Blocks (Fin 3 ⊕ Fin 4) :=
  let leaf (i : Fin 3) : Fin 4 := c + ⟨i.val+1, by omega⟩
  let L : List (Finset (Fin 3 ⊕ Fin 4)) := (List.finRange 3).flatMap fun i =>
    [{.inr c, .inl i, .inr (leaf i)}, {.inr (leaf i), .inl (i+1), .inl (i+2)}]
  L

private def starFive (c : Fin 4) : Blocks (Fin 5 ⊕ Fin 4) :=
  let hub (i : Fin 3) : Fin 5 := ⟨i.val, by omega⟩
  let leaf (i : Fin 3) : Fin 4 := c + ⟨i.val+1, by omega⟩
  let L : List (Finset (Fin 5 ⊕ Fin 4)) :=
    [{.inl 0, .inl 1, .inl 2}, {.inr c, .inl 3, .inl 4}] ++
    (List.finRange 3).flatMap fun i =>
    [{.inr c, .inl (hub i), .inr (leaf i)},
     {.inr (leaf i), .inl 3, .inl (hub (i+1))},
     {.inr (leaf i), .inl 4, .inl (hub (i+2))}]
  L

set_option maxRecDepth 4096 in
private theorem starThree_valid : ∀ c, IsLocalFill 1 (starQuota c) (starThree c) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem starFive_valid : ∀ c, IsLocalFill 1 (starQuota c) (starFive c) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

/-- A star with arbitrary prescribed center. -/
theorem fourPointStar {n : ℕ} (hn : n % 6 = 5) (c : Fin 4) :
    ∃ B : Blocks (Fin n ⊕ Fin 4), IsLocalFill 1 (starQuota c) B := by
  by_cases h : n = 5
  · subst n
    exact ⟨_, starFive_valid c⟩
  · exact oneHoleTransfer (t := n-3) (starThree_valid c)
      (by omega) (by omega) (by omega) (by omega)

private def cyclicMixed {n s : ℕ} [NeZero n] (d : Fin n) (x : Fin s) :
    Blocks (Fin n ⊕ Fin s) :=
  let L : List (Finset (Fin n ⊕ Fin s)) :=
    (List.finRange n).map fun i => {.inl i, .inl (i+d), .inr x}
  L

private def cyclic013 {s : ℕ} : Blocks (Fin 11 ⊕ Fin s) :=
  let L : List (Finset (Fin 11 ⊕ Fin s)) :=
    (List.finRange 11).map fun i => {.inl i, .inl (i+1), .inl (i+3)}
  L

private def cyclicThree {n : ℕ} [NeZero n] : Blocks (Fin n ⊕ Fin 2) :=
  let L : List (Finset (Fin n ⊕ Fin 2)) :=
    (List.finRange (n/2)).flatMap fun d => (List.finRange n).map fun i =>
    let step : Fin n := Fin.ofNat n (d.val+1)
    {.inl (i-step), .inl i, .inl (i+step)}
  L

private def noNewFourBase {n : ℕ} [NeZero n] (d e : Fin n) : Blocks (Fin n ⊕ Fin 4) :=
  cyclicMixed d 0 + cyclicMixed e 1 + cyclicMixed d 2 + cyclicMixed e 3

private def noNewTwoBase {n : ℕ} [NeZero n] (d e : Fin n) : Blocks (Fin n ⊕ Fin 2) :=
  3 • cyclicMixed d 0 + 3 • cyclicMixed e 1 + cyclicThree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cyclicFourFive : IsLocalFill 2 (fun _ _ => 0) (noNewFourBase (n := 5) 1 2) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cyclicFourEleven : IsLocalFill 2 (fun _ _ => 0)
    (noNewFourBase (n := 11) 4 5 + 2 • cyclic013) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cyclicTwoFive : IsLocalFill 6 (fun _ _ => 0) (noNewTwoBase (n := 5) 1 2) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cyclicTwoEleven : IsLocalFill 6 (fun _ _ => 0)
    (noNewTwoBase (n := 11) 4 5 + 3 • cyclic013) := by
  unfold IsLocalFill IsTripleSystem pairMultiplicity
  simp only [← Multiset.card_eq_zero, Sum.forall]
  decide +kernel

/-- The empty index-two layer: four new points and no new pairs. -/
theorem noNewFour {n : ℕ} (hn : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 4), IsLocalFill 2 (fun _ _ => 0) B := by
  by_cases h : n = 5
  · subst n; exact ⟨_, cyclicFourFive⟩
  by_cases h' : n = 11
  · subst n; exact ⟨_, cyclicFourEleven⟩
  · exact oneHoleTransfer (t := n-5) cyclicFourFive (by omega) (by omega) (by omega) (by omega)

/-- The empty index-six layer: two new points and no new pairs. -/
theorem noNewTwo {n : ℕ} (hn : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 2), IsLocalFill 6 (fun _ _ => 0) B := by
  by_cases h : n = 5
  · subst n; exact ⟨_, cyclicTwoFive⟩
  by_cases h' : n = 11
  · subst n; exact ⟨_, cyclicTwoEleven⟩
  · exact oneHoleTransfer (t := n-5) cyclicTwoFive (by omega) (by omega) (by omega) (by omega)

#print axioms fourPointStar
#print axioms noNewFour
#print axioms noNewTwo

end SarvateZhang
