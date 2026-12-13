module

public import SarvateZhang.Alloc
public import SarvateZhang.RoundRobin
public import SarvateZhang.EmptyLayer
public import SarvateZhang.GlueAlloc

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Assemble matching allocations and triangles from their pair counts. -/
theorem matchingPartition_with_triangles {s k : ℕ} (hs : s % 2 = 0)
    (p : Fin k → Fin s → Fin s)
    (hne : ∀ c x, p c x ≠ x) (hinv : ∀ c x, p c (p c x) = x)
    (T : Blocks (Fin s)) (hT : IsTripleSystem T)
    (hc : ∀ x y, x ≠ y →
      (∑ c, (if p c x = y then 1 else 0 : ℕ)) + pairMultiplicity T x y = 1) :
    NewPairPartition 1 s k (· = .matching) := by
  classical
  let empty : Fin Shape.matching.start ↪ Fin s :=
    ⟨Fin.elim0, fun x => Fin.elim0 x⟩
  have hr (x : Fin s) : x ∉ Set.range empty := by
    rintro ⟨i, _⟩
    exact Fin.elim0 i
  have hex (c : Fin k) : ∃ a : Alloc s, a.shape = .matching ∧ a.Valid ∧
      ∀ x y, a.mult x y = if p c x = y then 1 else 0 := by
    obtain ⟨a, hsh, hv, _, hm⟩ := Alloc.exists_of_partner .matching
      ⟨hs, Nat.zero_le _⟩ empty (p c) (fun x _ => ⟨hr _, hne c x, hinv c x⟩)
    exact ⟨a, hsh, hv, fun x => hm x (hr x)⟩
  choose a ha using hex
  let A : Multiset (Alloc s) := (Finset.univ : Finset (Fin k)).val.map a
  have hmem : ∀ b ∈ A, ∃ c, a c = b := by
    intro b hb
    obtain ⟨c, _, he⟩ := Multiset.mem_map.mp hb
    exact ⟨c, he⟩
  refine ⟨A, T, by simp [A], ?_, ?_, hT, ?_⟩
  · intro b hb
    obtain ⟨c, rfl⟩ := hmem b hb
    exact (ha c).1
  · intro b hb
    obtain ⟨c, rfl⟩ := hmem b hb
    exact (ha c).2.1
  · intro x y hxy
    simp only [A, Multiset.map_map, Function.comp_def]
    change (∑ i : Fin k, (a i).mult x y) + pairMultiplicity T x y = 1
    simpa only [fun i => (ha i).2.2 x y] using hc x y hxy

theorem matchingPartition_of_partners {s k : ℕ} (hs : s % 2 = 0)
    (p : Fin k → Fin s → Fin s)
    (hne : ∀ c x, p c x ≠ x) (hinv : ∀ c x, p c (p c x) = x)
    (hc : ∀ x y, x ≠ y → ∃! c, p c x = y) :
    NewPairPartition 1 s k (· = .matching) := by
  apply matchingPartition_with_triangles hs p hne hinv 0 (by simp [IsTripleSystem])
  intro x y hxy
  obtain ⟨c, hp, hu⟩ := hc x y hxy
  have hiff (i : Fin k) : p i x = y ↔ i = c :=
    ⟨fun hi => hu i hi, fun hi => hi.symm ▸ hp⟩
  simp [hiff, pairMultiplicity]

/-- Each round-robin color gives a fixed-point-free involution, with a
unique color on each distinct pair. -/
theorem roundRobinPartners {s : ℕ} (hs : s % 2 = 0) (hs2 : 2 ≤ s) :
    ∃ p : Fin (s - 1) → Fin s → Fin s, (∀ c x, p c x ≠ x) ∧
      (∀ c x, p c (p c x) = x) ∧ (∀ x y, x ≠ y → ∃! c, p c x = y) := by
  classical
  let : NeZero (s - 1) := ⟨by omega⟩
  let e : Option (ZMod (s - 1)) ≃ Fin s := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, ZMod.card, Fintype.card_fin]
    omega)
  let f : Fin (s - 1) ≃ ZMod (s - 1) := (ZMod.finEquiv _).toEquiv
  let d := zmod_double_bijective (n := s - 1) (by rw [Nat.odd_iff]; omega)
  let color (x y : Fin s) : Fin (s - 1) :=
    f.symm (roundRobinColor d (e.symm x) (e.symm y))
  have hsymm (x y) : color x y = color y x := by
    simp only [color, roundRobinColor_comm d (e.symm x) (e.symm y)]
  have hex (c) (x : Fin s) : ∃! y, y ≠ x ∧ color x y = c := by
    obtain ⟨z, ⟨hz, hc⟩, hu⟩ := roundRobin_factorization d (e.symm x) (f c)
    refine ⟨e z, ⟨fun he => hz (by simpa using congrArg e.symm he), ?_⟩, ?_⟩
    · simp [color, hc]
    · intro y ⟨hy, hyc⟩
      apply e.symm.injective
      simp only [Equiv.symm_apply_apply]
      apply hu
      exact ⟨fun he => hy (e.symm.injective he), by
        simpa [color] using congrArg f hyc⟩
  let p (c) (x : Fin s) := Classical.choose (hex c x).exists
  have hne (c) (x) : p c x ≠ x := (Classical.choose_spec (hex c x).exists).1
  have hpc (c) (x) : color x (p c x) = c := (Classical.choose_spec (hex c x).exists).2
  have huniq (c) (x y) (hy : y ≠ x) (hcy : color x y = c) : p c x = y :=
    ExistsUnique.unique (hex c x) ⟨hne c x, hpc c x⟩ ⟨hy, hcy⟩
  refine ⟨p, hne, ?_, ?_⟩
  · intro c x
    exact huniq c (p c x) x (Ne.symm (hne c x)) ((hsymm ..).trans (hpc c x))
  · intro x y hxy
    exact ⟨color x y, huniq _ _ _ hxy.symm rfl, fun c hc => by simpa [hc] using (hpc c x).symm⟩

/-- An ordinary round-robin layer has s - 1 matching allocations. -/
theorem matchingPartition_roundRobin {s : ℕ} (hs : s % 2 = 0) (hs2 : 2 ≤ s) :
    NewPairPartition 1 s (s - 1) (· = .matching) := by
  obtain ⟨p, hn, hi, hc⟩ := roundRobinPartners hs hs2
  exact matchingPartition_of_partners hs p hn hi hc

/-- Fill any matching allocation at index congruent to one modulo six. -/
theorem matchingFill_mod_one {s n lam : ℕ} (hs : s % 6 = 2) (hs8 : 8 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 3 ≤ n) (hlam : lam % 6 = 1)
    {a : Alloc s} (ha : a.Valid) (hshape : a.shape = .matching) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill lam a.mult B := by
  obtain ⟨p, hp, hne, hmult⟩ := Alloc.matching_involution ha hshape
  obtain ⟨A, hA⟩ := oneMatching hn hs hsize p hp hne
  obtain ⟨E, hE⟩ := emptyLayer_two hs hs8 hn hsize
  refine ⟨A + (lam / 6) • E, hA.add (hE.nsmul (lam / 6)) (by omega) ?_⟩
  intro x y
  simp [hmult]

/-- The matching allocation gluing step, with all fills at the actual index. -/
theorem works_of_matchingPartition {s n m lam : ℕ} (hs : s % 6 = 2) (hs8 : 8 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 3 ≤ n) (hlam : lam % 6 = 1)
    (hP : NewPairPartition lam s m (· = .matching)) : Works m n lam s :=
  works_of_alloc hP (fun _ ha hshape => matchingFill_mod_one hs hs8 hn hsize hlam ha hshape)

/-- Use j reduced layers of s - 7 allocations and lam - j ordinary layers. -/
theorem matchingPartition_of_reduced_layer {s lam j : ℕ} (hs : s % 2 = 0) (hs7 : 7 ≤ s)
    (hj : j ≤ lam) (reduced : NewPairPartition 1 s (s - 7) (· = .matching)) :
    NewPairPartition lam s ((lam - j) * (s - 1) + j * (s - 7)) (· = .matching) := by
  have h := ((matchingPartition_roundRobin hs (by omega)).nsmul (lam - j)).add (reduced.nsmul j)
  exact h.cast (by omega) rfl

#print axioms matchingPartition_roundRobin
#print axioms matchingFill_mod_one
#print axioms matchingPartition_of_reduced_layer

end SarvateZhang
