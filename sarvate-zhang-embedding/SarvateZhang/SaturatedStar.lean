module

public import SarvateZhang.StarCutOrbits

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem sum_bool_nat (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  simp

private theorem midpointPartner_offset {A : Type*} [CommRing A] [DecidableEq A]
    (c a : A) (ha : a ≠ 0) :
    midpointPartner c (some (c + a)) = some (c - a) := by
  have hn : c + a ≠ c := fun h => ha (add_left_cancel (h.trans (add_zero c).symm))
  simp only [midpointPartner, hn, ite_false, Option.some.injEq]
  abel

private theorem sum_diffCount_doubled {q : ℕ} [NeZero q] (hodd : q % 2 = 1)
    {x y : ZMod q} (hxy : x ≠ y) :
    (∑ d ∈ Finset.Icc 1 ((q - 1) / 2), diffCount ((d : ZMod q) + d) x y) = 1 := by
  let f : ZMod q →+ ZMod q :=
    { toFun := fun z => z + z
      map_zero' := by simp
      map_add' := fun _ _ => by abel }
  let e := AddEquiv.ofBijective f (zmod_double_bijective (by rw [Nat.odd_iff]; exact hodd))
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  have hne : u ≠ v := fun h => hxy (congrArg e h)
  conv_rhs => rw [← sum_diffCount_odd hodd hne]
  apply Finset.sum_congr rfl
  intro d _
  change diffCount (e (d : ZMod q)) (e u) (e v) = _
  simp only [diffCount, ← e.map_sub, EmbeddingLike.apply_eq_iff_eq]

/-- The saturated star layer with s(s - 1) allocations at index s + 2.
The ordinary cuts spend one offset per unsigned difference and two cuts
correct the incidences at infinity. -/
theorem starPartition_saturated {s : ℕ} (hs : s % 2 = 0) (hs10 : 10 ≤ s) :
    NewPairPartition (s + 2) s (s * (s - 1)) (· = .star) := by
  let q := s - 1
  have hq : 9 ≤ q := by omega
  have hodd : q % 2 = 1 := by omega
  letI : NeZero q := ⟨by omega⟩
  let D := Finset.Icc 1 ((q - 1) / 2)
  let I := (D × Bool) ⊕ Bool
  have hcD : D.card = (q - 1) / 2 := by simp [D, Nat.card_Icc]
  have hcI : Fintype.card I = q + 1 := by simp [I, hcD, Fintype.card_prod]; omega
  let offset : I → ZMod q
    | .inl (a, _) => (a.val : ZMod q)
    | .inr false => 1
    | .inr true => 2
  let center (i : I) (c : ZMod q) : Option (ZMod q) :=
    match i with
    | .inl _ => some c
    | .inr false => some (c + 3)
    | .inr true => none
  let left (i : I) (c : ZMod q) := some (c + offset i)
  let right (i : I) (c : ZMod q) := some (c - offset i)
  have hne (i : I) : offset i ≠ 0 := by
    rcases i with ⟨a, bit⟩ | bit
    · exact zmod_natCast_ne_zero (Finset.mem_Icc.mp a.property).1
        (by have := (Finset.mem_Icc.mp a.property).2; omega)
    · cases bit
      · simpa only [offset, Nat.cast_one] using
          zmod_natCast_ne_zero (by decide : 1 ≤ 1) (by omega : 1 < q)
      · simpa only [offset, Nat.cast_ofNat] using
          zmod_natCast_ne_zero (by decide : 1 ≤ 2) (by omega : 2 < q)
  have hl (i : I) (c : ZMod q) : center i c ≠ left i c := by
    rcases i with ⟨a, bit⟩ | bit
    · intro he
      have hv := add_left_cancel ((add_zero c).trans (Option.some.inj he))
      exact hne (.inl (a, bit)) hv.symm
    · cases bit
      · intro he
        have hv : (3 : ZMod q) = 1 := add_left_cancel (Option.some.inj he)
        have hh := congrArg ZMod.val hv
        rw [ZMod.val_ofNat, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega : 3 < q)] at hh
        omega
      · simp [center, left]
  have hr (i : I) (c : ZMod q) : center i c ≠ right i c := by
    rcases i with ⟨a, bit⟩ | bit
    · intro he
      exact hne (.inl (a, bit)) (by have h := Option.some.inj he; change c = c - offset (.inl (a, bit)) at h; linear_combination h)
    · cases bit
      · intro he
        have h : c + 3 = c - 1 := Option.some.inj he
        have hz : (4 : ZMod q) = 0 := by linear_combination h
        exact zmod_natCast_ne_zero (by decide : 1 ≤ 4) (by omega : 4 < q) hz
      · simp [center, right]
  have hp (i : I) (c : ZMod q) : midpointPartner c (left i c) = right i c :=
    midpointPartner_offset c (offset i) (hne i)
  have hcq : Fintype.card (ZMod q) + 1 = s := by rw [ZMod.card]; omega
  have h := starPartition_of_cut_orbits hs (by omega) hcq
    (zmod_double_bijective (by rw [Nat.odd_iff]; exact hodd)) center left hl (fun i c => hp i c ▸ hr i c)
    (k := s + 2)
  rw [hcI, ZMod.card, show q + 1 = s by omega] at h
  apply h
  intro x y hxy
  have hsplit (f : I → ℕ) : (∑ i, f i) =
      (∑ a : D, (f (.inl (a, false)) + f (.inl (a, true)))) +
      f (.inr false) + f (.inr true) := by
    change (∑ i : (D × Bool) ⊕ Bool, f i) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sum_bool_nat, add_assoc]
  simp only [hp, hcI, hsplit, Finset.sum_add_distrib]
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hxy rfl).elim
  · have hf (a b : ZMod q) : MG.edge (some a) (some b) none (some y) = 0 := by
      simp [MG.edge, MG.arc]
    simp [center, left, right, offset, sub_eq_add_neg, hf, sum_infiniteEdge]
  · have hf (a b : ZMod q) : MG.edge (some a) (some b) (some x) none = 0 := by
      simp [MG.edge, MG.arc]
    have hi (a : ZMod q) :
        (∑ c : ZMod q, MG.edge none (some (c + a)) (some x) none) = 1 := by
      simpa only [MG.edge_swap none _ (some x) none] using sum_infiniteEdge a x
    simp [center, left, right, offset, sub_eq_add_neg, hf, hi]
  · have hn : x ≠ y := fun he => hxy (congrArg some he)
    have hzero (a : ZMod q) : MG.edge none (some a) (some x) (some y) = 0 := by
      simp [MG.edge, MG.arc]
    have hfirst (a : ZMod q) :
        (∑ c : ZMod q, MG.edge (some c) (some (c + a)) (some x) (some y)) = diffCount a x y := by
      simpa using sum_finiteEdge 0 a x y
    have hbase : (∑ d : D, diffCount (d.val : ZMod q) x y) = 1 := by
      exact (Finset.sum_attach D _).trans (sum_diffCount_odd hodd hn)
    have hdouble : (∑ d : D, diffCount ((d.val : ZMod q) + d.val) x y) = 1 := by
      exact (Finset.sum_attach D _).trans (sum_diffCount_doubled hodd hn)
    have hsign (a : ZMod q) : -a + -a = -(a + a) := by abel
    have h₁ : (1 : ZMod q) + -3 = -2 := by ring
    have h₂ : -(1 : ZMod q) + -3 = -4 := by ring
    have h₃ : -(1 : ZMod q) + -1 = -2 := by ring
    have h₄ : -(2 : ZMod q) + -2 = -4 := by ring
    simp only [center, left, right, offset, sub_eq_add_neg, hzero, Finset.sum_const_zero,
      sum_finiteEdge, hfirst, hsign, h₁, h₂, h₃, h₄, diffCount_neg,
      Finset.sum_add_distrib, hbase, hdouble, add_zero, zero_add]
    rw [show (1 : ZMod q) + 1 = 2 by ring, show (2 : ZMod q) + 2 = 4 by ring]
    omega

#print axioms starPartition_saturated

end SarvateZhang
