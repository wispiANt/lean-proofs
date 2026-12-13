module

public import SarvateZhang.StarCutOrbits

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section

variable {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]

/-- The translations that preserve the residue of each vertex. -/
def residueShifts (p : A →+ ZMod 3) : Finset A :=
  Finset.univ.filter fun t => p t = 0

theorem sum_residueShift_eq (p : A →+ ZMod 3) (a x : A) :
    (∑ t ∈ residueShifts p, (if t+a = x then 1 else 0 : ℕ)) = if p x = p a then 1 else 0 := by
  have he (t : A) : t + a = x ↔ t = x - a := eq_sub_iff_add_eq.symm
  simp only [he, Finset.sum_ite_eq', residueShifts, Finset.mem_filter, Finset.mem_univ, true_and]
  apply if_congr ?_ rfl rfl
  exact (congrArg (· = 0) (p.map_sub x a)).to_iff.trans sub_eq_zero

private theorem residue_finiteArc (p : A →+ ZMod 3) (a b x y : A) :
    (∑ t ∈ residueShifts p, MG.arc (some (t+a)) (some (t+b)) (some x) (some y)) =
      if p (x+y) = p (a+b) ∧ b-a = y-x then 1 else 0 := by
  have he (t : A) : (x = t+a ∧ y = t+b) ↔ t+a = x ∧ b-a = y-x := by
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hx.symm, by linear_combination hx-hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨hx.symm, by linear_combination -hx-hy⟩
  have he' (x y a b : ZMod 3) (h : b-a = y-x) : x+y = a+b ↔ x = a := by
    have hfinite : ∀ x y a b : ZMod 3, b-a = y-x → (x+y = a+b ↔ x=a) := by decide
    exact hfinite x y a b h
  simp only [MG.arc, Option.some.injEq, he]
  by_cases h : b-a = y-x
  · have hh : p b - p a = p y - p x := (p.map_sub b a).symm.trans ((congrArg p h).trans (p.map_sub y x))
    simp only [h, and_true, sum_residueShift_eq, map_add, he' _ _ _ _ hh]
  · simp [h]

theorem sum_residueFiniteEdge (p : A →+ ZMod 3) (a b x y : A) :
    (∑ t ∈ residueShifts p, MG.edge (some (t+a)) (some (t+b)) (some x) (some y)) =
      if p (x+y) = p (a+b) then diffCount (b-a) x y else 0 := by
  have he : a-b = y-x ↔ b-a = x-y := by rw [← neg_sub b a, ← neg_sub x y, neg_inj]
  simp only [MG.edge, Pi.add_apply, Finset.sum_add_distrib, residue_finiteArc, add_comm b a, he,
    diffCount]
  by_cases h : p x + p y = p a + p b <;> simp [h]

theorem sum_residueInfiniteEdge (p : A →+ ZMod 3) (a x : A) :
    (∑ t ∈ residueShifts p, MG.edge none (some (t+a)) none (some x)) =
      if p x = p a then 1 else 0 := by
  simpa [MG.edge, MG.arc, eq_comm (a := x)] using sum_residueShift_eq p a x

/-- The number of baseline matchings hitting a finite pair in a residue orbit. -/
theorem sum_residueMidpointFinite (p : A →+ ZMod 3)
    (hd : Function.Bijective (fun z : A => z+z)) (i x y : A) (hxy : x ≠ y) :
    (∑ t ∈ residueShifts p, (if midpointPartner (t+i) (some x) = some y then 1 else 0 : ℕ)) =
      if p (x+y) = p (i+i) then 1 else 0 := by
  obtain ⟨c,hc⟩ := hd.2 (x+y)
  change c+c = x+y at hc
  have hcne : x ≠ c := by
    intro h
    apply hxy
    rwa [← h, add_right_inj] at hc
  have he (z : A) : midpointPartner z (some x) = some y ↔ z = c := by
    by_cases h : x = z
    · simp [midpointPartner, h, show z ≠ c from h ▸ hcne]
    · rw [midpointPartner, ite_eq_right h, Option.some.injEq]
      exact ⟨fun he => hd.1 (by linear_combination he - hc), fun he => by linear_combination hc + 2*he⟩
  simp only [he, sum_residueShift_eq, ← hc, map_add]
  have hh : ∀ a b : ZMod 3, a + a = b + b ↔ a = b := by decide
  simp only [hh]

theorem sum_residueMidpointInfinite (p : A →+ ZMod 3) (i x : A) :
    (∑ t ∈ residueShifts p, (if midpointPartner (t+i) none = some x then 1 else 0 : ℕ)) =
      if p x = p i then 1 else 0 := by
  simp only [midpointPartner, Option.some.injEq, sum_residueShift_eq]

end

/-- Assemble star cuts over any finite family of prescribed midpoints. -/
theorem starPartition_of_prescribed_cuts {A I : Type*} [CommRing A] [Fintype A]
    [DecidableEq A] [Fintype I] {s k : ℕ} (hs : s % 2 = 0) (hsize : 4 ≤ s)
    (hcard : Fintype.card A + 1 = s) (hd : Function.Injective (fun x : A => x+x))
    (mid : I → A) (center a : I → Option A)
    (hleft : ∀ i, center i ≠ a i) (hright : ∀ i, center i ≠ midpointPartner (mid i) (a i))
    (hb : ∀ {x y : Option A}, x ≠ y →
      Finset.univ.sum (fun i : I => (if midpointPartner (mid i) x = y then (1 : ℕ) else 0) +
        MG.edge (center i) (a i) x y + MG.edge (center i) (midpointPartner (mid i) (a i)) x y) =
      k + Finset.univ.sum (fun i : I => MG.edge (a i) (midpointPartner (mid i) (a i)) x y)) :
    NewPairPartition k s (Fintype.card I) (· = .star) := by
  let e : Option A ≃ Fin s := Fintype.equivOfCardEq (by simpa using hcard)
  let p (i : I) (x : Fin s) := e (midpointPartner (mid i) (e.symm x))
  have hinv (i : I) : Function.Involutive (p i) := by
    intro x
    simp only [p, Equiv.symm_apply_apply, midpointPartner_involutive (mid i) _, Equiv.apply_symm_apply]
  have hfix (i : I) (x : Fin s) : p i x ≠ x := by
    intro h
    apply midpointPartner_ne hd (mid i) (e.symm x)
    simpa [p] using congrArg e.symm h
  have htransport (x y a b : Option A) : MG.edge (e a) (e b) (e x) (e y) = MG.edge a b x y := by
    simp [MG.edge, MG.arc]
  choose M hM using fun i => exists_starCut hs hsize (p i) (hinv i) (hfix i)
    (e (center i)) (e (a i)) (fun h => hleft i (e.injective h))
    (fun h => hright i (e.injective (by simpa [p] using h)))
  let U : Multiset (Alloc s) := (Finset.univ : Finset I).val.map M
  refine ⟨U, 0, by simp [U], ?_, ?_, by simp [IsTripleSystem], ?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (hM i).2.1
  · intro b hb
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (hM i).1
  · intro x y hxy
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [U, Multiset.map_map, Function.comp_def, pairMultiplicity, Multiset.filter_zero,
      Multiset.card_zero, add_zero]
    change (∑ i, (M i).mult (e x) (e y)) = k
    have he (i : I) : (M i).mult (e x) (e y) + MG.edge (a i) (midpointPartner (mid i) (a i)) x y =
        (if midpointPartner (mid i) x = y then 1 else 0) +
          MG.edge (center i) (a i) x y + MG.edge (center i) (midpointPartner (mid i) (a i)) x y := by
      simpa [p, htransport, add_assoc] using (hM i).2.2 (e x) (e y)
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib, hb (fun h => hxy (congrArg e h))] at hsum
    omega

#print axioms starPartition_of_prescribed_cuts

end SarvateZhang
