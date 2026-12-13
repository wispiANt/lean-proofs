module

public import SarvateZhang.StarCut
public import SarvateZhang.Cyclic
public import SarvateZhang.RoundRobin

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section

variable {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]

/-- The midpoint matching on a finite group with one point at infinity. -/
def midpointPartner (c : A) : Option A → Option A
  | none => some c
  | some x => if x = c then none else some (c + c - x)

theorem midpointPartner_involutive (c : A) : Function.Involutive (midpointPartner c) := by
  intro x
  rcases x with _ | x
  · simp [midpointPartner]
  · by_cases h : x = c
    · subst x
      simp [midpointPartner]
    · have hn : c + c - x ≠ c := by
        intro he
        apply h
        linear_combination -he
      have he : c + c - (c + c - x) = x := by abel
      simp [midpointPartner, h, hn, he]

theorem midpointPartner_ne (hd : Function.Injective (fun x : A => x + x)) (c : A) (x : Option A) :
    midpointPartner c x ≠ x := by
  rcases x with _ | x
  · simp [midpointPartner]
  · intro h
    by_cases hx : x = c
    · simp [midpointPartner, hx] at h
    · have he : c + c - x = x := by simpa [midpointPartner, hx] using h
      have hh : c + c = x + x := by linear_combination he
      exact hx (hd hh).symm

theorem midpointPartner_sum (hd : Function.Bijective (fun x : A => x + x))
    {x y : Option A} (hxy : x ≠ y) :
    (∑ c : A, (if midpointPartner c x = y then 1 else 0 : ℕ)) = 1 := by
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hxy rfl).elim
  · simp [midpointPartner]
  · simp [midpointPartner]
  · have hxy' : x ≠ y := fun h => hxy (congrArg some h)
    obtain ⟨c, hc⟩ := hd.2 (x + y)
    change c + c = x + y at hc
    have he (d : A) : midpointPartner d (some x) = some y ↔ d = c := by
      by_cases hx : x = d
      · subst d
        have hn : x ≠ c := by
          intro hc'
          apply hxy'
          rw [← hc'] at hc
          exact add_left_cancel hc
        simp [midpointPartner, hn]
      · simp only [midpointPartner, hx, ite_false, Option.some.injEq]
        constructor
        · intro hd'
          apply hd.1
          change d + d = c + c
          rw [hc]
          linear_combination hd'
        · rintro rfl
          linear_combination hc
    simp [he]

private theorem sum_finiteArc (a b x y : A) :
    (∑ c : A, MG.arc (some (c + a)) (some (c + b)) (some x) (some y)) =
      if b - a = y - x then 1 else 0 := by
  have he (c : A) : (x = c + a ∧ y = c + b) ↔ c = x - a ∧ b - a = y - x := by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linear_combination -h₁, by linear_combination h₁ - h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linear_combination -h₁, by linear_combination -h₁ - h₂⟩
  simp [MG.arc, Option.some.injEq, he, ite_and]

theorem sum_finiteEdge (a b x y : A) :
    (∑ c : A, MG.edge (some (c + a)) (some (c + b)) (some x) (some y)) =
      diffCount (b - a) x y := by
  have he : a - b = y - x ↔ b - a = x - y := by
    rw [← neg_sub b a, ← neg_sub x y, neg_inj]
  simp only [MG.edge, Pi.add_apply, Finset.sum_add_distrib, sum_finiteArc, diffCount, he]

theorem sum_infiniteEdge (a x : A) :
    (∑ c : A, MG.edge none (some (c + a)) none (some x)) = 1 := by
  have he (c : A) : x = c + a ↔ c = x - a := by constructor <;> intro h <;> linear_combination -h
  simp [MG.edge, MG.arc, he]

/-- Develop matching cuts over all midpoints and check their net change
against the full round-robin factorization. -/
theorem starPartition_of_cut_orbits {I : Type*} [Fintype I]
    {s k : ℕ} (hs : s % 2 = 0) (hsize : 4 ≤ s)
    (hcard : Fintype.card A + 1 = s)
    (hd : Function.Bijective (fun x : A => x + x))
    (center : I → A → Option A) (a : I → A → Option A)
    (hleft : ∀ i c, center i c ≠ a i c)
    (hright : ∀ i c, center i c ≠ midpointPartner c (a i c))
    (hbalance : ∀ {x y : Option A}, x ≠ y →
      Fintype.card I + (∑ i : I, ∑ c : A,
        (MG.edge (center i c) (a i c) x y + MG.edge (center i c) (midpointPartner c (a i c)) x y)) =
          k + (∑ i : I, ∑ c : A, MG.edge (a i c) (midpointPartner c (a i c)) x y)) :
    NewPairPartition k s (Fintype.card I * Fintype.card A) (· = .star) := by
  classical
  let e : Option A ≃ Fin s := Fintype.equivOfCardEq (by simpa using hcard)
  let p (c : A) (x : Fin s) := e (midpointPartner c (e.symm x))
  have hinv (c : A) : Function.Involutive (p c) := by
    intro x
    simp only [p, Equiv.symm_apply_apply, midpointPartner_involutive c _, Equiv.apply_symm_apply]
  have hfix (c : A) (x : Fin s) : p c x ≠ x := by
    intro h
    apply midpointPartner_ne hd.1 c (e.symm x)
    simpa [p] using congrArg e.symm h
  have htransport (x y a b : Option A) :
      MG.edge (e a) (e b) (e x) (e y) = MG.edge a b x y := by
    simp [MG.edge, MG.arc]
  choose M hM using fun (i : I) (c : A) =>
    exists_starCut hs hsize (p c) (hinv c) (hfix c) (e (center i c)) (e (a i c))
      (fun h => hleft i c (e.injective h))
      (fun h => hright i c (e.injective (by simpa [p] using h)))
  let U : Multiset (Alloc s) := (Finset.univ : Finset (I × A)).val.map (fun z => M z.1 z.2)
  refine ⟨U, 0, by simp [U, Fintype.card_prod], ?_, ?_, by simp [IsTripleSystem], ?_⟩
  · intro b hb
    obtain ⟨⟨i, c⟩, _, rfl⟩ := Multiset.mem_map.mp hb
    exact (hM i c).2.1
  · intro b hb
    obtain ⟨⟨i, c⟩, _, rfl⟩ := Multiset.mem_map.mp hb
    exact (hM i c).1
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hxy' : x ≠ y := fun h => hxy (congrArg e h)
    simp only [U, Multiset.map_map, Function.comp_def, pairMultiplicity, Multiset.filter_zero,
      Multiset.card_zero, add_zero]
    change (∑ z : I × A, (M z.1 z.2).mult (e x) (e y)) = k
    rw [Fintype.sum_prod_type]
    change (∑ i : I, ∑ c : A, (M i c).mult (e x) (e y)) = k
    have hp (i : I) (c : A) :
        (M i c).mult (e x) (e y) + MG.edge (a i c) (midpointPartner c (a i c)) x y =
          (if midpointPartner c x = y then 1 else 0) +
            (MG.edge (center i c) (a i c) x y + MG.edge (center i c) (midpointPartner c (a i c)) x y) := by
      simpa [p, htransport, add_assoc] using (hM i c).2.2 (e x) (e y)
    have htotal := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hp i c))
    simp only [Finset.sum_add_distrib, midpointPartner_sum hd hxy', Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at htotal
    have hb := hbalance hxy'
    simp only [Finset.sum_add_distrib] at hb
    omega

end

#print axioms midpointPartner_sum
#print axioms sum_finiteEdge

end SarvateZhang
