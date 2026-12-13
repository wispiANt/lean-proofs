module

public import SarvateZhang.MatchingLayers

@[expose] public section

namespace SarvateZhang

section
variable {A : Type*}

/-- One prism factor. The label r crosses to the paired old fiber, and
the other two labels are matched inside each fiber. -/
def prismPartner (p : A → A) (r : ZMod 3) (x : A × ZMod 3) : A × ZMod 3 :=
  if x.2 = r then (p x.1, x.2) else (x.1, -r - x.2)

private theorem prismLabel_other :
    ∀ r i : ZMod 3, i ≠ r → -r - i ≠ r ∧ -r - i ≠ i := by decide +kernel

theorem prismPartner_involutive (p : A → A) (hp : Function.Involutive p) (r : ZMod 3) :
    Function.Involutive (prismPartner p r) := by
  rintro ⟨x, i⟩
  by_cases h : i = r
  · simp [prismPartner, h, hp x]
  · simp [prismPartner, h, (prismLabel_other r i h).1]
    abel

theorem prismPartner_ne (p : A → A) (hp : ∀ x, p x ≠ x) (r : ZMod 3) (x : A × ZMod 3) :
    prismPartner p r x ≠ x := by
  obtain ⟨x, i⟩ := x
  by_cases h : i = r
  · simp [prismPartner, h, hp]
  · simp [prismPartner, h, (prismLabel_other r i h).2]

private theorem prismLabel_of_pair :
    ∀ i j : ZMod 3, i ≠ j → ∃! r, i ≠ r ∧ -r - i = j := by
  have hn : ∀ i j : ZMod 3, i ≠ j → i ≠ -i-j := by decide +kernel
  intro i j hij
  refine ⟨-i-j, ⟨hn i j hij, by abel⟩, ?_⟩
  intro r hr
  calc
    r = -i - (-r - i) := by abel
    _ = _ := by rw [hr.2]

theorem prismPartner_inside (p : A → A) (hp : ∀ x, p x ≠ x)
    (x : A) {i j : ZMod 3} (hij : i ≠ j) :
    ∃! r, prismPartner p r (x, i) = (x, j) := by
  have hiff (r : ZMod 3) :
      prismPartner p r (x, i) = (x, j) ↔ i ≠ r ∧ -r - i = j := by
    by_cases h : i = r <;> simp [prismPartner, h, hp]
  simpa only [hiff] using prismLabel_of_pair i j hij

theorem prismPartner_cross (p : A → A) {x y : A} (hxy : x ≠ y) (i j r : ZMod 3) :
    prismPartner p r (x, i) = (y, j) ↔ i = r ∧ p x = y ∧ i = j := by
  by_cases h : i = r <;> simp [prismPartner, h, hxy]

end

section
variable {A C : Type*} [LinearOrder A]

/-- The shift is added in the forward orientation of the old matching and
subtracted in the reverse orientation. -/
def shiftedPartner (p : A → A) (r : ZMod 3) (z : A × ZMod 3) : A × ZMod 3 :=
  (p z.1, z.2 + if z.1 < p z.1 then r else -r)

theorem shiftedPartner_ne (p : A → A) (hp : ∀ x, p x ≠ x)
    (r : ZMod 3) (z : A × ZMod 3) : shiftedPartner p r z ≠ z :=
  fun h => hp z.1 (congrArg Prod.fst h)

theorem shiftedPartner_involutive (p : A → A) (hi : Function.Involutive p)
    (hn : ∀ x, p x ≠ x) (r : ZMod 3) : Function.Involutive (shiftedPartner p r) := by
  rintro ⟨x, i⟩
  rcases (lt_or_gt_of_ne (Ne.symm (hn x))) with h | h
  · simp [shiftedPartner, hi x, h, not_lt_of_gt h]
    abel
  · simp [shiftedPartner, hi x, h, not_lt_of_gt h]
    abel

/-- Three distinguished colors replace one unshifted old color. -/
def PrismColor (c₀ : C) :=
  ZMod 3 ⊕ {j : C × ZMod 3 // j ≠ (c₀, 0)}

def prismFactor (p : C → A → A) (c₀ : C) : PrismColor c₀ → A × ZMod 3 → A × ZMod 3
  | .inl r => prismPartner (p c₀) r
  | .inr j => shiftedPartner (p j.val.1) j.val.2

/-- Lift a one-factorization to fibers of size three. The distinguished
prism colors each contain one edge of every fiber triangle. -/
theorem prismFactorization (p : C → A → A) (c₀ : C)
    (hi : ∀ c, Function.Involutive (p c)) (hn : ∀ c x, p c x ≠ x)
    (hc : ∀ x y, x ≠ y → ∃! c, p c x = y) :
    (∀ c : PrismColor c₀, Function.Involutive (prismFactor p c₀ c)) ∧
    (∀ (c : PrismColor c₀) x, prismFactor p c₀ c x ≠ x) ∧
    (∀ x y, x ≠ y → ∃! c : PrismColor c₀, prismFactor p c₀ c x = y) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro (r | ⟨⟨c, r⟩, _⟩)
    · exact prismPartner_involutive _ (hi c₀) r
    · exact shiftedPartner_involutive _ (hi c) (hn c) r
  · rintro (r | ⟨⟨c, r⟩, _⟩)
    · exact prismPartner_ne _ (hn c₀) r
    · exact shiftedPartner_ne _ (hn c) r
  · rintro ⟨x, i⟩ ⟨y, j⟩ hne
    by_cases hxy : x = y
    · subst y
      have hij : i ≠ j := fun h => hne (congrArg (x, ·) h)
      obtain ⟨r, hr, huniq⟩ := prismPartner_inside (p c₀) (hn c₀) x hij
      refine ⟨.inl r, hr, ?_⟩
      rintro (r' | ⟨⟨c, r'⟩, _⟩) hh
      · exact congrArg Sum.inl (huniq r' hh)
      · exact (hn c x (congrArg Prod.fst hh)).elim
    · obtain ⟨c, hcx, hcu⟩ := hc x y hxy
      let r := if x < y then j - i else i - j
      have hshift (c' : C) (r' : ZMod 3) :
          shiftedPartner (p c') r' (x, i) = (y, j) ↔ c' = c ∧ r' = r := by
        constructor
        · intro hh
          have hc' := hcu c' (congrArg Prod.fst hh)
          subst c'
          have hj := congrArg Prod.snd hh
          change i + (if x < p c x then r' else -r') = j at hj
          rw [hcx] at hj
          by_cases h : x < y
          · simp only [r, h, ite_true] at hj ⊢
            exact ⟨trivial, by
              calc r' = i + r' - i := by abel
                   _ = _ := by rw [hj]⟩
          · simp only [r, h, ite_false] at hj ⊢
            exact ⟨trivial, by
              calc r' = i - (i + -r') := by abel
                   _ = _ := by rw [hj]⟩
        · rintro ⟨rfl, rfl⟩
          simp only [shiftedPartner, hcx]
          congr 1
          by_cases h : x < y <;> simp only [r, h, ite_true, ite_false] <;> abel
      have hzero : r = 0 ↔ i = j := by
        dsimp [r]
        split <;> simp [sub_eq_zero, eq_comm]
      by_cases hspecial : (c, r) = (c₀, 0)
      · have hc0 : c = c₀ := congrArg Prod.fst hspecial
        have hij := hzero.mp (congrArg Prod.snd hspecial)
        have hp0 : p c₀ x = y := hc0 ▸ hcx
        refine ⟨.inl i, (prismPartner_cross _ hxy i j i).mpr ⟨rfl, hp0, hij⟩, ?_⟩
        rintro (r' | ⟨⟨c', r'⟩, hother⟩) hh
        · exact congrArg Sum.inl ((prismPartner_cross _ hxy i j r').mp hh).1.symm
        · obtain ⟨hc', hr'⟩ := (hshift c' r').mp hh
          exact (hother ((Prod.ext hc' hr').trans hspecial)).elim
      · refine ⟨.inr ⟨(c, r), hspecial⟩, (hshift c r).mpr ⟨rfl, rfl⟩, ?_⟩
        rintro (r' | ⟨⟨c', r'⟩, _⟩) hh
        · obtain ⟨_, hc0, hij⟩ := (prismPartner_cross _ hxy i j r').mp hh
          exact (hspecial (Prod.ext (hcu _ hc0).symm (hzero.mpr hij))).elim
        · obtain ⟨hc', hr'⟩ := (hshift c' r').mp hh
          exact congrArg Sum.inr (Subtype.ext (Prod.ext hc' hr'))

end

#print axioms prismPartner_inside
#print axioms prismPartner_cross
#print axioms prismFactorization

end SarvateZhang
