module

public import AlonThree.Block

@[expose] public section

/-! Counting an occupied target against its sender. -/
namespace AlonThree

variable {V : Type*} {C : Type*} {color : V → Fin 3} {mark : V → Option (Fin 4)}
  {I : Finset V} {j : Fin 4}

/-- A selected target of any color precludes a report if the sender
conflicts with it across colors. This includes targets in the same unit. -/
theorem no_report (t : Fin 3)
    (h : ∀ v ∈ I, mark v = some j → color v = t) : ¬ Reports color mark I j := by
  rintro ⟨x, hx, y, hy, hne, hmx, hmy⟩
  exact hne ((h x hx hmx).trans (h y hy hmy).symm)

/-- The selected sites in different blocks may conflict only across colors.
Nevertheless a single assignment satisfies every reported assertion.
The relation records the bit and Boolean value asserted by each site. -/
theorem decode_assertions {U : Type*} (col : U → Fin 3) (chosen : Finset U)
    (asserts : U → C → Bool → Prop)
    (consistent : ∀ x ∈ chosen, ∀ y ∈ chosen, ∀ b,
      asserts x b true → asserts y b false → col x = col y) :
    ∃ a : C → Bool, ∀ b t, ∀ x ∈ chosen, ∀ y ∈ chosen,
      col x ≠ col y → asserts x b t → asserts y b t → a b = t := by
  classical
  refine ⟨fun b => decide (∃ z ∈ chosen, asserts z b true), ?_⟩
  intro b t x hx y hy hne hxt hyt
  cases t with
  | true => exact decide_eq_true ⟨x, hx, hxt⟩
  | false =>
    apply decide_eq_false
    rintro ⟨z, hz, hzt⟩
    exact hne ((consistent z hz x hx b hzt hxt).symm.trans (consistent z hz y hy b hzt hyt))

/-- A false clause cannot report a literal. When the star is also blocked
by an occupied target the whole block is silent. -/
theorem silent_false {truth : Fin 3 → Prop}
    (hfalse : ∀ k, ¬ truth k)
    (hreported : ∀ k : Fin 3, Reports color mark I k.succ → truth k)
    (hstar : ¬ Reports color mark I 0) : Silent color mark I := by
  intro j
  refine Fin.cases hstar ?_ j
  exact fun k hk => hfalse k (hreported k hk)

variable [Fintype V] {G : SimpleGraph V} {s L loss D : ℕ}

/-- A set of silent indices pays an additive loss, with no natural subtraction. -/
theorem Block.silent_cost (B : Block V G s L loss) (sets : Fin D → Finset V)
    (hind : ∀ d, G.IsIndepSet (sets d)) (F : Finset (Fin D))
    (hsil : ∀ d ∈ F, Silent B.color B.mark (sets d)) :
    (∑ d, (sets d).card) + F.card * loss ≤ D * s := by
  have h : ∀ d, (sets d).card + (if d ∈ F then loss else 0) ≤ s := by
    intro d
    split
    · exact B.silent _ (hind d) (hsil d ‹_›)
    · simpa using B.cap _ (hind d)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun d _ => h d)
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter] using hh

/-- Old cap if no assigned location is occupied, and the silence charge
otherwise. The bound on F is the integer form of the tester budget. -/
theorem Block.charge (B : Block V G s L loss) (sets : Fin D → Finset V)
    (hind : ∀ d, G.IsIndepSet (sets d)) (k x exterior occupied : ℕ)
    (hk : D * s ≤ k) (hx : exterior ≤ x) (ho : occupied ≤ D)
    (hold : (∑ d, (sets d).card) + exterior ≤ k)
    (hpaid : 0 < occupied → ∃ F : Finset (Fin D), x + D ≤ F.card * loss ∧
      ∀ d ∈ F, Silent B.color B.mark (sets d)) :
    (∑ d, (sets d).card) + exterior + occupied ≤ k := by
  by_cases h : 0 < occupied
  · obtain ⟨F, hF, hs⟩ := hpaid h
    have := B.silent_cost sets hind F hs
    omega
  · omega

/-- Overlap between retained units is harmless. -/
theorem cover_cap {U : Type*} [DecidableEq U] (selected : Finset U)
    (retained : Finset C) (counted : C → Finset U) (k : ℕ)
    (cover : selected ⊆ retained.biUnion counted)
    (cap : ∀ c ∈ retained, (counted c).card ≤ k) :
    selected.card ≤ retained.card * k := by
  calc
    _ ≤ (retained.biUnion counted).card := Finset.card_le_card cover
    _ ≤ ∑ c ∈ retained, (counted c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ retained, k := Finset.sum_le_sum cap
    _ = _ := by simp

end AlonThree
