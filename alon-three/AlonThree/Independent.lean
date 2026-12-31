module

public import AlonThree.Amplify

@[expose] public section

/-!
# Finite independent erasures

A trial can retain auxiliary randomness. Only its erased set is observed.
The probability of erasing every member of a given set is specified exactly.
-/

namespace AlonThree
open Finset

structure Trial (V : Type) [DecidableEq V] (p : ℝ) where
  Ω : Type
  [fin : Fintype Ω]
  [dec : DecidableEq Ω]
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  erased : Ω → Finset V
  cover : ∀ E : Finset V, (∑ i with E ⊆ erased i, w i) = p^E.card

namespace Trial
open Amplify

attribute [instance] fin dec

variable {p : ℝ}

noncomputable def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem coin_total (p : ℝ) : ∑ b, coin p b = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

/-- A separate Boolean choice for each site. -/
noncomputable def bernoulli (V : Type) [Fintype V] [DecidableEq V]
    (hp : 0 ≤ p) (hp' : p ≤ 1) : Trial V p where
  Ω := V → Bool
  w := weight fun _ => coin p
  nonneg := weight_nonneg (by
    intro _ b
    cases b
    · exact sub_nonneg.mpr hp'
    · exact hp)
  total := weight_total (fun _ => coin_total p)
  erased i := univ.filter fun v => i v = true
  cover := by
    intro E
    let A := fun v => if v ∈ E then ({true} : Finset Bool) else univ
    have eq : (univ.filter fun i : V → Bool => E ⊆ univ.filter fun v => i v = true) =
        rect A := by
      ext i
      rw [mem_rect,mem_filter]
      constructor
      · rintro ⟨_,h⟩ v
        by_cases hv : v ∈ E
        · simpa [A,hv] using (mem_filter.mp (h hv)).2
        · simp [A,hv]
      · intro h
        refine ⟨mem_univ _, fun v hv => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simpa [A,hv] using h v
    rw [eq,rect_mass]
    have localMass (v : V) : ∑ b ∈ A v, coin p b = if v ∈ E then p else 1 := by
      by_cases hv : v ∈ E
      · simp [A,hv,coin]
      · simpa [A,hv] using coin_total p
    simp_rw [localMass]
    rw [← prod_filter]
    simp

@[simp] theorem mem_bernoulli {V : Type} [Fintype V] [DecidableEq V]
    (hp : 0 ≤ p) (hp' : p ≤ 1) (i : V → Bool) (v : V) :
    v ∈ (bernoulli V hp hp').erased i ↔ i v = true := by
  simp [bernoulli]

/-- Independent copies indexed by C. An outcome is a function assigning
one original trial outcome to every coordinate. -/
noncomputable def product (C : Type) [Fintype C] [DecidableEq C]
    {V : Type} [Fintype V] [DecidableEq V] (t : Trial V p) : Trial (C × V) p where
  Ω := C → t.Ω
  w := weight fun _ => t.w
  nonneg := weight_nonneg fun _ => t.nonneg
  total := weight_total fun _ => t.total
  erased i := univ.filter fun z => z.2 ∈ t.erased (i z.1)
  cover := by
    intro E
    let F := fun c => univ.filter fun v => (c,v) ∈ E
    let A := fun c => univ.filter fun j => F c ⊆ t.erased j
    have eq : (univ.filter fun i : C → t.Ω =>
        E ⊆ univ.filter fun z => z.2 ∈ t.erased (i z.1)) = rect A := by
      ext i
      rw [mem_rect,mem_filter]
      constructor
      · rintro ⟨_,h⟩ c
        exact mem_filter.mpr ⟨mem_univ _,fun v hv =>
          (mem_filter.mp (h (mem_filter.mp hv).2)).2⟩
      · intro h
        refine ⟨mem_univ _, ?_⟩
        rintro ⟨c,v⟩ hv
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h c)).2
          (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
    have count : E.card = ∑ c, (F c).card := by
      rw [card_eq_sum_card_fiberwise (show (E : Set (C × V)).MapsTo Prod.fst
        (univ : Finset C) from fun _ _ => mem_univ _)]
      refine sum_congr rfl fun c _ => ?_
      symm
      apply card_bij (fun v _ => (c,v))
      · exact fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩
      · exact fun _ _ _ _ h => congrArg Prod.snd h
      · rintro ⟨a,v⟩ h
        obtain ⟨hv,rfl⟩ := mem_filter.mp h
        exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    rw [eq,rect_mass,count,← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun c _ => t.cover (F c)

@[simp] theorem mem_product {C V : Type} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (t : Trial V p) (i : C → t.Ω) (c : C) (v : V) :
    (c,v) ∈ (product C t).erased i ↔ v ∈ t.erased (i c) := by
  simp [product]

end Trial
end AlonThree
