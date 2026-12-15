module

public import FoucaudHenning.Basic

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Restrict a family of subsets of S to at most F.card - 1 coordinates,
keeping the prescribed coordinates P₀, so that restriction stays injective
on the family. -/
theorem project_family (S P₀ : Finset V) (F : Finset (Finset V))
    (sub : P₀ ⊆ S) (bounded : ∀ T ∈ F, T ⊆ S) (zero : ∅ ∈ F)
    (sing : ∀ b ∈ P₀, {b} ∈ F) :
    ∃ L : Finset V, P₀ ⊆ L ∧ L ⊆ S ∧ L.card + 1 ≤ F.card ∧
      Set.InjOn (fun T => T ∩ L) (F : Set (Finset V)) := by
  let im := fun L : Finset V => F.image (fun T => T ∩ L)
  let ok := fun L : Finset V => P₀ ⊆ L ∧ L ⊆ S ∧ L.card + 1 ≤ (im L).card
  have start : ok P₀ := by
    refine ⟨Subset.rfl, sub, ?_⟩
    let f := fun x : V => ({x} : Finset V)
    have h : insert ∅ (P₀.image f) ⊆ im P₀ := by
      intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact mem_image.mpr ⟨∅, zero, by simp⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hT
      exact mem_image.mpr ⟨{b}, sing b hb, inter_eq_left.mpr (singleton_subset_iff.mpr hb)⟩
    have e : ∅ ∉ P₀.image f := by simp [f]
    have hi : Function.Injective f := by intro x y; simp [f]
    simpa only [card_insert_of_notMem e, card_image_of_injective _ hi] using card_le_card h
  obtain ⟨L, hL, mx⟩ := exists_max_image (univ.filter ok) card
    ⟨P₀, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨p, l, n⟩ := (mem_filter.mp hL).2
  refine ⟨L, p, l, n.trans card_image_le, ?_⟩
  intro A ha B hb same
  change A ∩ L = B ∩ L at same
  by_contra ne
  have diff : ∃ z ∈ S, ¬(z ∈ A ↔ z ∈ B) := by
    by_contra! h
    exact ne (Finset.ext fun z => ⟨fun hz => (h z (bounded A ha hz)).mp hz,
      fun hz => (h z (bounded B hb hz)).mpr hz⟩)
  obtain ⟨z, hz, dz⟩ := diff
  have nz : z ∉ L := by
    intro h
    apply dz
    simpa [h] using (show z ∈ A ∩ L ↔ z ∈ B ∩ L from same ▸ Iff.rfl)
  let U := insert z L
  have le : L ⊆ U := subset_insert _ _
  have cut (T : Finset V) : T ∩ U ∩ L = T ∩ L := by
    rw [inter_assoc, inter_eq_right.mpr le]
  have cover : im L ⊆ (im U).image (fun T => T ∩ L) := by
    intro T h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨C ∩ U, mem_image_of_mem _ hc, cut C⟩
  have neq : A ∩ U ≠ B ∩ U := by
    intro e
    apply dz
    simpa [U] using (show z ∈ A ∩ U ↔ z ∈ B ∩ U from e ▸ Iff.rfl)
  have g := growth (fun T => T ∩ L) cover
    (show A ∩ U ∈ im U from mem_image_of_mem _ ha)
    (show B ∩ U ∈ im U from mem_image_of_mem _ hb) neq (by rw [cut, cut, same])
  have cu : U.card = L.card + 1 := card_insert_of_notMem nz
  have h := mx U (mem_filter.mpr ⟨mem_univ _, p.trans le, insert_subset hz l, by omega⟩)
  omega

theorem project {S : Finset V} (td : TD G S) :
    ∃ L : Finset V, P G S ⊆ L ∧ L ⊆ S ∧ L.card ≤ k G S ∧
      (∀ x ∉ S, ∃ y ∈ L, G.Adj x y) ∧
      ∀ x ∉ S, ∀ y ∉ S, tr G L x = tr G L y → tr G S x = tr G S y := by
  let F := insert ∅ (patterns G S)
  have bd : ∀ T ∈ F, T ⊆ S := by
    intro T h
    rcases mem_insert.mp h with rfl | h
    · exact empty_subset _
    obtain ⟨x, _, rfl⟩ := (mem_patterns G).mp h
    exact filter_subset _ _
  have sing : ∀ b ∈ P G S, {b} ∈ F :=
    fun _ h => mem_insert_of_mem (mem_filter.mp h).2
  obtain ⟨L, p, l, n, inj⟩ := project_family S (P G S) F (P_sub G S)
    bd (mem_insert_self _ _) sing
  have mem (x : V) (hx : x ∉ S) : tr G S x ∈ F :=
    mem_insert_of_mem ((mem_patterns G).mpr ⟨x,hx,rfl⟩)
  have c : F.card ≤ k G S + 1 := card_insert_le _ _
  refine ⟨L,p,l,by omega,?_,?_⟩
  · intro x hx
    by_contra! bad
    have e : tr G L x = ∅ := by
      ext y
      simp only [mem_tr, notMem_empty, iff_false]
      exact fun a => bad y a.1 a.2
    have z : tr G S x = ∅ := inj (mem x hx) (mem_insert_self _ _) (by
      dsimp only; rw [restrict_tr G l, e, empty_inter])
    obtain ⟨y,hy,a⟩ := td x
    exact notMem_empty y (z ▸ (mem_tr G).mpr ⟨hy,a⟩)
  · intro x hx y hy e
    exact inj (mem x hx) (mem y hy) (by dsimp only; rw [restrict_tr G l, restrict_tr G l, e])

end FoucaudHenning
