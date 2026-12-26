module

public import FranklWangUniform.Models
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

namespace FranklWangUniform

open Finset
open scoped FinsetFamily

variable {n d k : ℕ} {F : Family n}

/-- The three-union condition on complementary families. -/
def ThreeUnion (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, (A ∪ B ∪ C).card ≤ n - 2

theorem compl_threeUnion_iff (hn : 2 ≤ n) : ThreeUnion Fᶜˢ ↔ ThreeWise F := by
  simp only [ThreeUnion, ThreeWise, forall_mem_compls]
  constructor <;> intro h A hA B hB C hC
  · have hh := h A hA B hB C hC
    rw [← compl_inter, ← compl_inter, card_compl, Fintype.card_fin] at hh
    have hh' := card_le_univ (A ∩ B ∩ C)
    simp only [Fintype.card_fin] at hh'
    omega
  · have hh := h A hA B hB C hC
    rw [← compl_inter, ← compl_inter, card_compl, Fintype.card_fin]
    omega

theorem compl_uniform (hu : Uniform k F) : Uniform (n - k) Fᶜˢ := by
  intro A hA
  rw [mem_compls] at hA
  have h := mem_layer.mp (hu hA)
  rw [card_compl, Fintype.card_fin] at h
  have hle := card_le_univ A
  simp only [Fintype.card_fin] at hle
  exact mem_layer.mpr (by omega)

theorem fullLayer_shadow_bound (hd : 1 ≤ d) (hdm : d ≤ k) (hkn : k ≤ n)
    (hu : Uniform d F) (hc : k.choose d ≤ F.card) :
    k.choose (d - 1) ≤ (shadow F).card := by
  simpa using kruskal_katona_lovasz_form hd hdm hkn
    (show (F : Set (Finset (Fin n))).Sized d from fun _ hA => mem_layer.mp (hu hA)) hc

/-- The strict full-layer equality case needed in the first lift below the endpoint. -/
def FullLayerShadowEquality : Prop :=
  ∀ {n d m} {F : Family n}, 2 ≤ d → d ≤ m → m ≤ n → Uniform d F →
    F.card = m.choose d → (shadow F).card = m.choose (d - 1) →
    ∃ D : Finset (Fin n), D.card = m ∧ F = D.powersetCard d

def oldPoints (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  A.map Fin.castSuccEmb

def withNewPoint (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (oldPoints A)

/-- Retain all old members and adjoin the fresh point to every shadow member. -/
def lift (F : Family n) : Family (n + 1) :=
  F.image oldPoints ∪ (shadow F).image withNewPoint

private theorem last_notMem_oldPoints (A : Finset (Fin n)) : Fin.last n ∉ oldPoints A := by
  simp only [oldPoints, mem_map, not_exists, not_and]
  intro x _ h
  have hv := congrArg Fin.val h
  simp at hv
  omega

private theorem oldPoints_injective : Function.Injective (@oldPoints n) := by
  intro A B h
  exact (map_injective Fin.castSuccEmb) h

private theorem withNewPoint_injective : Function.Injective (@withNewPoint n) := by
  intro A B h
  apply oldPoints_injective
  simpa [withNewPoint, erase_insert (last_notMem_oldPoints A),
    erase_insert (last_notMem_oldPoints B)] using congrArg (fun X => X.erase (Fin.last n)) h

theorem lift_card : (lift F).card = F.card + (shadow F).card := by
  have hd : Disjoint (F.image oldPoints) ((shadow F).image withNewPoint) := by
    rw [disjoint_left]
    intro X hx hy
    obtain ⟨A, _, rfl⟩ := mem_image.mp hx
    obtain ⟨B, _, he⟩ := mem_image.mp hy
    exact last_notMem_oldPoints A (he ▸ mem_insert_self _ _)
  rw [lift, card_union_of_disjoint hd, card_image_of_injective _ oldPoints_injective,
    card_image_of_injective _ withNewPoint_injective]

theorem lift_uniform (hu : Uniform d F) : Uniform d (lift F) := by
  intro X hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    simpa [oldPoints] using hu hA
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
    obtain ⟨A, hA, _, hr⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hB
    apply mem_layer.mpr
    rw [withNewPoint, card_insert_of_notMem (last_notMem_oldPoints B), oldPoints, card_map,
      ← hr]
    exact mem_layer.mp (hu hA)

private theorem lift_subset (hX : X ∈ lift F) :
    ∃ A ∈ F, X ⊆ withNewPoint A := by
  rcases mem_union.mp hX with hX | hX
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    exact ⟨A, hA, subset_insert _ _⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    obtain ⟨A, hA, hBA⟩ := exists_subset_of_mem_shadow hB
    exact ⟨A, hA, insert_subset_insert _ (map_subset_map.mpr hBA)⟩

theorem lift_threeUnion (hn : 2 ≤ n) (hF : ThreeUnion F) : ThreeUnion (lift F) := by
  intro X hX Y hY Z hZ
  obtain ⟨A, hA, hXA⟩ := lift_subset hX
  obtain ⟨B, hB, hYB⟩ := lift_subset hY
  obtain ⟨C, hC, hZC⟩ := lift_subset hZ
  have hs : X ∪ Y ∪ Z ⊆ withNewPoint (A ∪ B ∪ C) := by
    have hm (P Q : Finset (Fin n)) (hPQ : P ⊆ Q) :
        withNewPoint P ⊆ withNewPoint Q := insert_subset_insert _ (map_subset_map.mpr hPQ)
    exact union_subset (union_subset (hXA.trans (hm _ _ (subset_union_left.trans subset_union_left)))
      (hYB.trans (hm _ _ (subset_union_right.trans subset_union_left))))
      (hZC.trans (hm _ _ subset_union_right))
  have hcard := card_le_card hs
  rw [withNewPoint, card_insert_of_notMem (last_notMem_oldPoints _), oldPoints, card_map] at hcard
  have := hF A hA B hB C hC
  omega


private theorem lift_pascal (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (n + 1 - 2).choose d = (n - 2).choose (d - 1) + (n - 2).choose d := by
  have hd' : d - 1 + 1 = d := by omega
  have hn' : n - 2 + 1 = n + 1 - 2 := by omega
  simpa only [hd', hn'] using Nat.choose_succ_succ' (n - 2) (d - 1)

/-- Any strict excess over the star size propagates through an individual lift. -/
theorem lift_strict_excess (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hn : 2 ≤ n)
    (hu : Uniform d F) (hc : (n - 2).choose d < F.card) :
    (n + 1 - 2).choose d < (lift F).card := by
  have hs := fullLayer_shadow_bound hd hdn (by omega : n - 2 ≤ n) hu hc.le
  rw [lift_card, lift_pascal hd hn]
  omega

/-- If equality persists under the first lift, the original family is a full layer. -/
theorem fullLayer_of_first_lift (kk : FullLayerShadowEquality)
    (hd : 2 ≤ d) (hdn : d ≤ n - 2) (hn : 2 ≤ n) (hu : Uniform d F)
    (hc : F.card = (n - 2).choose d)
    (hLift : (lift F).card ≤ (n + 1 - 2).choose d) :
    ∃ D : Finset (Fin n), D.card = n - 2 ∧ F = D.powersetCard d := by
  have hs := fullLayer_shadow_bound (by omega : 1 ≤ d) hdn (by omega : n - 2 ≤ n) hu hc.ge
  rw [lift_card, lift_pascal (by omega) hn, hc] at hLift
  exact kk hd hdn (by omega) hu hc (by omega)

/-- A bound in the larger dimension implies the bound in every smaller dimension
at the same complementary rank. -/
theorem bound_of_larger_dimension {m : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n - 2) (hnm : n ≤ m)
    (hb : ∀ {H : Family m}, Uniform d H → ThreeUnion H → H.card ≤ (m - 2).choose d)
    (hu : Uniform d F) (hi : ThreeUnion F) :
    F.card ≤ (n - 2).choose d := by
  induction hnm with
  | refl => exact hb hu hi
  | @step m hnm ih =>
    apply ih
    intro H hU hI
    by_contra! hExc
    have hm : 2 ≤ m := hn.trans hnm
    have hdm := hdn.trans (Nat.sub_le_sub_right hnm 2)
    exact (not_lt_of_ge (hb (lift_uniform hU) (lift_threeUnion hm hI)))
      (lift_strict_excess hd hdm hm hU hExc)

end FranklWangUniform
