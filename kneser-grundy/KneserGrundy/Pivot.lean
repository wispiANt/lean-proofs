module

public import KneserGrundy.Pairing
import all KneserGrundy.Pairing
public import KneserGrundy.Shadow
public import Mathlib.Combinatorics.Colex

/-! # Leading coordinates of spaces in the exterior power -/

@[expose] public noncomputable section

namespace KneserGrundy.Pivot

open exteriorPower Finset Module Submodule

variable {n k l : ℕ} {C : Type} [LinearOrder C]

abbrev Pt (n : ℕ) := Finset (Fin n)
abbrev D (n k : ℕ) := ↥(Set.powersetCard (Fin n) k)
abbrev V (n : ℕ) := Fin n → ℚ
abbrev E (n k : ℕ) := ↥(⋀[ℚ]^k (V n))

def e (n k : ℕ) : Basis (D n k) ℚ (E n k) := (Pi.basisFun ℚ (Fin n)).exteriorPower k

def indices (k : ℕ) (L : Finset (Pt n)) : Finset (D n k) :=
  univ.filter fun s => s.val ∈ L

@[simp] theorem mem_indices (L : Finset (Pt n)) (s : D n k) :
    s ∈ indices k L ↔ s.val ∈ L := by simp [indices]

theorem card_indices {L : Finset (Pt n)} (h : ∀ s ∈ L, s.card = k) :
    (indices k L).card = L.card := by
  have he : (indices k L).image Subtype.val = L := by
    ext a
    exact ⟨fun ha => by
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_indices _ _).mp hb, fun ha =>
        mem_image.mpr ⟨⟨a,h a ha⟩, (mem_indices _ _).mpr ha, rfl⟩⟩
  exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card he)

def space (k : ℕ) (L : Finset (Pt n)) : Submodule ℚ (E n k) :=
  span ℚ (e n k '' (indices k L : Set (D n k)))

def moved (k : ℕ) (L : Finset (Pt n)) (g : V n →ₗ[ℚ] V n) : Submodule ℚ (E n k) :=
  (space k L).map (exteriorPower.map k g)

theorem moved_dim {L : Finset (Pt n)} (h : ∀ s ∈ L, s.card = k)
    {g : V n →ₗ[ℚ] V n} (hg : Function.Injective g) :
    finrank ℚ (moved k L g) = L.card := by
  rw [moved, space, map_span, Set.image_image, Set.image_eq_range]
  have H := ((e n k).linearIndependent.map' (exteriorPower.map k g)
    (LinearMap.ker_eq_bot.mpr (map_injective_field hg))).comp
      (fun s : ↥(indices k L) => s.val) Subtype.val_injective
  exact (finrank_span_eq_card H).trans ((Fintype.card_coe _).trans (card_indices h))

def Leads (f : Pt n → C) (x : E n k) (a : D n k) : Prop :=
  (e n k).repr x a ≠ 0 ∧ ∀ b : D n k, f b.val < f a.val → (e n k).repr x b = 0

def pivots (f : Pt n → C) (W : Submodule ℚ (E n k)) : Finset (D n k) := by
  classical
  exact univ.filter fun a => ∃ x ∈ W, Leads f x a

@[simp] theorem mem_pivots (f : Pt n → C) (W : Submodule ℚ (E n k)) (a : D n k) :
    a ∈ pivots f W ↔ ∃ x ∈ W, Leads f x a := by
  classical
  simp [pivots]

theorem card_pivots (f : Pt n → C) (hf : Function.Injective f)
    (W : Submodule ℚ (E n k)) : (pivots f W).card = finrank ℚ W := by
  classical
  let I := ↥(pivots f W)
  let p : I → Pt n := fun i => i.val.val
  let : LinearOrder I := LinearOrder.lift' (fun i => OrderDual.toDual (f (p i)))
    (fun _ _ h => Subtype.ext (Subtype.ext (hf h)))
  let T : I → W →ₗ[ℚ] ℚ := fun i => ((e n k).coord i.val).comp W.subtype
  rw [← Fintype.card_coe]
  apply le_antisymm
  · have H (i : I) : ∃ x : W, Leads f x.val i.val := by
      obtain ⟨x,hx,h⟩ := (mem_pivots _ _ _).mp i.property
      exact ⟨⟨x,hx⟩,h⟩
    choose x hx using H
    have li := Pairing.triangular x T (fun i => (hx i).1)
      (fun i j h => (hx i).2 j.val h)
    exact li.fintype_card_le_finrank
  · have inj : Function.Injective (LinearMap.pi T) := by
      apply (LinearMap.ker_eq_bot (R := ℚ) (R₂ := ℚ) (M := W) (M₂ := I → ℚ) (f := LinearMap.pi T)).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply Subtype.ext
      change x.val = 0
      by_contra h
      let v := (e n k).repr x.val
      have hv : v ≠ 0 := (map_ne_zero_iff _ (e n k).repr.injective).mpr h
      obtain ⟨a,ha,minimal⟩ := exists_min_image v.support (fun i => f i.val)
        (Finsupp.support_nonempty_iff.mpr hv)
      have ha' : a ∈ pivots f W := by
        refine (mem_pivots _ _ _).mpr ⟨x.val,x.property,Finsupp.mem_support_iff.mp ha,?_⟩
        intro b hb
        by_contra hn
        exact not_le.mpr hb (minimal b (Finsupp.mem_support_iff.mpr hn))
      exact Finsupp.mem_support_iff.mp ha (congrFun hx (⟨a,ha'⟩ : I))
    simpa [I] using LinearMap.finrank_le_finrank_of_injective inj

def family (f : Pt n → C) (W : Submodule ℚ (E n k)) : Finset (Pt n) :=
  (pivots f W).image Subtype.val

theorem family_card (f : Pt n → C) (hf : Function.Injective f)
    (W : Submodule ℚ (E n k)) : (family f W).card = finrank ℚ W := by
  rw [family, card_image_of_injective _ Subtype.val_injective, card_pivots f hf]

theorem uniform {f : Pt n → C} {W : Submodule ℚ (E n k)} :
    ∀ s ∈ family f W, s.card = k := by
  intro s hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  exact a.property


theorem truncate_zero {m : ℕ} (hm : m ≤ n) (a : D n k)
    {j : Fin n} (hj : j ∈ a.val) (h : m ≤ j.val) :
    exteriorPower.map k (Pairing.truncate hm) (e n k a) = 0 := by
  rw [e, basis_apply, ιMulti_family, map_apply_ιMulti]
  obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem a j).mpr hj
  apply AlternatingMap.map_coord_zero _ i
  simp only [Function.comp_apply, hi, Pi.basisFun_apply]
  ext r
  change (Pi.single j 1 : V n) (Fin.castLE hm r) = 0
  apply Pi.single_eq_of_ne
  intro hr
  exact (not_lt.mpr h) (hr ▸ show (Fin.castLE hm r).val < m from r.isLt)

theorem confined {m : ℕ} (hm : m ≤ n) {W : Submodule ℚ (E n k)}
    (inj : Set.InjOn (exteriorPower.map k (Pairing.truncate hm)) (W : Set (E n k))) :
    ∀ a ∈ family toColex W, ∀ i ∈ a, i.val < m := by
  intro a ha i hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,hn,hx'⟩ := (mem_pivots _ _ _).mp hb
  by_contra! h
  have zero : exteriorPower.map k (Pairing.truncate hm) x = 0 := by
    rw [← (e n k).sum_repr x, map_sum]
    apply sum_eq_zero
    intro c _
    rw [map_smul]
    rcases lt_or_ge (toColex c.val) (toColex b.val) with lt|le
    · rw [hx' c lt, zero_smul]
    · by_cases hic : i ∈ c.val
      · rw [truncate_zero hm c hic h, smul_zero]
      obtain ⟨j,hj,_,hij⟩ := Finset.Colex.toColex_le_toColex.mp le hi hic
      rw [truncate_zero hm c hj (h.trans hij), smul_zero]
  have hx0 : x = 0 := inj hx W.zero_mem (zero.trans (map_zero _).symm)
  exact hn (by rw [hx0, map_zero]; rfl)

end KneserGrundy.Pivot
