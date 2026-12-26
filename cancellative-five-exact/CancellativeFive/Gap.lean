module

public import CancellativeFive.EqChar

@[expose] public section

/-! The compactness gap behind eventual exactness: on a cancellative family
without shared four-sets on 6 to 30 points, a point of the simplex whose vertex
derivatives are all at least `1/625 − ε` has `poly ≤ 1/3125 − ε`, for one
`ε > 0` uniform over all such families. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem continuous_dpoly (H : Finset (Finset V)) (i : V) : Continuous fun x => dpoly H x i := by
  unfold dpoly
  exact continuous_finsetSum _ fun E _ => continuous_finsetProd _ fun k _ => continuous_apply k

/-- Off a uniform edge the derivative vanishes. -/
theorem dpoly_out_zero {H : Finset (Finset V)} (hc : Canc H) (hu : U4 H) {x : V → ℝ}
    (hE0 : supp x ∈ H) {v : V} (hv : v ∉ supp x) : dpoly H x v = 0 := by
  unfold dpoly
  refine sum_eq_zero fun E hE => ?_
  obtain ⟨hEH, hvE⟩ := mem_filter.mp hE
  by_contra hne
  have sub : E.erase v ⊆ supp x := by
    intro k hk
    by_contra hk'
    have : x k = 0 := by simpa [supp] using hk'
    exact hne (prod_eq_zero hk this)
  have c4 : 4 ≤ (E ∩ supp x).card := by
    have : (E.erase v).card = 4 := by rw [card_erase_of_mem hvE, hc.1 E hEH]
    rw [← this]
    exact card_le_card (subset_inter (erase_subset _ _) sub)
  exact hv (hu E hEH _ hE0 c4 ▸ hvE)

/-- **Gap for one family.** -/
theorem gap_base {H : Finset (Finset V)} (hc : Canc H) (hu : U4 H) (ht : 6 ≤ Fintype.card V) :
    ∃ ε > 0, ∀ x ∈ Simplex V, (∀ i, 1 / 625 - ε ≤ dpoly H x i) → poly H x ≤ 1 / 3125 - ε := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set Ψ : (V → ℝ) → ℝ := fun x =>
    (poly H x - 1 / 3125) + ∑ i, min (dpoly H x i - 1 / 625) 0 with hΨ
  have cΨ : Continuous Ψ :=
    ((continuous_poly H).sub continuous_const).add
      (continuous_finsetSum _ fun i _ => ((continuous_dpoly H i).sub continuous_const).min
        continuous_const)
  have sne : (Simplex V).Nonempty := by
    obtain ⟨v⟩ := hne
    refine ⟨fun k => if k = v then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  obtain ⟨x0, hx0, hmax⟩ := isCompact_simplex.exists_isMaxOn sne cΨ.continuousOn
  set m := Ψ x0
  have hm : m < 0 := by
    by_contra h
    push Not at h
    have pw := weighted hc hx0
    have mins : ∀ i ∈ (univ : Finset V), min (dpoly H x0 i - 1 / 625) 0 ≤ 0 :=
      fun i _ => min_le_right _ _
    have sm := sum_nonpos mins
    have e1 : poly H x0 = 1 / 3125 := by
      have : m = (poly H x0 - 1 / 3125) + ∑ i, min (dpoly H x0 i - 1 / 625) 0 := rfl
      linarith
    have e2 : ∑ i, min (dpoly H x0 i - 1 / 625) 0 = 0 := by
      have : m = (poly H x0 - 1 / 3125) + ∑ i, min (dpoly H x0 i - 1 / 625) 0 := rfl
      linarith
    have each := (sum_eq_zero_iff_of_nonpos mins).mp e2
    have hd : ∀ i, 1 / 625 ≤ dpoly H x0 i := by
      intro i
      have := each i (mem_univ _)
      by_contra hlt
      push Not at hlt
      rw [min_eq_left (by linarith)] at this
      linarith
    have hmx : IsMax H x0 := ⟨hx0, fun y hy => by have := weighted hc hy; linarith⟩
    obtain ⟨hE0, val⟩ := eq_char _ H x0 rfl hc hu hmx (by rw [e1]; norm_num)
    have c5 : (supp x0).card = 5 := hc.1 _ hE0
    obtain ⟨v, hv⟩ : ∃ v, v ∉ supp x0 := by
      by_contra hall
      push Not at hall
      have : (supp x0) = univ := eq_univ_of_forall hall
      rw [this, card_univ] at c5
      omega
    have := dpoly_out_zero hc hu hE0 hv
    have := hd v
    linarith
  set N : ℝ := (Fintype.card V : ℝ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨-m / (N + 2), div_pos (by linarith) (by linarith), fun x hx hd => ?_⟩
  set ε := -m / (N + 2) with hε
  have ε0 : 0 < ε := div_pos (by linarith) (by linarith)
  by_contra hp
  push Not at hp
  have hle : Ψ x ≤ m := hmax hx
  have lb : ∀ i ∈ (univ : Finset V), -ε ≤ min (dpoly H x i - 1 / 625) 0 :=
    fun i _ => le_min (by linarith [hd i]) (by linarith)
  have sb := sum_le_sum lb
  rw [sum_const, card_univ, nsmul_eq_mul] at sb
  have : Ψ x = (poly H x - 1 / 3125) + ∑ i, min (dpoly H x i - 1 / 625) 0 := rfl
  have key : m = -ε * (N + 2) := by rw [hε]; field_simp
  nlinarith

end General

section Transport

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Relabel a family along an equivalence. -/
def mapH (e : V ≃ W) (H : Finset (Finset V)) : Finset (Finset W) :=
  H.image fun E => E.map e.toEmbedding

theorem map_inj (e : V ≃ W) : Function.Injective fun E : Finset V => E.map e.toEmbedding :=
  Finset.map_injective _

theorem canc_map (e : V ≃ W) {H : Finset (Finset V)} (hc : Canc H) : Canc (mapH e H) := by
  refine ⟨fun E hE => ?_, fun A hA B hB C hC h => ?_⟩
  · obtain ⟨E0, hE0, rfl⟩ := mem_image.mp hE
    rw [card_map, hc.1 E0 hE0]
  · obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
    obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
    obtain ⟨C0, hC0, rfl⟩ := mem_image.mp hC
    rw [← map_union, ← map_union] at h
    rw [hc.2 A0 hA0 B0 hB0 C0 hC0 (map_inj e h)]

theorem u4_map (e : V ≃ W) {H : Finset (Finset V)} (hu : U4 H) : U4 (mapH e H) := by
  intro A hA B hB h
  obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
  obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
  rw [← map_inter, card_map] at h
  rw [hu A0 hA0 B0 hB0 h]

theorem simplex_map (e : V ≃ W) {x : V → ℝ} (hx : x ∈ Simplex V) :
    (fun w => x (e.symm w)) ∈ Simplex W :=
  ⟨fun w => hx.1 _, by rw [Equiv.sum_comp e.symm x]; exact hx.2⟩

theorem poly_map (e : V ≃ W) (H : Finset (Finset V)) (x : V → ℝ) :
    poly (mapH e H) (fun w => x (e.symm w)) = poly H x := by
  unfold poly mapH
  rw [sum_image fun A _ B _ h => map_inj e h]
  refine sum_congr rfl fun E _ => ?_
  rw [prod_map]
  simp

theorem dpoly_map (e : V ≃ W) (H : Finset (Finset V)) (x : V → ℝ) (i : V) :
    dpoly (mapH e H) (fun w => x (e.symm w)) (e i) = dpoly H x i := by
  unfold dpoly mapH
  rw [sum_filter, sum_filter, sum_image fun A _ B _ h => map_inj e h]
  refine sum_congr rfl fun E _ => ?_
  have hm : e i ∈ E.map e.toEmbedding ↔ i ∈ E := by simp
  by_cases hi : i ∈ E
  · rw [if_pos (hm.mpr hi), if_pos hi]
    have : (E.map e.toEmbedding).erase (e i) = (E.erase i).map e.toEmbedding := by
      rw [map_erase]; rfl
    rw [this, prod_map]
    simp
  · rw [if_neg (fun h => hi (hm.mp h)), if_neg hi]

end Transport

/-- **Uniform gap.** One `ε` serves every cancellative family without shared
four-sets on 6 to 30 points. -/
theorem gap_uniform : ∃ ε > 0, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)), Canc H → U4 H → 6 ≤ Fintype.card V → Fintype.card V ≤ 30 →
    ∀ x ∈ Simplex V, (∀ i, 1 / 625 - ε ≤ dpoly H x i) → poly H x ≤ 1 / 3125 - ε := by
  let Q : (Σ t : Fin 31, Finset (Finset (Fin t))) → ℝ → Prop := fun p ε =>
    Canc p.2 → U4 p.2 → 6 ≤ (p.1 : ℕ) → ∀ x ∈ Simplex (Fin p.1),
      (∀ i, 1 / 625 - ε ≤ dpoly p.2 x i) → poly p.2 x ≤ 1 / 3125 - ε
  have ex : ∀ p, ∃ ε > 0, Q p ε := by
    intro p
    by_cases h : Canc p.2 ∧ U4 p.2 ∧ 6 ≤ (p.1 : ℕ)
    · obtain ⟨ε, hε, hg⟩ := gap_base h.1 h.2.1 (by rw [Fintype.card_fin]; exact h.2.2)
      exact ⟨ε, hε, fun _ _ _ => hg⟩
    · exact ⟨1, one_pos, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose εf hpos hQ using ex
  have hne : (univ : Finset (Σ t : Fin 31, Finset (Finset (Fin t)))).Nonempty :=
    ⟨⟨0, ∅⟩, mem_univ _⟩
  obtain ⟨p0, -, hp0⟩ := exists_min_image univ εf hne
  refine ⟨εf p0, hpos p0, fun V _ _ H hc hu h6 h30 x hx hd => ?_⟩
  set t := Fintype.card V
  let e : V ≃ Fin t := Fintype.equivFin V
  let p : Σ t : Fin 31, Finset (Finset (Fin t)) := ⟨⟨t, by omega⟩, mapH e H⟩
  have hle : εf p0 ≤ εf p := hp0 p (mem_univ _)
  have := hQ p (canc_map e hc) (u4_map e hu) h6 _ (simplex_map e hx) (fun k => by
    have := dpoly_map e H x (e.symm k)
    simp only [Equiv.apply_symm_apply] at this
    show 1 / 625 - εf p ≤ dpoly (mapH e H) (fun w => x (e.symm w)) k
    rw [this]; linarith [hd (e.symm k)])
  rw [show poly p.2 (fun w => x (e.symm w)) = poly H x from poly_map e H x] at this
  linarith

end CancellativeFive.Weighted
