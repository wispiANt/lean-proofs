module

public import Joined.Full.ChainDensity
public import Joined.Tree.ActualDesignatedTiltedFailure

@[expose] public section

/-! The free order of a row, with the designations of the row in front and the others at the end,
is a uniform order of the part. -/

open Finset Window LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

theorem embedding_reindex {f m : ℕ} (a e : Fin f ↪ Fin m) (h : univ.map a = univ.map e) :
    ∃ θ : Equiv.Perm (Fin f), a = θ.toEmbedding.trans e := by
  have hx (y : Fin f) : ∃ z, e z = a y := by
    have : a y ∈ univ.map e := h ▸ mem_map_of_mem a (mem_univ y)
    obtain ⟨z, _, hz⟩ := mem_map.mp this
    exact ⟨z, hz⟩
  choose θ hθ using hx
  have hi : Function.Injective θ := fun x y hxy => a.injective (by rw [← hθ, ← hθ, hxy])
  exact ⟨Equiv.ofBijective θ (Finite.injective_iff_bijective.mp hi),
    Function.Embedding.ext fun y => (hθ y).symm⟩

/-- Adapted from earlier work on this problem. -/
theorem relabel_cells {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (A B : ι → Finset α)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (A i).card = (B i).card) :
    ∃ π : Equiv.Perm α, ∀ i, π • A i = B i := by
  classical
  have colour (D : ι → Finset α) (hD : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
      ∃ c : α → Option ι, ∀ x i, c x = some i ↔ x ∈ D i := by
    refine ⟨fun x => if h : ∃ i, x ∈ D i then some h.choose else none, fun x i => ?_⟩
    by_cases h : ∃ i, x ∈ D i
    · simp only [h, dite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hx
        by_contra hne
        exact disjoint_left.mp (hD _ _ hne) h.choose_spec hx
    · simp only [h, dite_false, reduceCtorEq, false_iff]
      exact fun hx => h ⟨i, hx⟩
  obtain ⟨c, hAc⟩ := colour A hA
  obtain ⟨d, hBd⟩ := colour B hB
  have hsome (i : ι) : (univ.filter fun x => c x = some i).card =
      (univ.filter fun x => d x = some i).card := by
    have hleft : (univ.filter fun x => c x = some i) = A i := by ext; simp [hAc]
    have hright : (univ.filter fun x => d x = some i) = B i := by ext; simp [hBd]
    rw [hleft, hright, hc]
  have htotal (v : α → Option ι) : (univ : Finset α).card =
      (univ.filter fun x => v x = none).card + ∑ i, (univ.filter fun x => v x = some i).card := by
    rw [card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => by simp), Fintype.sum_option]
  have hcounts : ∀ t, (univ.filter fun x => c x = t).card =
      (univ.filter fun x => d x = t).card := by
    intro t
    cases t with
    | some i => exact hsome i
    | none =>
      have h := htotal c
      rw [sum_congr rfl (fun i _ => hsome i)] at h
      have h' := htotal d
      omega
  have ef (t : Option ι) : Nonempty ({x // c x = t} ≃ {x // d x = t}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, hcounts]
  let π := Equiv.ofFiberEquiv (fun t => (ef t).some)
  have hπ : ∀ x, d (π x) = c x := fun x => Equiv.ofFiberEquiv_map _ x
  refine ⟨π, fun i => ?_⟩
  ext x
  change x ∈ (A i).image π ↔ x ∈ B i
  rw [mem_image, ← hBd]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hπ, hAc]
    exact hy
  · intro hx
    refine ⟨π.symm x, ?_, π.apply_symm_apply x⟩
    rw [← hAc, ← hπ, π.apply_symm_apply]
    exact hx

theorem perm_apply_inv {α : Type*} (κ : Equiv.Perm α) (x : α) : κ (κ⁻¹ x) = x :=
  smul_inv_smul κ x

/-- The positions `[i, i + f)`. -/
def blockEmbedding {m : ℕ} (i f : ℕ) (h : i + f ≤ m) : Fin f ↪ Fin m :=
  ⟨fun y => ⟨i + y.val, by omega⟩, fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩

theorem blockEmbedding_val {m : ℕ} (i f : ℕ) (h : i + f ≤ m) (y : Fin f) :
    (blockEmbedding i f h y).val = i + y.val := rfl

/-- The first `i` positions. -/
def firstPositions (m i : ℕ) : Row m := univ.filter fun y => y.val < i

theorem firstPositions_card {m i : ℕ} (h : i ≤ m) : (firstPositions m i).card = i := by
  have : firstPositions m i = univ.map (Fin.castLEEmb h) := by
    ext x
    simp only [firstPositions, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, by rintro ⟨y, rfl⟩; exact y.isLt⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem smul_eq_map {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Row m) :
    π • A = A.map π.toEmbedding := by
  rw [← image_smul, map_eq_image]; rfl

theorem orderPrefix_block {m n i f k : ℕ} (h : i + f ≤ m) (σ : Fin m ↪ Fin n) :
    orderPrefix σ (i + min k f) =
      (firstPositions m i).map σ ∪ orderPrefix ((blockEmbedding i f h).trans σ) k := by
  unfold orderPrefix
  rw [← map_map, ← map_union]
  congr 1
  ext x
  simp only [firstPositions, mem_filter, mem_univ, true_and, mem_union, mem_map]
  constructor
  · intro hx
    by_cases h' : x.val < i
    · exact Or.inl h'
    · exact Or.inr ⟨⟨x.val - i, by omega⟩, by dsimp only; omega,
        Fin.ext (by rw [blockEmbedding_val]; dsimp only; omega)⟩
  · rintro (hx | ⟨y, hy, rfl⟩)
    · omega
    · have := y.isLt
      rw [blockEmbedding_val]; omega

/-- **The law of one row.** `A` are the designated slots, `R ⊆ A` those of the row. -/
theorem free_order_law {m : ℕ} (A R : Row m) (hR : R ⊆ A) :
    ∃ κ : Equiv.Perm (Fin m), κ • firstPositions m R.card = R ∧
      (∀ x ∈ A, x ∉ R → R.card + (m - A.card) ≤ (κ⁻¹ x).val) ∧
      ∀ {n : ℕ} (σ : Fin m ↪ Fin n) (H : Equiv.Perm (Fin m) → (ℕ → Row n) → ℝ),
        (∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ A, ρ x = x) → H (π * ρ) = H π) →
        (𝔼 π, 𝔼 π' : Equiv.Perm (Fin (m - A.card)), H π fun k => (π • R).map σ ∪
            orderPrefix (π'.toEmbedding.trans (realizedFreeEmbedding A π σ)) (k - R.card)) =
          𝔼 ω : Equiv.Perm (Fin m), H (ω * κ⁻¹) fun k =>
            orderPrefix (ω.toEmbedding.trans σ) (R.card + min (k - R.card) (m - A.card)) := by
  have hAm : A.card ≤ m := by simpa using card_le_univ A
  have hRA := card_le_card hR
  have hif : R.card + (m - A.card) ≤ m := by omega
  set i := R.card
  set f := m - A.card
  let en := blockEmbedding (m := m) i f hif
  let mid : Row m := univ.map en
  have hmid : mid.card = f := by simp [mid]
  have hAc : (Aᶜ : Row m).card = f := by rw [card_compl, Fintype.card_fin]
  have hfm (x) (hx : x ∈ firstPositions m i) : x ∉ mid := by
    intro h
    obtain ⟨y, _, rfl⟩ := mem_map.mp h
    have := (mem_filter.mp hx).2
    change i + y.val < i at this
    omega
  obtain ⟨κ, hκ⟩ := relabel_cells (fun c : Bool => if c then firstPositions m i else mid)
    (fun c : Bool => if c then R else Aᶜ)
    (fun a b hab => by
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        first
        | exact (hab rfl).elim
        | exact disjoint_left.mpr hfm
        | exact (disjoint_left.mpr hfm).symm)
    (fun a b hab => by
      have : Disjoint R Aᶜ := disjoint_left.mpr fun x hx hx' => mem_compl.mp hx' (hR hx)
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        first
        | exact (hab rfl).elim
        | exact this
        | exact this.symm)
    (fun c => by
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · rw [hmid, hAc]
      · exact firstPositions_card (by omega))
  have hκ₁ : κ • firstPositions m i = R := by simpa using hκ true
  have hκ₂ : κ • mid = Aᶜ := by simpa using hκ false
  refine ⟨κ, hκ₁, ?_, ?_⟩
  · intro x hx hxR
    by_contra hlt
    push Not at hlt
    have hinv : κ • (κ⁻¹ x) = x := by rw [Equiv.Perm.smul_def, perm_apply_inv]
    by_cases h : (κ⁻¹ x).val < i
    · apply hxR
      rw [← hκ₁, ← hinv]
      exact smul_mem_smul_finset (mem_filter.mpr ⟨mem_univ _, h⟩)
    · have : x ∈ (Aᶜ : Row m) := by
        rw [← hκ₂, ← hinv]
        refine smul_mem_smul_finset (mem_map.mpr ⟨⟨(κ⁻¹ x).val - i, by omega⟩, mem_univ _, ?_⟩)
        exact Fin.ext (by dsimp only [en]; rw [blockEmbedding_val]; dsimp only; omega)
      exact mem_compl.mp this hx
  intro n σ H hH
  let ext (π' : Equiv.Perm (Fin f)) : Equiv.Perm (Fin m) := π'.viaFintypeEmbedding en
  have hext (π') (y) : ext π' (en y) = en (π' y) := Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  have hext' (π') (x) (hx : x ∉ mid) : ext π' x = x := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨y, rfl⟩
    exact hx (mem_map_of_mem _ (mem_univ _))
  have hstep (π : Equiv.Perm (Fin m)) :
      (𝔼 π' : Equiv.Perm (Fin f), H π fun k => (π • R).map σ ∪
          orderPrefix (π'.toEmbedding.trans (realizedFreeEmbedding A π σ)) (k - i)) =
        𝔼 π' : Equiv.Perm (Fin f), H π fun k => orderPrefix
          ((π * κ * ext π').toEmbedding.trans σ) (i + min (k - i) f) := by
    let e := (en.trans κ.toEmbedding).trans π.toEmbedding
    have hcard : (π • Aᶜ).card = m - A.card := by
      rw [card_smul_finset, card_compl, Fintype.card_fin]
    obtain ⟨θ, hθ⟩ := embedding_reindex ((π • Aᶜ).orderEmbOfFin hcard).toEmbedding e (by
      rw [map_orderEmbOfFin_univ]
      dsimp only [e]
      rw [← map_map, ← map_map, ← smul_eq_map, ← smul_eq_map]
      exact congrArg (π • ·) hκ₂.symm)
    refine Fintype.expect_equiv (Equiv.mulLeft θ) _ _ fun π' => ?_
    congr 1
    funext k
    rw [orderPrefix_block hif]
    congr 1
    · rw [← map_map, ← smul_eq_map]
      congr 1
      rw [mul_smul, mul_smul]
      have : ext (Equiv.mulLeft θ π') • firstPositions m i = firstPositions m i :=
        smul_eq_of_fix subset_rfl fun x hx => hext' _ x (hfm x hx)
      rw [this, hκ₁]
    · congr 1
      apply Function.Embedding.ext
      intro y
      have h₁ : ((π • Aᶜ).orderEmbOfFin hcard) (π' y) = e (θ (π' y)) :=
        congrFun (congrArg DFunLike.coe hθ) (π' y)
      have h₂ := hext (Equiv.mulLeft θ π') y
      change σ (((π • Aᶜ).orderEmbOfFin hcard) (π' y)) = σ (π (κ (ext (Equiv.mulLeft θ π') (en y))))
      rw [h₁, h₂]
      rfl
  rw [expect_congr rfl fun π _ => hstep π, expect_comm]
  refine (expect_congr rfl fun π' _ => ?_).trans (expect_const univ_nonempty _)
  refine Fintype.expect_equiv (Equiv.mulRight (κ * ext π')) _ _ fun π => ?_
  have hfix : H (π * κ * ext π' * κ⁻¹) = H π := by
    rw [show π * κ * ext π' * κ⁻¹ = π * (κ * ext π' * κ⁻¹) by group]
    refine hH π _ fun x hx => ?_
    have hx' : κ⁻¹ x ∉ mid := by
      intro h
      have := smul_mem_smul_finset (a := κ) h
      rw [hκ₂, Equiv.Perm.smul_def, perm_apply_inv] at this
      exact mem_compl.mp this hx
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hext' _ _ hx', perm_apply_inv]
  change _ = H (π * (κ * ext π') * κ⁻¹) _
  rw [← mul_assoc, hfix]
  rfl

end WindowFull
