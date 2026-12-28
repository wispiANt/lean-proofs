module

public import Joined.PartitionRepair

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

private def productRelabel {m n : ℕ} (e : Fin m ↪ ℕ) (f : Fin n ↪ ℕ) :
    RowPair m n ↪ (Finset ℕ × Finset ℕ) :=
  ⟨fun X => (X.1.map e, X.2.map f), by
    intro X Y h
    exact Prod.ext (map_injective e (congrArg Prod.fst h)) (map_injective f (congrArg Prod.snd h))⟩

private theorem productRelabel_slice {V W : Finset ℕ} {m n k l : ℕ}
    (hV : V.card = m) (hW : W.card = n) :
    (productSlice m n k l).map
        (productRelabel (V.orderEmbOfFin hV).toEmbedding (W.orderEmbOfFin hW).toEmbedding) =
      V.powersetCard k ×ˢ W.powersetCard l := by
  conv_rhs =>
    rw [← map_orderEmbOfFin_univ V hV, ← map_orderEmbOfFin_univ W hW]
    rw [powersetCard_map, powersetCard_map]
  ext X
  constructor
  · intro h
    obtain ⟨Y, hY, rfl⟩ := mem_map.mp h
    obtain ⟨hY₁, hY₂⟩ := mem_product.mp hY
    exact mem_product.mpr ⟨mem_map_of_mem _ hY₁, mem_map_of_mem _ hY₂⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := mem_product.mp h
    obtain ⟨P, hP, hPX⟩ := mem_map.mp h₁
    obtain ⟨Q, hQ, hQX⟩ := mem_map.mp h₂
    exact mem_map.mpr ⟨(P,Q), mem_product.mpr ⟨hP,hQ⟩, Prod.ext hPX hQX⟩

private theorem density_pullback {α β : Type*} (e : α ↪ β) (S : Finset α)
    (f : β → Prop) [DecidablePred f] [DecidablePred (fun x => f (e x))] :
    density (S.map e) f = density S (fun x => f (e x)) := by
  unfold density
  rw [filter_map, card_map, card_map]
  congr 1
  have h : S.filter (f ∘ e) = S.filter (fun x => f (e x)) := by
    ext x
    simp
  rw [h]

private theorem map_replace {n : ℕ} (e : Fin n ↪ ℕ) (X : Row n) (x y : Fin n) :
    (insert y (X.erase x)).map e = insert (e y) ((X.map e).erase (e x)) := by
  ext z
  simp only [mem_map, mem_insert, mem_erase]
  constructor
  · rintro ⟨i, rfl | ⟨hn, hi⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fun he => hn (e.injective he), i, hi, rfl⟩
  · rintro (rfl | ⟨hn, i, hi, rfl⟩)
    · exact ⟨y, Or.inl rfl, rfl⟩
    · exact ⟨i, Or.inr ⟨fun he => hn (congrArg e he), hi⟩, rfl⟩

/-- The partition repair of §2.16 on the ordered surviving labels, with the
second ground set allowed to contain the new top labels used as dummies. -/
theorem repair_ordered_complement (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (h k l : ℕ) (V W : Finset ℕ) (D : Finset (Finset ℕ × Finset ℕ)),
        0 < h → V.card = h*k → W.card = h*l →
        (∀ X ∈ D, ∀ x ∈ X.1, ∀ y ∈ V, y ∉ X.1 → x < y →
          (insert y (X.1.erase x), X.2) ∈ D) →
        (∀ X ∈ D, ∀ x ∈ X.2, ∀ y ∈ W, y ∉ X.2 → x < y →
          (X.1, insert y (X.2.erase x)) ∈ D) →
        let S := V.powersetCard k ×ˢ W.powersetCard l
        density S (· ∉ D) ≤ τ₀ →
        (∀ y ∈ V, a₀ ≤ density (S.filter fun X => y ∈ X.1) (· ∈ D)) →
        (∀ y ∈ W, a₀ ≤ density (S.filter fun X => y ∈ X.2) (· ∈ D)) →
        ∃ X : Fin h → Finset ℕ × Finset ℕ, (∀ i, X i ∈ S ∧ X i ∈ D) ∧
          (∀ i j, i ≠ j → Disjoint (X i).1 (X j).1 ∧ Disjoint (X i).2 (X j).2) ∧
          (univ.biUnion fun i => (X i).1) = V ∧ (univ.biUnion fun i => (X i).2) = W := by
  classical
  obtain ⟨τ₀, hτ₀, hrepair⟩ := repair_partition a₀ ha₀ ha₁
  refine ⟨τ₀, hτ₀, ?_⟩
  intro h k l V W D hh hV hW hleft hright S hmissing hlink₁ hlink₂
  let e := (V.orderEmbOfFin hV).toEmbedding
  let f := (W.orderEmbOfFin hW).toEmbedding
  let E := productRelabel e f
  let Q := productSlice (h*k) (h*l) k l
  let A := Q.filter fun X => E X ∈ D
  have hs : Q.map E = S := productRelabel_slice hV hW
  have he (x : Fin (h*k)) : e x ∈ V := (V.orderEmbOfFin_mem hV x)
  have hf (y : Fin (h*l)) : f y ∈ W := (W.orderEmbOfFin_mem hW y)
  have hA : A ⊆ Q := filter_subset _ _
  have htest (X : RowPair (h*k) (h*l)) (hX : X ∈ Q) : X ∈ A ↔ E X ∈ D := by simp [A, hX]
  have hshift₁ (X : RowPair (h*k) (h*l)) (hX : X ∈ A)
      (x : Fin (h*k)) (hx : x ∈ X.1) (y : Fin (h*k)) (hy : y ∉ X.1) (hxy : x < y) :
      (insert y (X.1.erase x), X.2) ∈ A := by
    have hXQ := hA hX
    obtain ⟨hP,hR⟩ := mem_product.mp hXQ
    have hP' := mem_powersetCard.mp hP
    have hcard : (insert y (X.1.erase x)).card = X.1.card := by
      rw [card_insert_of_notMem (fun hmem => hy (mem_erase.mp hmem).2), card_erase_of_mem hx]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)
    apply (htest (insert y (X.1.erase x), X.2) (mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hcard.trans hP'.2⟩, hR⟩)).mpr
    change ((insert y (X.1.erase x)).map e, X.2.map f) ∈ D
    rw [map_replace]
    exact hleft (E X) ((htest X hXQ).mp hX) (e x) (mem_map_of_mem e hx) (e y) (he y)
      (fun hy' => hy ((mem_map' _).mp hy')) ((V.orderEmbOfFin hV).strictMono hxy)
  have hshift₂ (X : RowPair (h*k) (h*l)) (hX : X ∈ A)
      (x : Fin (h*l)) (hx : x ∈ X.2) (y : Fin (h*l)) (hy : y ∉ X.2) (hxy : x < y) :
      (X.1, insert y (X.2.erase x)) ∈ A := by
    have hXQ := hA hX
    obtain ⟨hP,hR⟩ := mem_product.mp hXQ
    have hR' := mem_powersetCard.mp hR
    have hcard : (insert y (X.2.erase x)).card = X.2.card := by
      rw [card_insert_of_notMem (fun hmem => hy (mem_erase.mp hmem).2), card_erase_of_mem hx]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)
    apply (htest (X.1, insert y (X.2.erase x)) (mem_product.mpr ⟨hP, mem_powersetCard.mpr
      ⟨subset_univ _, hcard.trans hR'.2⟩⟩)).mpr
    change (X.1.map e, (insert y (X.2.erase x)).map f) ∈ D
    rw [map_replace]
    exact hright (E X) ((htest X hXQ).mp hX) (f x) (mem_map_of_mem f hx) (f y) (hf y)
      (fun hy' => hy ((mem_map' _).mp hy')) ((W.orderEmbOfFin hW).strictMono hxy)
  have hm : density Q (· ∉ A) ≤ τ₀ := by
    rw [← hs, density_pullback] at hmissing
    have heq : Q.filter (· ∉ A) = Q.filter (fun X => E X ∉ D) := by
      ext X
      simp only [mem_filter]
      exact and_congr_right fun hX => not_congr (htest X hX)
    simpa only [density, heq] using hmissing
  have hl₁ (y : Fin (h*k)) : a₀ ≤ density (Q.filter fun X => y ∈ X.1) (· ∈ A) := by
    have hl := hlink₁ (e y) (he y)
    rw [← hs, filter_map] at hl
    have heq : Q.filter ((fun X => e y ∈ X.1) ∘ E) = Q.filter (fun X => y ∈ X.1) := by
      ext X
      simp only [mem_filter, Function.comp_apply]
      exact and_congr_right fun _ => mem_map' e
    rw [heq, density_pullback] at hl
    have hq : (Q.filter fun X => y ∈ X.1).filter (· ∈ A) =
      (Q.filter fun X => y ∈ X.1).filter (fun X => E X ∈ D) := by
      ext X
      simp only [mem_filter]
      exact and_congr_right fun hX => htest X hX.1
    simpa only [density, hq] using hl
  have hl₂ (y : Fin (h*l)) : a₀ ≤ density (Q.filter fun X => y ∈ X.2) (· ∈ A) := by
    have hl := hlink₂ (f y) (hf y)
    rw [← hs, filter_map] at hl
    have heq : Q.filter ((fun X => f y ∈ X.2) ∘ E) = Q.filter (fun X => y ∈ X.2) := by
      ext X
      simp only [mem_filter, Function.comp_apply]
      exact and_congr_right fun _ => mem_map' f
    rw [heq, density_pullback] at hl
    have hq : (Q.filter fun X => y ∈ X.2).filter (· ∈ A) =
      (Q.filter fun X => y ∈ X.2).filter (fun X => E X ∈ D) := by
      ext X
      simp only [mem_filter]
      exact and_congr_right fun hX => htest X hX.1
    simpa only [density, hq] using hl
  obtain ⟨X, hX, hdis, hU₁, hU₂⟩ := hrepair h k l hh A hA hshift₁ hshift₂ hm hl₁ hl₂
  refine ⟨fun i => E (X i), fun i => ⟨?_, (htest _ (hA (hX i))).mp (hX i)⟩, ?_, ?_, ?_⟩
  · rw [← hs]
    exact mem_map_of_mem E (hA (hX i))
  · intro i j hij
    exact ⟨(disjoint_map e).mpr (hdis i j hij).1, (disjoint_map f).mpr (hdis i j hij).2⟩
  · change (univ.biUnion fun i => (X i).1.map e) = V
    rw [← map_orderEmbOfFin_univ V hV, ← hU₁]
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      exact ⟨z, ⟨i, hz⟩, rfl⟩
    · rintro ⟨z, ⟨i, hz⟩, rfl⟩
      exact ⟨i, z, hz, rfl⟩
  · change (univ.biUnion fun i => (X i).2.map f) = W
    rw [← map_orderEmbOfFin_univ W hW, ← hU₂]
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      exact ⟨z, ⟨i, hz⟩, rfl⟩
    · rintro ⟨z, ⟨i, hz⟩, rfl⟩
      exact ⟨i, z, hz, rfl⟩

end WindowRanks
