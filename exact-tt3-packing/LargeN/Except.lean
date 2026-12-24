module

public import LargeN.Interfaces

@[expose] public section

/-!
# Packing through all exceptional vertices, and the excess
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- Members of a packing in `S` cover only pairs of `S`. -/
lemma IsPack.cov_mem {S : Finset V} {D : Finset (Finset V)} (hD : IsPack adj S D) {x y : V}
    (h : Cov D x y) : x ∈ S ∧ y ∈ S :=
  let ⟨T, hT, a, b⟩ := h.2; ⟨(hD.1 T hT).1 a, (hD.1 T hT).1 b⟩

/-- Splitting a count of unused pairs. -/
lemma except_split (A : Finset V) (U U' W : V → V → Prop) (Q : V × V → Prop) [DecidablePred Q]
    (hW : ∀ x y, W x y ↔ U x y ∨ U' x y)
    (hn : ∀ x y, U' x y → x ≠ y) (hd : ∀ x ∈ A, ∀ y ∈ A, U' x y → ¬ U x y) :
    #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ Q p} =
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ W p.1 p.2 ∧ Q p} +
      #{p ∈ A ×ˢ A | U' p.1 p.2 ∧ Q p} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext ⟨x, y⟩
    simp only [mem_union, mem_filter, mem_product, hW]
    have h1 := hn x y
    have h2 := hd x
    constructor
    · rintro ⟨⟨a, b⟩, n, u, q⟩
      by_cases h : U' x y
      · exact Or.inr ⟨⟨a, b⟩, h, q⟩
      · exact Or.inl ⟨⟨a, b⟩, n, by tauto, q⟩
    · rintro (⟨⟨a, b⟩, n, u, q⟩ | ⟨⟨a, b⟩, h, q⟩)
      · exact ⟨⟨a, b⟩, n, by tauto, q⟩
      · exact ⟨⟨a, b⟩, h1 h, h2 a y b h, q⟩
  · rw [disjoint_left]; intro p a b
    exact (mem_filter.1 a).2.2.1 ((hW _ _).2 (Or.inr (mem_filter.1 b).2.1))

/-- Change of the excess when the pairs of `U'` become used. -/
lemma exc_or (A : Finset V) (c : V → Fin 3) (U U' : V → V → Prop)
    (hn : ∀ x y, U' x y → x ≠ y) (hd : ∀ x ∈ A, ∀ y ∈ A, U' x y → ¬ U x y) :
    exc A c U = exc A c (fun x y => U x y ∨ U' x y) +
      #{p ∈ A ×ˢ A | U' p.1 p.2 ∧ c p.1 ≠ c p.2} -
      2 * #{p ∈ A ×ˢ A | U' p.1 p.2 ∧ c p.1 = c p.2} := by
  have h1 := except_split A U U' (fun x y => U x y ∨ U' x y) (fun p => c p.1 ≠ c p.2)
    (fun _ _ => Iff.rfl) hn hd
  have h2 := except_split A U U' (fun x y => U x y ∨ U' x y) (fun p => c p.1 = c p.2)
    (fun _ _ => Iff.rfl) hn hd
  zify at h1 h2
  unfold exc
  linarith

/-- Degrees at most one: at most `#A` ordered pairs. -/
lemma except_pairs (A : Finset V) (c : V → Fin 3) (U : V → V → Prop)
    (hn : ∀ x y, U x y → x ≠ y) (h : ∀ v ∈ A, degIn A U v ≤ 1) :
    #{p ∈ A ×ˢ A | U p.1 p.2 ∧ c p.1 ≠ c p.2} + #{p ∈ A ×ˢ A | U p.1 p.2 ∧ c p.1 = c p.2}
      ≤ #A := by
  have e : #{p ∈ A ×ˢ A | U p.1 p.2 ∧ c p.1 ≠ c p.2} +
      #{p ∈ A ×ˢ A | U p.1 p.2 ∧ c p.1 = c p.2} = #{p ∈ A ×ˢ A | U p.1 p.2} := by
    rw [← card_filter_add_card_filter_not (s := {p ∈ A ×ˢ A | U p.1 p.2})
      (fun p => c p.1 ≠ c p.2), filter_filter, filter_filter]
    simp only [not_not, ne_eq]
  rw [e, card_filter, sum_product]
  calc _ ≤ ∑ _v ∈ A, 1 := sum_le_sum fun v hv => by
          rw [← card_filter]
          refine (card_le_card fun u hu => ?_).trans (h v hv)
          have := mem_filter.1 hu
          exact mem_filter.2 ⟨this.1, (hn _ _ this.2).symm, this.2⟩
    _ = #A := by simp

/-- One more vertex of `E`. -/
lemma except_step (hT : IsTour adj) {A E : Finset V} {c : V → Fin 3} {w : V} {K : ℕ}
    {D D' : Finset (Finset V)} (hwE : w ∉ E) (hwA : w ∉ A) (hEA : Disjoint E A)
    (h1 : IsPack adj (E ∪ A) D) (h2 : ∀ x ∈ E, ∀ y ∈ E, ¬ Cov D x y)
    (h3 : ∀ v ∈ A, degIn A (Cov D) v ≤ #E)
    (h4 : #{p ∈ E ×ˢ A | ¬ Cov D p.1 p.2} ≤ 2 * #E)
    (h5 : exc A c (Cov D) + 600 * #E * (K + 1) ≤ exc A c (fun _ _ => False))
    (h6 : exc A c (fun _ _ => False) ≤ exc A c (Cov D) + #E * #A)
    (g1 : IsPack adj (insert w A) D') (g3 : ∀ x ∈ A, ∀ y ∈ A, Cov D' x y → ¬ Cov D x y)
    (g4 : ∀ v ∈ A, degIn A (Cov D') v ≤ 1) (g5 : #{v ∈ A | ¬ Cov D' w v} ≤ 2)
    (g6 : 2 * ((#A : ℝ) / 3 + 100 * (K + 1)) ≤ #{p ∈ A ×ˢ A | Cov D' p.1 p.2 ∧ c p.1 ≠ c p.2}) :
    ∃ D : Finset (Finset V), IsPack adj (insert w E ∪ A) D ∧
      (∀ x ∈ insert w E, ∀ y ∈ insert w E, ¬ Cov D x y) ∧
      (∀ v ∈ A, degIn A (Cov D) v ≤ #(insert w E)) ∧
      #{p ∈ insert w E ×ˢ A | ¬ Cov D p.1 p.2} ≤ 2 * #(insert w E) ∧
      exc A c (Cov D) + 600 * #(insert w E) * (K + 1) ≤ exc A c (fun _ _ => False) ∧
      exc A c (fun _ _ => False) ≤ exc A c (Cov D) + #(insert w E) * #A := by
  have hw : ∀ {x y}, Cov D x y → x ≠ w ∧ y ≠ w := fun {x y} h => by
    obtain ⟨a, b⟩ := h1.cov_mem h
    constructor <;> rintro rfl <;> simp_all
  have hd : ∀ x y, Cov D x y → ¬ Cov D' x y := fun x y h h' => by
    obtain ⟨a, b⟩ := g1.cov_mem h'
    exact g3 x (mem_of_mem_insert_of_ne a (hw h).1) y (mem_of_mem_insert_of_ne b (hw h).2) h' h
  have hcov : Cov (D ∪ D') = fun x y => Cov D x y ∨ Cov D' x y := by
    funext x y; exact propext cov_union
  have hc : #(insert w E) = #E + 1 := card_insert_of_notMem hwE
  have e := exc_or A c (Cov D) (Cov D') (fun _ _ h => h.1) g3
  have hp := except_pairs A c (Cov D') (fun _ _ h => h.1) g4
  refine ⟨D ∪ D', (IsPack.union hT (h1.mono ?_) (g1.mono ?_) hd).1, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset_union (subset_insert _ _) subset_rfl
  · intro x hx; rcases mem_insert.1 hx with rfl | h
    · simp
    · exact mem_union_right _ h
  · intro x hx y hy h
    rcases cov_union.1 h with h | h
    · exact h2 x (mem_of_mem_insert_of_ne hx (hw h).1) y (mem_of_mem_insert_of_ne hy (hw h).2) h
    · obtain ⟨a, b⟩ := g1.cov_mem h
      have key : ∀ z, z ∈ insert w E → z ∈ insert w A → z = w := fun z p q => by
        by_contra n
        exact disjoint_left.1 hEA (mem_of_mem_insert_of_ne p n) (mem_of_mem_insert_of_ne q n)
      exact h.1 ((key x hx a).trans (key y hy b).symm)
  · intro v hv
    rw [hc, hcov]
    refine le_trans ?_ (add_le_add (h3 v hv) (g4 v hv))
    unfold degIn
    refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    simp only [mem_union, mem_filter] at hu ⊢
    tauto
  · rw [hc]
    have : #({v ∈ A | ¬ Cov D' w v}.image fun v => (w, v)) ≤ 2 := card_image_le.trans g5
    refine le_trans (card_le_card (t := {p ∈ E ×ˢ A | ¬ Cov D p.1 p.2} ∪
      {v ∈ A | ¬ Cov D' w v}.image fun v => (w, v)) ?_) ((card_union_le _ _).trans (by omega))
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, cov_union,
      not_or, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨rfl | a, b⟩, n, n'⟩ := h
    · exact Or.inr ⟨y, ⟨b, n'⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨a, b⟩, n⟩
  · rw [hc, hcov]
    have g6' : 2 * (#A : ℤ) + 600 * (K + 1) ≤
        3 * #{p ∈ A ×ˢ A | Cov D' p.1 p.2 ∧ c p.1 ≠ c p.2} := by
      have : 2 * (#A : ℝ) + 600 * (K + 1) ≤
        3 * #{p ∈ A ×ˢ A | Cov D' p.1 p.2 ∧ c p.1 ≠ c p.2} := by linarith
      exact_mod_cast this
    push_cast
    have : 600 * ((#E : ℤ) + 1) * (K + 1) = 600 * #E * (K + 1) + 600 * (K + 1) := by ring
    omega
  · rw [hc, hcov]
    push_cast
    have : ((#E : ℤ) + 1) * #A = #E * #A + #A := by ring
    omega

/-- 7.2 for all vertices of `E`. -/
theorem except {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) (hO : OneVertexStmt η) :
    ExceptStmt η := by
  obtain ⟨n₀, hO⟩ := hO
  refine ⟨n₀, fun V adj A E c hT hn hd hk hcore herr => ?_⟩
  have key : ∀ F : Finset V, F ⊆ E → ∃ D : Finset (Finset V), IsPack adj (F ∪ A) D ∧
      (∀ x ∈ F, ∀ y ∈ F, ¬ Cov D x y) ∧ (∀ v ∈ A, degIn A (Cov D) v ≤ #F) ∧
      #{p ∈ F ×ˢ A | ¬ Cov D p.1 p.2} ≤ 2 * #F ∧
      exc A c (Cov D) + 600 * #F * (#E + 1) ≤ exc A c (fun _ _ => False) ∧
      exc A c (fun _ _ => False) ≤ exc A c (Cov D) + #F * #A := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      have e : Cov (∅ : Finset (Finset V)) = fun _ _ => False := by
        funext x y; simp [Cov]
      refine ⟨∅, ⟨by simp, by simp⟩, by simp, ?_, by simp, ?_, ?_⟩
      · intro v _; simp [e, degIn]
      · simp [e]
      · simp [e]
    | insert w F hw ih =>
      intro hF
      obtain ⟨hwE, hFE⟩ := insert_subset_iff.1 hF
      obtain ⟨D, a1, a2, a3, a4, a5, a6⟩ := ih hFE
      have hwA := disjoint_left.1 hd hwE
      obtain ⟨D', g1, -, g3, g4, g5, g6⟩ := hO V adj A c (Cov D) w #E hT
        (fun _ _ h => h.symm) hn hwA hk hcore
        (fun v hv => (a3 v hv).trans (card_le_card hFE)) (herr w hwE)
      exact except_step hT hw hwA (disjoint_of_subset_left hFE hd) a1 a2 a3 a4 a5 a6 g1 g3 g4 g5 g6
  exact key E subset_rfl

end LargeN
