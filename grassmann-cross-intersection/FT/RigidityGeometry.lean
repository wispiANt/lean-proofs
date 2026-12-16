module

public import FT.Basic

@[expose] public section

/-! Elementary subspace extensions for the point-weight rigidity argument. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT.Rigid

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A B C : Submodule K V} {P Q : Gr K V 1} {k : ℕ}

lemma point_le (h : P.val ≤ Q.val) : P = Q :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (P.property.trans Q.property.symm))

lemma pt_disj (h : ¬ P.val ≤ A) : Disjoint P.val A := by
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  have hlt : P.val ⊓ A < P.val := lt_of_le_of_ne inf_le_left (fun e =>
    h (e ▸ (show P.val ⊓ A ≤ A from inf_le_right)))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [P.property] at this
  omega

lemma sup_dim (h : Disjoint A B) :
    finrank K (A ⊔ B : Submodule K V) = finrank K A + finrank K B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h.eq_bot, finrank_bot, add_zero] at this
  exact this

lemma join_pt (h : ¬ P.val ≤ A) :
    finrank K (A ⊔ P.val : Submodule K V) = finrank K A + 1 := by
  rw [sup_dim (pt_disj h).symm, P.property]

lemma join_eq (hPA : ¬ P.val ≤ A) (hQA : ¬ Q.val ≤ A) (hl : Q.val ≤ A ⊔ P.val) :
    A ⊔ Q.val = A ⊔ P.val :=
  Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left hl)
    ((join_pt hQA).trans (join_pt hPA).symm)

omit [FiniteDimensional K V] in
lemma line_in (h : ¬ A ≤ B) : ∃ P : Gr K V 1, P.val ≤ A ∧ ¬ P.val ≤ B := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (A : Set V) ⊆ B from h)
  have hx0 : x ≠ 0 := fun e => hx' (e.symm ▸ B.zero_mem)
  exact ⟨⟨K ∙ x, finrank_span_singleton hx0⟩, (Submodule.span_singleton_le_iff_mem _ _).mpr hx,
    fun le => hx' ((Submodule.span_singleton_le_iff_mem _ _).mp le)⟩

lemma between (h : A ≤ B) (hA : finrank K A ≤ k) (hB : k ≤ finrank K B) :
    ∃ H : Gr K V k, A ≤ H.val ∧ H.val ≤ B := by
  induction k, hA using Nat.le_induction with
  | base => exact ⟨⟨A, rfl⟩, le_rfl, h⟩
  | succ k _ ih =>
    obtain ⟨T, hAT, hTB⟩ := ih (by omega)
    have hn : ¬ B ≤ T.val := by
      intro h'
      have := Submodule.finrank_mono h'
      rw [T.property] at this
      omega
    obtain ⟨P, hp, ht⟩ := line_in hn
    exact ⟨⟨T.val ⊔ P.val, by rw [join_pt ht,T.property]⟩, hAT.trans le_sup_left, sup_le hTB hp⟩

lemma below (B : Submodule K V) (hB : k ≤ finrank K B) :
    ∃ H : Gr K V k, H.val ≤ B := by
  obtain ⟨H, _, h⟩ := between (bot_le : (⊥ : Submodule K V) ≤ B) (by simp) hB
  exact ⟨H, h⟩

lemma separator (hP : P.val ≤ C) (hQ : Q.val ≤ C) (hne : P ≠ Q)
    (hC : finrank K C = k + 1) :
    ∃ H : Gr K V k, P.val ≤ H.val ∧ H.val ≤ C ∧ ¬ Q.val ≤ H.val := by
  obtain ⟨D, hD, hcompl⟩ := (pt_disj (fun h : P.val ≤ Q.val => hne (point_le h))).exists_isCompl
  have hs : (C ⊓ D) ⊔ Q.val = C := by
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ hQ, sup_comm,
      hcompl.codisjoint.eq_top, top_inf_eq]
  have hd : Disjoint (C ⊓ D) Q.val := hcompl.disjoint.mono_left inf_le_right
  have hr := sup_dim hd
  rw [hs, Q.property, hC] at hr
  refine ⟨⟨C ⊓ D, by omega⟩, le_inf hP hD, inf_le_left, ?_⟩
  intro h
  have e := hd.eq_bot
  rw [inf_eq_right.mpr h] at e
  have := Q.property
  rw [e,finrank_bot] at this
  contradiction

lemma extend_disjoint (hp : ¬ P.val ≤ A) (hk : 1 ≤ k)
    (hn : finrank K A + k ≤ finrank K V) :
    ∃ B : Gr K V k, P.val ≤ B.val ∧ Disjoint A B.val := by
  obtain ⟨D, hD, hc⟩ := (pt_disj hp).exists_isCompl
  have := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨B, hpB, hBD⟩ := between hD (P.property.le.trans hk) (by omega)
  exact ⟨B, hpB, hc.disjoint.symm.mono_right hBD⟩

lemma meet_at (hP : P.val ≤ A) (hk : 1 ≤ k)
    (hn : finrank K A + k ≤ finrank K V) :
    ∃ B : Gr K V k, B.val ⊓ A = P.val := by
  obtain ⟨D, hc⟩ := exists_isCompl A
  have := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨T, ht⟩ := below D (show k - 1 ≤ finrank K D by omega)
  have hd := hc.disjoint.mono_right ht
  refine ⟨⟨P.val ⊔ T.val, ?_⟩, ?_⟩
  · rw [sup_dim (hd.mono_left hP), P.property, T.property]
    omega
  · change (P.val ⊔ T.val) ⊓ A = P.val
    rw [sup_inf_assoc_of_le _ hP, hd.symm.eq_bot, sup_bot_eq]

end FT.Rigid
