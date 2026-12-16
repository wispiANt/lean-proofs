module

public import FT.RigidityMember

@[expose] public section

/-! Degree-one rigidity for both equality cases, following informal-proof.md Appendix A §2. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ} {P Q : Gr K V 1}
  {A B : Gr K V k} {F : Finset (Gr K V k)} {w : Gr K V 1 → ℝ}

namespace Rigid

lemma covered (hw : mass F w) (hA : A ∈ F) (hf : fiber F A) (hk : 1 ≤ k)
    (hn : 2*k ≤ finrank K V) {c : ℝ}
    (hacc : ∀ X : Gr K V 1, X.val ≤ A.val → w X = c)
    (hp : w P = c) : ∃ B ∈ F, P.val ≤ B.val := by
  by_cases h : P.val ≤ A.val
  · exact ⟨A,hA,h⟩
  obtain ⟨H,hH⟩ := below A.val (show k-1 ≤ finrank K A.val by rw [A.property]; omega)
  obtain ⟨B,hB,he⟩ := extension hw hf hk hn H hH h
  refine ⟨B, hw.mem ?_, hB⟩
  rw [he, hp, wt_const (fun X hx => hacc X (hx.trans hH)), ← hw.one hA, wt_const hacc]
  ring

lemma line_extend (hw : mass F w) (hA : A ∈ F) (hf : fiber F A) (hk : 1 ≤ k)
    (hn : 2*k ≤ finrank K V) {c : ℝ}
    (hacc : ∀ X : Gr K V 1, X.val ≤ A.val → w X = c)
    (hp : w P = c) (hl : Q.val ≤ A.val ⊔ P.val) :
    ∃ B ∈ F, Q.val ≤ B.val := by
  by_cases hq : Q.val ≤ A.val
  · exact ⟨A,hA,hq⟩
  have hp' : ¬P.val ≤ A.val := by
    intro h
    rw [sup_eq_left.mpr h] at hl
    contradiction
  exact covered hw hA hf hk hn hacc ((fiber_equal hw hf hk hn hp' hq hl).symm.trans hp)

lemma union_space (hw : mass F w) (hne : F.Nonempty) (hf : ∀ A ∈ F, fiber F A)
    (hk : 1 ≤ k) (hn : 2*k ≤ finrank K V)
    {c : ℝ} (hacc : ∀ A ∈ F, ∀ X : Gr K V 1, X.val ≤ A.val → w X = c) :
    ∃ D : Submodule K V, ∀ x : V, x ∈ D ↔ ∃ A ∈ F, x ∈ A.val := by
  obtain ⟨A,hA⟩ := hne
  refine ⟨{
    carrier := {x | ∃ A ∈ F, x ∈ A.val}
    zero_mem' := ⟨A,hA,A.val.zero_mem⟩
    add_mem' := ?_
    smul_mem' := ?_}, fun _ => Iff.rfl⟩
  · rintro x y ⟨B,hB,hx⟩ ⟨C,hC,hy⟩
    by_cases h0 : y = 0
    · exact ⟨B,hB, by simpa [h0]⟩
    by_cases h0' : x + y = 0
    · exact ⟨B,hB, by rw [h0']; exact B.val.zero_mem⟩
    let Y : Gr K V 1 := ⟨K ∙ y, finrank_span_singleton h0⟩
    let Z : Gr K V 1 := ⟨K ∙ (x+y), finrank_span_singleton h0'⟩
    have hyC : Y.val ≤ C.val := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
    have hle : Z.val ≤ B.val ⊔ Y.val :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.add_mem_sup hx (Submodule.mem_span_singleton_self y))
    obtain ⟨E,hE,hz⟩ := line_extend hw hB (hf B hB) hk hn (hacc B hB) (hacc C hC Y hyC) hle
    exact ⟨E,hE,(Submodule.span_singleton_le_iff_mem _ _).mp hz⟩
  · rintro a x ⟨B,hB,hx⟩
    exact ⟨B,hB,B.val.smul_mem a hx⟩

lemma uniform_space (hw : mass F w) (hA : A ∈ F)
    {c : ℝ} (hacc : ∀ A ∈ F, ∀ X : Gr K V 1, X.val ≤ A.val → w X = c)
    {D : Submodule K V} (hD : ∀ x : V, x ∈ D ↔ ∃ A ∈ F, x ∈ A.val) :
    (∀ B : Gr K V k, B ∈ F ↔ B.val ≤ D) ∧ (∀ X : Gr K V 1, X.val ≤ D → w X = c) := by
  have hc (X : Gr K V 1) (hx : X.val ≤ D) : w X = c := by
    have hne : X.val ≠ ⊥ := by
      rw [Ne, ← Submodule.finrank_eq_zero, X.property]
      omega
    obtain ⟨x,hxX,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨B,hB,hxB⟩ := (hD x).mp (hx hxX)
    let Y : Gr K V 1 := ⟨K ∙ x, finrank_span_singleton hx0⟩
    have hYX : Y = X := point_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxX)
    rw [← hYX]
    exact hacc B hB Y ((Submodule.span_singleton_le_iff_mem _ _).mpr hxB)
  refine ⟨fun B => ⟨fun hB x hx => (hD x).mpr ⟨B,hB,hx⟩, ?_⟩, hc⟩
  intro hB
  apply hw.mem
  rw [wt_const (fun X hx => hc X (hx.trans hB)), ← hw.one hA, wt_const (hacc A hA),
    pts_card_eq (B.property.trans A.property.symm)]

lemma codim (hw : mass F w) (hA : A ∈ F) (hf : fiber F A)
    (hk : 2 ≤ k) (hn : 2*k ≤ finrank K V)
    {D : Submodule K V} (hD : D ≠ ⊤) (hm : ∀ B : Gr K V k, B ∈ F ↔ B.val ≤ D)
    {c : ℝ} (hc : ∀ X : Gr K V 1, X.val ≤ D → w X = c) :
    finrank K D + 1 = finrank K V := by
  have had := (hm A).mp hA
  obtain ⟨H,hH⟩ := below A.val (show k-1 ≤ finrank K A.val by rw [A.property]; omega)
  have ht : H.val < A.val := lt_of_le_of_ne hH (by
    intro he
    have := H.property
    rw [he, A.property] at this
    omega)
  let a : ℝ := (inside 1 A.val).card
  let b : ℝ := (inside 1 H.val).card
  have hab : 0 < a - b := sub_pos.mpr (pts_lt ht)
  have ha : a * c = 1 := (wt_const (fun X hx => hc X (hx.trans had))).symm.trans (hw.one hA)
  have aux (X : Gr K V 1) (hx : ¬ X.val ≤ D) : b*c + (a-b) * w X = 0 := by
    obtain ⟨B,hB,he⟩ := extension hw hf (by omega) hn H hH (show ¬ X.val ≤ A.val from
      fun he => hx (he.trans had))
    have hBn : B ∉ F := fun h => hx (hB.trans ((hm B).mp h))
    rw [hw.zero hBn, wt_const (fun Y hy => hc Y (hy.trans (hH.trans had)))] at he
    exact he.symm
  obtain ⟨X,_,hX⟩ := line_in (show ¬ (⊤ : Submodule K V) ≤ D by simpa using hD)
  have hxc : w X < c := by
    apply lt_of_mul_lt_mul_left _ hab.le
    linarith [aux X hX]
  have hlt := Submodule.finrank_lt hD
  by_contra he
  obtain ⟨U,hu⟩ := exists_isCompl D
  have hu' := Submodule.finrank_add_eq_of_isCompl hu
  obtain ⟨T,hT⟩ := below U (show 2 ≤ finrank K U by omega)
  obtain ⟨J,hJ⟩ := below H.val (show k-2 ≤ finrank K H.val by rw [H.property]; omega)
  have hJD := hJ.trans (hH.trans had)
  have hdis := hu.disjoint.mono_right hT
  let B : Gr K V k := ⟨J.val ⊔ T.val, by
    rw [sup_dim (hdis.mono_left hJD), J.property, T.property]; omega⟩
  have heq : wt w B.val = wt w J.val +
      (((inside 1 B.val).card : ℝ) - (inside 1 J.val).card) * w X := by
    apply wt_diff (show J.val ≤ B.val from le_sup_left)
    intro Y hy hny
    have hyD : ¬ Y.val ≤ D := by
      intro h
      have := le_inf hy h
      change Y.val ≤ (J.val ⊔ T.val) ⊓ D at this
      rw [sup_inf_assoc_of_le _ hJD, hdis.symm.eq_bot, sup_bot_eq] at this
      contradiction
    apply mul_left_cancel₀ hab.ne'
    linarith [aux Y hyD, aux X hX]
  rw [wt_const (fun Y hy => hc Y (hy.trans hJD)), pts_card_eq (B.property.trans A.property.symm)] at heq
  have hj : ((inside 1 J.val).card : ℝ) < b := pts_lt (lt_of_le_of_ne hJ (by
    intro e
    have := J.property
    rw [e, H.property] at this
    omega))
  change wt w B.val = ((inside 1 J.val).card : ℝ) * c + (a - (inside 1 J.val).card) * w X at heq
  linarith [hw.nonneg B, aux X hX, mul_pos (sub_pos.mpr hj) (sub_pos.mpr hxc)]

end Rigid

open Rigid

/-- The common equality classification for two-family and repeated projection arguments. -/
theorem rigidity (F : Finset (Gr K V k)) (hk : 2 ≤ k) (hn : 2*k ≤ finrank K V)
    (hne : F.Nonempty) (hw : ind F ∈ points K V k)
    (hfib : ∀ A ∈ F, ∀ B C : Gr K V k, Disjoint A.val B.val → Disjoint A.val C.val →
      A.val ⊔ B.val = A.val ⊔ C.val → (B ∈ F ↔ C ∈ F))
    (hproper : ∀ A ∈ F, ∃ B : Gr K V k, Disjoint A.val B.val ∧ B ∉ F) :
    (∃ P : Gr K V 1, ∀ B : Gr K V k, B ∈ F ↔ P.val ≤ B.val) ∨
    (∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧ ∀ B : Gr K V k, B ∈ F ↔ B.val ≤ D) := by
  by_cases hs : fullStar F
  · exact .inl hs
  right
  have hk' : 1 ≤ k := by omega
  obtain ⟨w,hw⟩ := mass_of_points hk' hw
  change mass F w at hw
  obtain ⟨A,hA⟩ := hne
  let c : ℝ := ((inside 1 A.val).card : ℝ)⁻¹
  have hacc (B : Gr K V k) (hB : B ∈ F) (X : Gr K V 1) (hx : X.val ≤ B.val) : w X = c := by
    have h := hw.one hB
    rw [wt_const (fun Y hy => uniform_at hw hB (hfib B hB) hk' hn (hproper B hB) hs Y X hy hx),
      pts_card_eq (B.property.trans A.property.symm)] at h
    exact eq_inv_of_mul_eq_one_right h
  obtain ⟨D,hD⟩ := union_space hw ⟨A,hA⟩ hfib hk' hn hacc
  obtain ⟨hm,hc⟩ := uniform_space hw hA hacc hD
  have hD' : D ≠ ⊤ := by
    obtain ⟨B,_,hB⟩ := hproper A hA
    intro he
    exact hB ((hm B).mpr (he.symm ▸ le_top))
  exact ⟨D,codim hw hA (hfib A hA) hk hn hD' hm hc,hm⟩

end FT
