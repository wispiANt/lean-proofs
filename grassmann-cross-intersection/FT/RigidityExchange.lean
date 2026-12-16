module

public import FT.RigidityGeometry
public import FT.Counts

@[expose] public section

/-! Hyperplane exchange and point weights in disjoint projection fibers. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT.Rigid

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {A C : Submodule K V} {P Q : Gr K V 1} {k : ℕ}

def wt (w : Gr K V 1 → ℝ) (A : Submodule K V) : ℝ := ∑ P ∈ inside 1 A, w P

@[simp] lemma in_pts (X : Gr K V 1) (A : Submodule K V) :
    X ∈ inside 1 A ↔ X.val ≤ A := by simp [inside]

def flags (k : ℕ) (C A : Submodule K V) : Finset (Gr K V k) :=
  univ.filter fun H => A ≤ H.val ∧ H.val ≤ C

@[simp] lemma in_flags (H : Gr K V k) (C A : Submodule K V) :
    H ∈ flags k C A ↔ A ≤ H.val ∧ H.val ≤ C := by simp [flags]

lemma flag_count (k : ℕ) {B : Submodule K V} (hA : A ≤ C) (hB : B ≤ C)
    (he : finrank K A = finrank K B) :
    (flags k C A).card = (flags k C B).card :=
  incidence_uniform_inside C A B k hA hB he

lemma flag_sum (w : Gr K V 1 → ℝ) (k : ℕ) (C A : Submodule K V) :
    ∑ H ∈ flags k C A, wt w H.val =
    ∑ X ∈ inside 1 C, ((flags k C (A ⊔ X.val)).card : ℝ) * w X := by
  calc
    _ = ∑ H ∈ flags k C A, ∑ X ∈ inside 1 C, if X.val ≤ H.val then w X else 0 := by
      apply sum_congr rfl
      intro H hH
      rw [← sum_filter, wt]
      apply sum_congr _ (fun _ _ => rfl)
      ext X
      simp only [mem_filter, in_pts]
      exact ⟨fun hx => ⟨hx.trans ((in_flags _ _ _).mp hH).2, hx⟩, And.right⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro X _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have eq : {H ∈ flags k C A | X.val ≤ H.val} = flags k C (A ⊔ X.val) := by
        ext H
        simp only [mem_filter, in_flags, sup_le_iff]
        exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩
      rw [eq]

/-- Equal masses on hyperplanes separating two points force equal point weights. -/
lemma exchange (w : Gr K V 1 → ℝ) (hP : P.val ≤ C) (hQ : Q.val ≤ C)
    (hc : finrank K C = k + 1) (d : ℝ)
    (h : ∀ H : Gr K V k, H.val ≤ C →
      ((P.val ≤ H.val ∧ ¬Q.val ≤ H.val) ∨ (Q.val ≤ H.val ∧ ¬P.val ≤ H.val)) →
      wt w H.val = d) : w P = w Q := by
  by_cases e : P = Q
  · rw [e]
  have hpq := flag_count k hP hQ (P.property.trans Q.property.symm)
  have aux {X Y : Gr K V 1} (he : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) :
      ∑ H ∈ flags k C (P.val ⊔ Q.val), (wt w H.val - d) =
      ∑ H ∈ flags k C X.val, (wt w H.val - d) := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply sum_subset
      · intro H hH
        simp only [in_flags, sup_le_iff] at hH ⊢
        exact ⟨hH.1.1, hH.2⟩
      intro H hH hn
      simp only [in_flags, sup_le_iff] at hH hn
      exact sub_eq_zero.mpr (h H hH.2 (.inl ⟨hH.1, fun hy => hn ⟨⟨hH.1,hy⟩,hH.2⟩⟩))
    · apply sum_subset
      · intro H hH
        simp only [in_flags, sup_le_iff] at hH ⊢
        exact ⟨hH.1.2, hH.2⟩
      intro H hH hn
      simp only [in_flags, sup_le_iff] at hH hn
      exact sub_eq_zero.mpr (h H hH.2 (.inr ⟨hH.1, fun hy => hn ⟨⟨hy,hH.1⟩,hH.2⟩⟩))
  have eq := (aux (X := P) (Y := Q) (.inl ⟨rfl,rfl⟩)).symm.trans
    (aux (X := Q) (Y := P) (.inr ⟨rfl,rfl⟩))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hpq, sub_left_inj, flag_sum] at eq
  have eq0 := sub_eq_zero.mpr eq
  rw [← sum_sub_distrib, ← add_sum_erase _ _ ((in_pts P C).mpr hP),
    ← add_sum_erase _ _ (show Q ∈ (inside 1 C).erase P by simp [Ne.symm e, hQ])] at eq0
  have rest : ∀ X ∈ ((inside 1 C).erase P).erase Q,
      ((flags k C (P.val ⊔ X.val)).card : ℝ) * w X -
      ((flags k C (Q.val ⊔ X.val)).card : ℝ) * w X = 0 := by
    intro X hX
    simp only [mem_erase, in_pts] at hX
    have hp : ¬ X.val ≤ P.val := fun h => hX.2.1 (point_le h)
    have hq : ¬ X.val ≤ Q.val := fun h => hX.1 (point_le h)
    rw [flag_count k (sup_le hP hX.2.2) (sup_le hQ hX.2.2)
      (by rw [join_pt hp, join_pt hq, P.property, Q.property]), sub_self]
  rw [sum_eq_zero rest, sup_idem, sup_idem, sup_comm Q.val P.val, hpq] at eq0
  have lt : (flags k C (P.val ⊔ Q.val)).card < (flags k C Q.val).card := by
    apply card_lt_card
    constructor
    · intro H hH
      simp only [in_flags, sup_le_iff] at hH ⊢
      exact ⟨hH.1.2, hH.2⟩
    · obtain ⟨H,hQH,hHC,hPH⟩ := separator hQ hP (Ne.symm e) hc
      intro hsub
      have := hsub ((in_flags H C Q.val).mpr ⟨hQH,hHC⟩)
      simp [sup_le_iff, hPH] at this
  have hlt : ((flags k C (P.val ⊔ Q.val)).card : ℝ) < (flags k C Q.val).card :=
    Nat.cast_lt.mpr lt
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((flags k C Q.val).card -
    ((flags k C (P.val ⊔ Q.val)).card : ℝ)) * (w P - w Q) = 0 by linarith)).resolve_left
  exact ne_of_gt (sub_pos.mpr hlt)

end FT.Rigid
