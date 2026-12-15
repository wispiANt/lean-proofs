module

public import MatchingDiameter.Basic

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {V : Type} (A B : Matching V)

lemma orbit_separate [Fintype V] (x : V) : ¬ SameCycle (A.p * B.p) x (A.p x) := by
  intro h
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  suffices ∀ m : ℕ, ∀ y, ((A.p * B.p)^m) y ≠ A.p y from this k x hk
  intro m
  induction m using Nat.twoStepInduction with
  | zero => intro y h; exact A.free y h.symm
  | one =>
    intro y h
    exact B.free y (A.p.injective (by simpa using h))
  | more m ih _ =>
    intro y h
    rw [pow_succ', pow_succ, mul_apply, mul_apply, mul_apply] at h
    have hh := A.p.injective h
    apply ih (A.p (B.p y))
    rw [A.twice]
    exact B.p.injective (by rw [B.twice]; exact hh)

variable [Fintype V]

lemma coloring : ∃ C : V → Prop, (∀ x, C (A.p x) ↔ ¬ C x) ∧
    (∀ x, C (B.p x) ↔ ¬ C x) := by
  classical
  let P := A.p * B.p
  let r : V → V := fun x => (Quotient.mk (SameCycle.setoid P) x).out
  have eq (x y) : r x = r y ↔ P.SameCycle x y := by
    constructor
    · intro h
      apply Quotient.exact (s := SameCycle.setoid P)
      rw [← Quotient.out_eq (Quotient.mk (SameCycle.setoid P) x),
          ← Quotient.out_eq (Quotient.mk (SameCycle.setoid P) y)]
      exact congrArg (Quotient.mk _) h
    · intro h
      exact congrArg Quotient.out (Quotient.sound (s := SameCycle.setoid P) h)
  let f := Fintype.equivFin V
  refine ⟨fun x => f (r x) < f (r (A.p x)), ?_, ?_⟩
  · intro x
    dsimp only
    rw [A.twice, not_lt, lt_iff_le_and_ne]
    simp [Ne.symm (show r x ≠ r (A.p x) from fun h => orbit_separate A B x ((eq _ _).mp h))]
  · intro x
    have h1 : r (B.p x) = r (A.p x) := (eq _ _).mpr (by
      rw [← sameCycle_apply_left]; simp [P, B.twice _, SameCycle.refl])
    have h2 : r (A.p (B.p x)) = r x := (eq _ _).mpr (by
      change SameCycle P (P x) x; simp [SameCycle.refl])
    dsimp only
    rw [h1,h2, not_lt, lt_iff_le_and_ne]
    simp [Ne.symm (show r x ≠ r (A.p x) from fun h => orbit_separate A B x ((eq _ _).mp h))]

theorem chart_exists {n : ℕ} (hn : Fintype.card V = 2*n) :
    ∃ s : Perm (Fin n), Chart A B s := by
  classical
  obtain ⟨C,ha,hb⟩ := coloring A B
  let a : Subtype C ≃ {x // ¬ C x} :=
    ⟨fun x => ⟨A.p x, by simp [ha,x.property]⟩,
     fun x => ⟨A.p x, (ha _).mpr x.property⟩,
     fun x => Subtype.ext (A.twice _), fun x => Subtype.ext (A.twice _)⟩
  let e : Subtype C ⊕ Subtype C ≃ V := (Equiv.sumCongr (Equiv.refl _) a).trans (Equiv.sumCompl C)
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, hn] at hc
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (Subtype C) = n by omega)).symm
  let g : Perm (Subtype C) :=
    ⟨fun x => ⟨A.p (B.p x), by simp [ha,hb,x.property]⟩,
     fun x => ⟨B.p (A.p x), by simp [ha,hb,x.property]⟩,
     fun x => Subtype.ext (by simp [A.twice _, B.twice _]),
     fun x => Subtype.ext (by simp [A.twice _, B.twice _])⟩
  let u := (Equiv.sumCongr f f).trans e
  refine ⟨f.symm.permCongr g,u,relabel_eq _ _ _ ?_,relabel_eq _ _ _ ?_⟩
  · rintro (x|x)
    · rfl
    · exact (A.twice _).symm
  · rintro (x|x)
    · change A.p (f (f.symm (g (f x)))).val = B.p (f x).val
      rw [apply_symm_apply]; exact A.twice _
    · change (f (f.symm (g.symm (f x)))).val = B.p (A.p (f x).val)
      rw [apply_symm_apply]; rfl
end MatchingDiameter
