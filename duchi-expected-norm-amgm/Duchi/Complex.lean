module

public import Duchi.Optimum

@[expose] public section

/-! The positive inequalities also apply to complex Hilbert spaces.
Restriction to the underlying real space preserves each ordered product norm. -/
noncomputable section
namespace Duchi
open ContinuousLinearMap

lemma projection_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Op V) : Proj T ↔ IsStarProjection T :=
  ⟨fun h => ⟨h.idem,h.sym⟩, fun h => ⟨h.isSelfAdjoint,h.isIdempotentElem⟩⟩

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
local instance realInnerProduct : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance realFiniteDimensional : FiniteDimensional ℝ E := Module.Finite.trans ℂ E

def complexScore (A : Fin n → E →L[ℂ] E) (l : List (Fin n)) := ‖(l.map A).prod‖

omit [FiniteDimensional ℂ E] in
lemma restrictScore (A : Fin n → E →L[ℂ] E) :
    complexScore A = score (fun i => (A i).restrictScalars ℝ) := by
  funext l
  have e : (l.map A).prod.restrictScalars ℝ =
      (l.map fun i => (A i).restrictScalars ℝ).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons, ← ih]
      rfl
  unfold complexScore score
  rw [← e, norm_restrictScalars]

lemma restrictSym {T : E →L[ℂ] E} (h : IsSelfAdjoint T) :
    star (T.restrictScalars ℝ) = T.restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  change RCLike.re (inner ℂ x (T y)) = RCLike.re (inner ℂ (T x) y)
  rw [← adjoint_inner_left,← star_eq_adjoint,h]

lemma restrictProj {T : E →L[ℂ] E} (h : IsStarProjection T) :
    Proj (T.restrictScalars ℝ) := by
  refine ⟨restrictSym h.isSelfAdjoint, ?_⟩
  exact congrArg (fun S : E →L[ℂ] E => S.restrictScalars ℝ) h.isIdempotentElem.eq

theorem complex_positive (A : Fin n → E →L[ℂ] E) (P : ∀ i, IsStarProjection (A i))
    (l : List (Fin n)) (hl : l.Nodup) (hm : positive l.length n) (hn : 0 < n) :
    D l (complexScore A) ≤ W l.length (complexScore A) := by
  rw [restrictScore]
  exact proj_positive _ (fun i => restrictProj (P i)) l hl hm hn

theorem complex_psd_short (A : Fin n → E →L[ℂ] E)
    (S : ∀ i, IsSelfAdjoint (A i)) (P : ∀ i x, 0 ≤ RCLike.re (inner ℂ (A i x) x))
    (l : List (Fin n)) (hl : l.Nodup) (hm : l.length ≤ 3) (hn : 0 < n) :
    D l (complexScore A) ≤ W l.length (complexScore A) := by
  rw [restrictScore]
  exact psd_short _ (fun i => ⟨restrictSym (S i),fun x => P i x⟩) l hl hm hn

theorem complex_sharp_lower {M : ℝ} (hn : 96 ≤ n) (m : Minimum (α n) (γ n) M)
    (A : Fin n → E →L[ℂ] E) (P : ∀ i, IsStarProjection (A i))
    (l : List (Fin n)) (hl : l.Nodup) (h : l.length = 4) :
    coefficient n M * D l (complexScore A) ≤ W 4 (complexScore A) := by
  rw [restrictScore]
  exact sharp_lower hn m _ (fun i => restrictProj (P i)) l hl h

end Duchi
