module

public import ChanPak.Interfaces
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

@[expose] public section


/-! Difference constraints on a finite coordinate space. A missing endpoint means zero.
Conjunction concatenates systems, and universal quantification uses a disjoint union of rows.
Tau Ceti's signed incidence criterion applies to the transpose. -/
open Set
open scoped Classical Matrix
noncomputable section
namespace ChanPak.Systems
variable {ι : Type}

private structure Row (ι : Type) where
  pos : Option ι
  neg : Option ι
  rhs : Fin 4

private def evalAt (f : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => f i

private def Row.holds (a : Row ι) (f : ι → ℝ) : Prop :=
  evalAt f a.pos - evalAt f a.neg ≤ (a.rhs.val : ℝ)

private def Desc (p : (ι → ℝ) → Prop) : Prop :=
  ∃ (α : Type) (_ : Finite α) (A : α → Row ι), ∀ f, p f ↔ ∀ i, (A i).holds f

private theorem desc_and {p q : (ι → ℝ) → Prop} (hp : Desc p) (hq : Desc q) :
    Desc (fun f => p f ∧ q f) := by
  obtain ⟨α, _, A, ha⟩ := hp
  obtain ⟨β, _, B, hb⟩ := hq
  exact ⟨α ⊕ β, inferInstance, Sum.elim A B, fun f => by simp [Sum.forall, ha, hb]⟩

private theorem desc_all {α : Type} [Finite α] {p : (ι → ℝ) → α → Prop}
    (hp : ∀ a, Desc (fun f => p f a)) : Desc (fun f => ∀ a, p f a) := by
  unfold Desc at hp
  choose β hβ A hA using hp
  let : ∀ a, Finite (β a) := hβ
  exact ⟨Σ a, β a, inferInstance, fun b => A b.1 b.2, fun f => by simp [Sigma.forall, hA]⟩

private theorem desc_imp {r : Prop} {p : (ι → ℝ) → Prop} (hp : Desc p) :
    Desc (fun f => r → p f) := by
  by_cases h : r
  · simpa [h] using hp
  · exact ⟨Empty, inferInstance, Empty.elim, fun f => by simp [h]⟩

private theorem desc_row (a : Row ι) : Desc (fun f => a.holds f) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => ⟨fun h _ => h, fun h => h ()⟩⟩

private theorem desc_le (i j : ι) : Desc (fun f => f i ≤ f j) := by
  simpa [Row.holds, evalAt, sub_nonpos] using desc_row (ι := ι) ⟨some i, some j, 0⟩

private theorem desc_sub (i j : ι) (p : Fin 4) :
    Desc (fun f => f i - f j ≤ (p.val : ℝ)) :=
  desc_row (ι := ι) ⟨some i, some j, p⟩

private theorem desc_box (i : ι) (p : Fin 4) :
    Desc (fun f => f i ∈ Icc 0 (p.val : ℝ)) := by
  simpa [Row.holds, evalAt, mem_Icc] using
    desc_and (desc_row (ι := ι) ⟨none, some i, 0⟩) (desc_row ⟨some i, none, p⟩)

private def support : Option ι → Set ι
  | none => ∅
  | some i => {i}

private theorem support_small (j : Option ι) : (support j).Subsingleton := by
  cases j <;> simp [support]

private theorem sum_support [Fintype ι] (i : Option ι) (f : ι → ℝ) :
    ∑ j : ι, (((support i).indicator (1 : ι → ℤ) j : ℤ) : ℝ) * f j = evalAt f i := by
  cases i <;> simp [support, evalAt, Set.indicator, ite_mul]

private theorem tu_of_desc [Fintype ι] {s : Set (ι → ℝ)} (h : Desc (fun f => f ∈ s)) :
    IsTURegion s := by
  obtain ⟨α, _, A, hA⟩ := h
  let := Fintype.ofFinite α
  let n := Fintype.card α
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let M : Matrix (Fin n) ι ℤ := Matrix.of fun i j =>
    (support (A (e i)).pos).indicator 1 j - (support (A (e i)).neg).indicator 1 j
  refine ⟨n, M, fun i => (A (e i)).rhs, ?_, ?_⟩
  · have ht : Mᵀ.IsTotallyUnimodular :=
      Matrix.isTotallyUnimodular_of_col_eq_indicator_sub_indicator fun i =>
        ⟨_, _, support_small (A (e i)).pos, support_small (A (e i)).neg, fun _ => rfl⟩
    exact ht.transpose
  · ext f
    refine (hA f).trans ?_
    rw [← e.forall_congr_right]
    simp only [mem_ofPred_eq, Row.holds, M, Matrix.of_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib, sum_support]

theorem tu_region (P Q : Marked) (p q d t : Fin 4)
    (ht : (p.val : ℝ) + q.val = t.val) :
    IsTURegion (region P Q p.val q.val d.val) := by
  apply tu_of_desc
  simp only [region, mem_ofPred_eq, ht]
  refine desc_and (desc_all fun i => desc_box _ _) ?_
  refine desc_and (desc_all fun j => desc_box _ _) ?_
  refine desc_and ?_ (desc_and ?_ (desc_and (desc_box _ _) ?_))
  · exact desc_all fun _ => desc_all fun _ => desc_imp (desc_le _ _)
  · exact desc_all fun _ => desc_all fun _ => desc_imp (desc_le _ _)
  refine desc_and (desc_all fun _ => desc_imp (desc_le _ _)) ?_
  exact desc_and (desc_all fun _ => desc_imp (desc_sub _ _ _)) (desc_box _ _)

end ChanPak.Systems
