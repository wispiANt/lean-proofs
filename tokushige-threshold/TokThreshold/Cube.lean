module

public import TokThreshold.Restriction

@[expose] public section

/-! Integrating functions of a section, keeping the original type of labels. -/
open Finset EF
namespace TokThreshold
noncomputable section
variable {n : ℕ} {A B : Family n} {C K X Y : PointSet n} {p : ℝ}

def atom (p : ℝ) (U X : PointSet n) := p^X.card * (1-p)^(U.card-X.card)

def avg (p : ℝ) (U : PointSet n) (f : PointSet n → ℝ) :=
  ∑ X ∈ U.powerset, atom p U X * f X

def ind (A : Family n) (X : PointSet n) : ℝ := if X ∈ A then 1 else 0

theorem avg_ind (A : Family n) (p : ℝ) : avg p univ (ind A) = μ p A := by
  simp only [avg,atom,ind,μ,powerset_univ,card_univ,Fintype.card_fin,mul_ite,
    mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem avg_const (U : PointSet n) (c : ℝ) (p : ℝ) : avg p U (fun _ => c) = c := by
  unfold avg atom
  rw [← sum_mul]
  have h := aboveSum p (1-p) ∅ U (empty_subset _)
  simp [show p+(1-p) = 1 by ring] at h
  rw [h,one_mul]

theorem avg_mono (hp : 0 ≤ p) (hh : p ≤ 1) (U : PointSet n)
    {f g : PointSet n → ℝ} (h : ∀ X ⊆ U, f X ≤ g X) :
    avg p U f ≤ avg p U g := by
  apply sum_le_sum
  intro X hx
  exact mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hx))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hh) _))

theorem mu_mono (hp : 0 ≤ p) (hh : p ≤ 1) (h : A ⊆ B) : μ p A ≤ μ p B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hh) _)

theorem mu_nonneg (hp : 0 ≤ p) (hh : p ≤ 1) (A : Family n) : 0 ≤ μ p A :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hh) _)

theorem avg_insert (p : ℝ) (U : PointSet n) (f : PointSet n → ℝ) {i : Fin n} (hi : i ∉ U) :
    avg p (insert i U) f =
    (1-p)*avg p U f + p*avg p U (fun X => f (insert i X)) := by
  unfold avg atom
  rw [sum_powerset_insert hi,card_insert_of_notMem hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun X hx => ?_
    have le := card_le_card (mem_powerset.mp hx)
    rw [show U.card+1-X.card = U.card-X.card+1 by omega,pow_succ]
    ring
  · refine sum_congr rfl fun X hx => ?_
    rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hx h)),Nat.add_sub_add_right,pow_succ]
    ring

theorem avg_split (p : ℝ) (U V : PointSet n) (f : PointSet n → ℝ) (h : Disjoint U V) :
    avg p (U ∪ V) f = avg p U (fun X => avg p V (fun Y => f (X ∪ Y))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [avg,atom]
  | @insert i U hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, avg_insert p _ _ (by simp [hi,h.1]), avg_insert p _ _ hi,
      ih f h.2, ih (fun X => f (insert i X)) h.2]
    simp only [insert_union]

/-- Free the coordinates of C after fixing the pattern K there. -/
def sec (A : Family n) (C K : PointSet n) : Family n :=
  univ.filter fun X => K ∪ (X \ C) ∈ A

@[simp] theorem mem_sec : X ∈ sec A C K ↔ K ∪ (X \ C) ∈ A := by simp [sec]

theorem Increasing.sec (h : Increasing A) (C K : PointSet n) :
    Increasing (TokThreshold.sec A C K) := by
  intro X hx Y hs
  exact mem_sec.mpr (h _ (mem_sec.mp hx) _
    (union_subset_union (Subset.refl _) (Finset.sdiff_subset_sdiff hs (Subset.refl _))))

theorem mu_sec (A : Family n) (C K : PointSet n) (p : ℝ) :
    μ p (sec A C K) = avg p Cᶜ (fun Y => ind A (K ∪ Y)) := by
  rw [← avg_ind,← union_compl C,avg_split p _ _ _ disjoint_compl_right]
  refine Eq.trans ?_ (avg_const C (avg p Cᶜ (fun Y => ind A (K ∪ Y))) p)
  refine sum_congr rfl fun X hx => congrArg (fun z => atom p C X * z) ?_
  refine sum_congr rfl fun Y hy => congrArg (fun z => atom p Cᶜ Y * z) ?_
  have he : (X ∪ Y) \ C = Y := by
    have h := mem_powerset.mp hx
    have h' := mem_powerset.mp hy
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun z => z.1.resolve_left (fun hi => z.2 (h hi)),
      fun hi => ⟨Or.inr hi,mem_compl.mp (h' hi)⟩⟩
  simp [ind,he]

theorem split_mass (A : Family n) (C : PointSet n) (p : ℝ) :
    μ p A = ∑ K ∈ C.powerset, atom p C K * μ p (sec A C K) := by
  rw [← avg_ind,← union_compl C,avg_split p _ _ _ disjoint_compl_right]
  simp only [mu_sec,avg]
end
end TokThreshold
