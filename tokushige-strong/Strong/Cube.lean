module

public import Strong.Exact
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Tactic.FinCases

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n : ℕ} {p : ℝ}

def avg (p : ℝ) (D : PointSet n) (f : PointSet n → ℝ) :=
  ∑ X ∈ D.powerset, p^X.card * (1-p)^(D.card-X.card) * f X

theorem split (p : ℝ) {D : PointSet n} {x : Fin n} (hx : x ∉ D) (f : PointSet n → ℝ) :
    avg p (insert x D) f = (1-p)*avg p D f + p*avg p D (fun X => f (insert x X)) := by
  have out (X) (h : X ∈ D.powerset) : x ∉ X := notMem_mono (mem_powerset.mp h) hx
  have dis : Disjoint D.powerset (D.powerset.image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro X h e
    obtain ⟨Y,_,rfl⟩ := mem_image.mp e
    exact out _ h (mem_insert_self _ _)
  unfold avg
  rw [powerset_insert, sum_union dis, sum_image, card_insert_of_notMem hx, mul_sum, mul_sum]
  · congr 1
    · refine sum_congr rfl fun X h => ?_
      have := card_le_card (mem_powerset.mp h)
      rw [show D.card+1-X.card = D.card-X.card+1 by omega,pow_succ]
      ring
    · refine sum_congr rfl fun X h => ?_
      rw [card_insert_of_notMem (out _ h), Nat.add_sub_add_right, pow_succ]
      ring
  · intro X h Y k e
    simpa [out X h,out Y k] using congrArg (fun Z : PointSet n => Z.erase x) e

theorem avg_one (p : ℝ) (D : PointSet n) : avg p D (fun _ => 1) = 1 := by
  induction D using Finset.induction_on with
  | empty => simp [avg]
  | @insert x D hx ih => rw [split p hx,ih]; ring

def ind (A : Family n) (X : PointSet n) : ℝ := if X ∈ A then 1 else 0

theorem mass (p : ℝ) (A : Family n) : μ p A = avg p univ (ind A) := by
  simp [avg,ind,mul_ite,μ]

theorem positive_avg (hp : 0 < p) (hu : p ≤ 1/2) (D : PointSet n)
    {f : PointSet n → ℝ} (hf : ∀ X, 0 ≤ f X) : 0 ≤ avg p D f := by
  have : 0 ≤ 1-p := by linarith
  exact sum_nonneg fun X _ => mul_nonneg (by positivity) (hf X)

theorem mass_nn (hp : 0 < p) (hu : p ≤ 1/2) (A : Family n) : 0 ≤ μ p A := by
  rw [mass]
  exact positive_avg hp hu _ (fun X => by simp [ind]; split <;> norm_num)

theorem mono_mass (hp : 0 < p) (hu : p ≤ 1/2) {A B : Family n} (h : A ⊆ B) :
    μ p A ≤ μ p B := by
  have : 0 ≤ 1-p := by linarith
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem mass_le (hp : 0 < p) (hu : p ≤ 1/2) (A : Family n) : μ p A ≤ 1 := by
  refine (mono_mass hp hu (subset_univ A)).trans ?_
  rw [mass]
  rw [show ind (univ : Family n) = fun _ => 1 by funext X; simp [ind],avg_one]

theorem avg_sub (p : ℝ) (D : PointSet n) (f g : PointSet n → ℝ) :
    avg p D (fun X => f X - g X) = avg p D f - avg p D g := by
  simp [avg,mul_sub,sum_sub_distrib]

/-- Dual finite coupling. At each tail bit use 10, 01, 00. -/
theorem pair_bound (hp : 0 < p) (hu : p ≤ 1/2) (D : PointSet n)
    (f g : PointSet n → ℝ)
    (h : ∀ X ⊆ D, ∀ Y ⊆ D, Disjoint X Y → 1 ≤ f X + g Y) :
    1 ≤ avg p D f + avg p D g := by
  induction D using Finset.induction_on generalizing f g with
  | empty => simpa [avg] using h ∅ Subset.rfl ∅ Subset.rfl (by simp)
  | @insert x D hx ih =>
    have sub := subset_insert x D
    have h₀ := ih f g fun X u Y v d => h X (u.trans sub) Y (v.trans sub) d
    have h₁ := ih (fun X => f (insert x X)) g fun X u Y v d =>
      h _ (insert_subset_insert x u) _ (v.trans sub)
        (disjoint_insert_left.mpr ⟨notMem_mono v hx,d⟩)
    have h₂ := ih f (fun Y => g (insert x Y)) fun X u Y v d =>
      h _ (u.trans sub) _ (insert_subset_insert x v)
        (disjoint_insert_right.mpr ⟨notMem_mono u hx,d⟩)
    rw [split p hx,split p hx]
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-2*p by linarith),
      mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le]

/-- Prescribing an exact pattern costs at most the reciprocal of p^|C|. -/
theorem force (hp : 0 < p) (hu : p ≤ 1/2) (C D U : PointSet n)
    (hd : Disjoint C D) (hs : U ⊆ C) (f : PointSet n → ℝ) (hf : ∀ X, 0 ≤ f X) :
    p^C.card * avg p D (fun X => f (U ∪ X)) ≤ avg p (C ∪ D) f := by
  induction C using Finset.induction_on generalizing U f with
  | empty =>
    have : U = ∅ := by simpa using hs
    simp [this]
  | @insert x C hx ih =>
    obtain ⟨hxD,hcd⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hx,pow_succ',mul_assoc,insert_union,
      split p (show x ∉ C ∪ D by simp [hx,hxD])]
    by_cases e : x ∈ U
    · have h := ih (U.erase x) hcd (by
        intro y hy
        exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1)
        (fun X => f (insert x X)) (fun X => hf _)
      simp only [← insert_union,insert_erase e] at h
      exact (mul_le_mul_of_nonneg_left h hp.le).trans
        (le_add_of_nonneg_left (mul_nonneg (by linarith) (positive_avg hp hu _ hf)))
    have h := ih U hcd (by
      intro y hy
      exact (mem_insert.mp (hs hy)).resolve_left (by rintro rfl; contradiction)) f hf
    exact (mul_le_mul_of_nonneg_left h hp.le).trans
      ((mul_le_mul_of_nonneg_right (by linarith : p ≤ 1-p) (positive_avg hp hu _ hf)).trans
        (le_add_of_nonneg_right (mul_nonneg hp.le (positive_avg hp hu _ (fun X => hf _)))))
end Tokushige
