module
public import AsymmetricCovering.PrefixUniform
public import AsymmetricCovering.PrefixLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Average over a single syndrome index for the code and the missed set. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
open scoped Classical
noncomputable section
variable {D K : Type} [Fintype D] [DecidableEq D] [CommRing K] [DecidableEq K]
  [Fintype K] {t : ℕ}

def misses (A : Finset (Finset D)) (f : Word t → K) (v : D → K) (R : ℕ) (s : Fin R → K) :=
  univ.filter fun x => s ∉ hit A f v R x

def ratio (f : Word t → K) (x : Word t) := ((upLabels f x).card : ℝ) / Fintype.card K

def loss (A : Finset (Finset D)) (f : Word t → K) (v : D → K) (R : ℕ) (x : Blocks D t) :=
  1 - ((hit A f v R x).card : ℝ) / Fintype.card (Fin R → K)

def outerLoss (A : Finset (Finset D)) (R : ℕ) (a : Finset D) : ℝ :=
  if Liu.missed A R a then 1 else 0

theorem ratio_bound (f : Word t → K) (x : Word t) : ratio f x ∈ Set.Icc (0:ℝ) 1 := by
  unfold ratio
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (card_le_univ _))⟩

theorem loss_bound (A : Finset (Finset D)) (f : Word t → K) (v : D → K)
    (hv : ∀ i j, i ≠ j → IsUnit (v j - v i)) (R : ℕ) (x : Blocks D t) :
    loss A f v R x ≤ outerLoss A R (shape x) + ∑ i, (1 - ratio f (x i)) := by
  by_cases hx : Liu.missed A R (shape x)
  · rw [outerLoss,ite_eq_left hx,loss]
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => sub_nonneg.mpr (ratio_bound f _).2))
  rw [outerLoss,ite_eq_right hx,zero_add]
  obtain ⟨S,hS,hl⟩ := hit_count A f v hv R x hx
  apply le_trans _ (missing_all (fun i => ratio f (x i)) (fun _ => (ratio_bound f _).1)
    (fun _ => (ratio_bound f _).2) S)
  unfold ratio loss
  apply sub_le_sub_left
  rw [prod_div_distrib,prod_const,hS,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem center_total (ht : 0 < t) (A : Finset (Finset D)) (f : Word t → K) (v : D → K)
    (R : ℕ) :
    ∑ s : Fin R → K, ((centers A f v s).card:ℝ) =
    (2:ℝ)^(Fintype.card D*t) * (A.card / 2^Fintype.card D) := by
  let g := fun a => if a ∈ A then (1:ℝ) else 0
  have hg : ∑ a, g a = A.card := by simp [g]
  rw [← hg,← shape_sum ht g]
  simp only [centers,← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : shape x ∈ A <;> simp [g,hx]

theorem miss_total (A : Finset (Finset D)) (f : Word t → K) (v : D → K) (R : ℕ) :
    ∑ s : Fin R → K, ((misses A f v R s).card:ℝ) =
      Fintype.card (Fin R → K) * ∑ x, loss A f v R x := by
  simp only [misses,← sum_boole]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,loss,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  have hh := card_filter_add_card_filter_not (s := univ) (fun s => s ∈ hit A f v R x)
  rw [card_univ,filter_mem_eq_inter,univ_inter] at hh
  rw [eq_sub_iff_add_eq,add_comm]
  exact_mod_cast hh

end
end AsymmetricCovering.Prefix
