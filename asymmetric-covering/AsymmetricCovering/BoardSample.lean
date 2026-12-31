module
public import AsymmetricCovering.BoardResidual
import Mathlib.Tactic.Ring
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) {κ : I} (z : Space I K) (w : K) (a : Dir F I)
  (c : I → U)

abbrev LineSample (F I K U : Type) [Field F] :=
  (K → Bool) × (Space I K → Bool) × Exclusions F I K U

def lineCheck (κ : I) (s : LineSample F I K U) (x : K) :=
  if s.1 x = true ∧ T.remM z w a κ x s.2.1 ∧ T.remB z w a c κ x s.2.2 then (1:ℝ) else 0

variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (l : K → Bool → ℝ) (hl : ∀ b, ∑ u, l b u = 1)

def linePMF (s : LineSample F I K U) := mass l s.1 * weights p t s.2

include hp ht hl in
omit [Field I] [Field K] in
theorem line_sum : (∑ s, linePMF p t l s) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [linePMF,← mul_sum,weights_sum p hp t ht,mul_one]
  rw [Cells.total]
  simp only [hl,prod_const_one]

omit [Field I] [Field K] in
theorem three_events (R : (K → Bool) → Prop) (M : (Space I K → Bool) → Prop)
    (B : Exclusions F I K U → Prop) :
    (∑ s, linePMF p t l s * if R s.1 ∧ M s.2.1 ∧ B s.2.2 then (1:ℝ) else 0) =
      prob l R * (prob p M * prob t B) := by
  rw [Fintype.sum_prod_type,prob,prob,prob,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type,sum_mul,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hr : R r <;> by_cases hm : M m <;> by_cases hb : B b <;>
    simp [linePMF,weights,hr,hm,hb]

omit [Field K] [Fintype K] in
theorem one_local (x : K) : event {x} (fun m : K → Bool => m x = true) :=
  fun m n h => by dsimp only; rw [h _ (mem_singleton_self x)]

include hp ht hl in
theorem line_pair (x y : K) (hne : x ≠ y)
    (hm : Disjoint (T.lineMarks κ z w a x) (T.lineMarks κ z w a y))
    (hb : Disjoint (T.lineBlocks κ z w a x) (T.lineBlocks κ z w a y)) :
    (∑ s, linePMF p t l s * (T.lineCheck z w a c κ s x * T.lineCheck z w a c κ s y)) =
    (∑ s, linePMF p t l s * T.lineCheck z w a c κ s x) *
      (∑ s, linePMF p t l s * T.lineCheck z w a c κ s y) := by
  let M := T.remM z w a κ
  let B := T.remB z w a c κ
  have h0 (i : K) :
      (∑ s, linePMF p t l s * T.lineCheck z w a c κ s i) =
        prob l (fun r => r i = true) * (prob p (M i) * prob t (B i)) := by
    unfold lineCheck
    refine Eq.trans ?_ (three_events p t l (fun r => r i = true) (M i) (B i))
    exact sum_congr rfl fun s _ => by dsimp only [M,B]; congr 2
  rw [h0,h0,mul_mul_mul_comm,mul_mul_mul_comm (prob p _),
    ← prob_and l hl (one_local x) (one_local y) (by simp [hne]),
    ← prob_and p hp (T.localM z w a x) (T.localM z w a y) hm,
    ← prob_and t ht (T.localB z w a c x) (T.localB z w a c y) hb,
    ← three_events]
  refine sum_congr rfl fun s _ => ?_
  simp only [lineCheck]
  split_ifs <;> simp <;> tauto

def lineRate (r : ℕ) (q β α : ℝ) := α * (q ^ (r/2 - 1) * β ^ (r-1))

include hp ht hl in
theorem line_mean (x : K) (hκ : κ ≠ 0) (hr : regular T.frame (z + ray T.frame a x) w)
    (q β α : ℝ) (hq : ∀ b, p b true = q)
    (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)
    (hα : ∀ b, l b true = α) :
    (∑ s, linePMF p t l s * T.lineCheck z w a c κ s x) =
      lineRate (Fintype.card (Dir F I)) q β α := by
  have h : prob l (fun r => r x = true) = α := by
    simpa using cylinder l hl {x} (fun _ u => u = true) α (by intro b _; simp [hα])
  unfold lineCheck
  refine Eq.trans ?_ ((three_events p t l (fun r => r x = true) (T.remM z w a κ x) (T.remB z w a c κ x)).trans ?_)
  · exact sum_congr rfl fun s _ => by congr 2
  · rw [h,T.rem_mark_law z w a hκ x hr p hp q hq,T.rem_table_law z w a c hκ x hr t ht β hb]; rfl

end
end AsymmetricCovering.Geometry.Tower
