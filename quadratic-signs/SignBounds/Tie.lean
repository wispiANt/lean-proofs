module
public import SignBounds.Strict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

private theorem finite_gap {α : Type} (f : α → ℝ) (S : Finset α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, f x ≠ 0 → δ < |f x| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨d,hd,hs⟩ := ih
    by_cases ha : f a = 0
    · refine ⟨d,hd,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact fun h => (h ha).elim
      exact hs x hx
    refine ⟨min d (|f a|/2), lt_min hd (by positivity),?_⟩
    intro x hx hn
    rcases mem_insert.mp hx with rfl|hx
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (abs_pos.mpr hn))
    exact lt_of_le_of_lt (min_le_left _ _) (hs x hx hn)

private theorem tie_remove (B : Mat n) (hn : 5 ≤ n) :
    ∃ C : Mat n, (∀ x, centered C x ≠ 0) ∧
      ∀ x, 0 < centered C x → 0 ≤ centered B x := by
  obtain ⟨d,hd,hgap⟩ := finite_gap (centered B) univ
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hh := congrArg Fin.val h; simp [i,j] at hh
  let C : Mat n := fun k l => B k l + if i = k then if j = l then d else 0 else 0
  have ht : C.trace = B.trace := by
    unfold Matrix.trace
    apply sum_congr rfl
    intro k _
    by_cases h : i = k
    · subst k; simp [C,Matrix.diag,Ne.symm hij]
    simp [C,Matrix.diag,h]
  have he (x : Cube n) : centered C x = centered B x + sign (x i)*d*sign (x j) := by
    unfold centered form
    rw [ht]
    simp [C,mul_add, add_mul, sum_add_distrib,mul_ite,ite_mul]
    ring
  have hall (x : Cube n) :
      centered C x ≠ 0 ∧ (0 < centered C x → 0 ≤ centered B x) := by
    have h := hgap x (mem_univ _)
    rw [he]
    rcases lt_trichotomy (centered B x) 0 with h1|h1|h1
    · specialize h h1.ne
      rw [abs_of_neg h1] at h
      cases x i <;> cases x j <;> simp [sign] <;>
        constructor <;> intro <;> linarith
    · rw [h1]; cases x i <;> cases x j <;> simp [sign, hd.ne']
    · specialize h h1.ne'
      rw [abs_of_pos h1] at h
      refine ⟨?_,fun _ => h1.le⟩
      cases x i <;> cases x j <;> simp [sign] <;> intro <;> linarith
  exact ⟨C,fun x => (hall x).1, fun x => (hall x).2⟩

private theorem tie_normalize (B : Mat n) (h : ∀ x, centered B x ≠ 0) :
    ∃ C : Mat n, (∀ x, centered C x ≠ 0) ∧ mass (pos C) = Fintype.card (Cube n) ∧
      ∀ x, 0 < centered C x ↔ 0 < centered B x := by
  have hm : 0 < mass (pos B) := by
    obtain ⟨x,hx⟩ := wins_nonempty B ⟨default,h _⟩
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨x,mem_univ _,pow_pos ((win_mem.mp hx).trans_le (le_max_left _ _)) 2⟩
  let z := Real.sqrt (Fintype.card (Cube n) / mass (pos B))
  have hz : 0 < z := by unfold z; positivity
  let C : Mat n := fun i j => z*B i j
  have he (x : Cube n) : centered C x = z * centered B x := by
    simp only [centered,form,C,Matrix.trace,Matrix.diag,mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine ⟨C,fun x => by rw [he]; exact mul_ne_zero hz.ne' (h x),?_,?_⟩
  · have ht (x : Cube n) : pos C x = z * pos B x := by
      rw [pos,pos,he,mul_max_of_nonneg _ _ hz.le,mul_zero]
    simp_rw [mass,ht,mul_pow,← mul_sum]
    change z^2 * mass (pos B) = _
    unfold z
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hm.ne']
  · intro x
    rw [he,mul_pos_iff_of_pos_left hz]

private def add_dummy (B : Mat n) : Mat (n+1) :=
  Fin.cons (fun _ => 0) (fun i => Fin.cons 0 (B i))

private theorem dummy_prob (B : Mat n) :
    prob (fun x => 0 ≤ centered (add_dummy B) x) = prob (fun x => 0 ≤ centered B x) := by
  have he (b : Bool) (x : Cube n) :
      centered (add_dummy B) (Fin.cons b x) = centered B x := by
    simp [centered,form,Matrix.trace,Matrix.diag,add_dummy,Fin.sum_univ_succ]
  unfold prob
  rw [cube_sum]
  simp only [he]
  have hc : (Fintype.card (Cube (n+1)) : ℝ) = Fintype.card (Cube n)*2 := by
    simp [Cube,pow_succ]
  rw [hc]
  ring

private theorem pad (B : Mat n) (k : ℕ) :
    ∃ C : Mat (n+k), prob (fun x => 0 ≤ centered C x) = prob (fun x => 0 ≤ centered B x) := by
  induction k with
  | zero => exact ⟨B,rfl⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨add_dummy C, (dummy_prob C).trans hC⟩

theorem closed_of_normalized
    (h : ∀ (k : ℕ) (B : Mat k), 5 ≤ k → (∀ x, centered B x ≠ 0) →
      mass (pos B) = Fintype.card (Cube k) → 2/15 < prob (fun x => centered B x > 0))
    (B : Mat n) :
    2/15 < prob (fun x => form B x ≤ B.trace) ∧ 2/15 < prob (fun x => form B x ≥ B.trace) := by
  have one (A : Mat n) : 2/15 < prob (fun x => 0 ≤ centered A x) := by
    obtain ⟨C,hc⟩ := pad A 5
    obtain ⟨T,ht,hwin⟩ := tie_remove C (by omega)
    obtain ⟨D,hd,hm,he⟩ := tie_normalize T ht
    rw [← hc]
    apply lt_of_lt_of_le (h _ D (by omega) hd hm)
    unfold prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    by_cases hw : 0 < centered D x
    · simp [hw, hwin x ((he x).mp hw)]
    · simp [hw]; split <;> norm_num
  constructor
  · have hneg := one (-B)
    simp only [neg_centered, neg_nonneg] at hneg
    simpa only [centered, sub_nonpos] using hneg
  · simpa only [centered,sub_nonneg,ge_iff_le] using one B
end QuadraticSigns
