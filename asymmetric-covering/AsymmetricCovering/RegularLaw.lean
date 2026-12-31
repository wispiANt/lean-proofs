module
public import AsymmetricCovering.Cylinder
public import AsymmetricCovering.Reserved
public import AsymmetricCovering.Tests
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 2048

/-! Regular reserved matching probabilities (Ye Lemma 9). -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ]
  [Fintype K] [Fintype U]
variable (T : Tower F I K) {κ : I} {z : Space I K} {w : K}

theorem mark_law (hκ : κ ≠ 0) (hr : regular T.frame z w)
    (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (q : ℝ) (hq : ∀ b, p b true = q) :
    prob p (fun x => ∀ a, x (T.testMark κ z w a) = true) =
      q ^ (Fintype.card (Dir F I) / 2) := by
  let S := univ.image (T.testMark κ z w)
  have hm : S.card * 2 = Fintype.card (Dir F I) := T.mark_count hκ hr
  have he := cylinder p hp S (fun _ u => u = true) q (by intro b _; simp [hq])
  rw [← hm,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simpa only [S,forall_mem_image,mem_univ,true_implies] using he

theorem table_law (hκ : κ ≠ 0) (hr : regular T.frame z w)
    (p : I × K → Set (Fˣ × U) → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (β : ℝ) (hb : ∀ b i, (∑ u, if i ∈ u then p b u else 0) = β) (c : I → U) :
    prob p (fun x => ∀ a : Dir F I, (a.2,c a.1) ∈ x (T.testBlock κ z w a)) =
      β ^ Fintype.card (Dir F I) := by
  refine distinct_tests p hp _ (T.test_injective hκ hr.1 w)
    (fun a u => (a.2,c a.1) ∈ u) β ?_
  intro a
  convert hb (T.testBlock κ z w a) (a.2,c a.1) using 2

def joint {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (E : X → Y → Prop) := ∑ x, ∑ y, if E x y then p x * q y else 0

theorem joint_split {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (E : X → Prop) (G : Y → Prop) (H : X → Y → Prop)
    (h : ∀ x y, H x y ↔ E x ∧ G y) :
    joint p q H = (∑ x, if E x then p x else 0)*(∑ y, if G y then q y else 0) := by
  rw [joint,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : E x <;> by_cases hg : G y <;> simp [h,he,hg]

def passes (κ : I) (z : Space I K) (w : K) (c : I → U)
    (m : Space I K → Bool) (B : Exclusions F I K U) (a : Dir F I) :=
  m (T.testMark κ z w a) = true ∧ (a.2,c a.1) ∈ B (T.testBlock κ z w a)

variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (q : ℝ) (hq : ∀ b, p b true = q)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (β : ℝ) (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β) (c : I → U)

include hp hq ht hb in
theorem point_probability (hκ : κ ≠ 0) (hr : regular T.frame z w) :
    joint (mass p) (mass t) (fun m B => ∀ a, T.passes κ z w c m B a) =
      q ^ (Fintype.card (Dir F I) / 2) * β ^ Fintype.card (Dir F I) := by
  rw [← T.mark_law hκ hr p hp q hq,← T.table_law hκ hr t ht β hb c]
  exact joint_split _ _ _ _ _ fun _ _ => forall_and

include hp hq ht hb in
theorem line_probability (hκ : κ ≠ 0) (hr : regular T.frame z w) (a : Dir F I) (α : ℝ) :
    α * joint (mass p) (mass t) (fun m B => ∀ g, T.passes κ z w c m B g) =
      joint (mass p) (mass t) (fun m B => T.passes κ z w c m B a) *
        (α * q ^ (Fintype.card (Dir F I) / 2 - 1) * β ^ (Fintype.card (Dir F I) - 1)) := by
  let i := T.testMark κ z w a
  let j := T.testBlock κ z w a
  have h1 : prob p (fun m => m i = true) = q := by
    simpa using cylinder p hp {i} (fun _ u => u = true) q (by intro b _; simp [hq])
  have h2 : prob t (fun B => (a.2,c a.1) ∈ B j) = β := by
    simpa using cylinder t ht {j} (fun _ u => (a.2,c a.1) ∈ u) β
      (by intro b _; exact hb b _)
  have h3 : joint (mass p) (mass t) (fun m B => T.passes κ z w c m B a) = q * β :=
    (joint_split (mass p) (mass t) (fun m => m i = true) (fun B => (a.2,c a.1) ∈ B j)
      (fun m B => T.passes κ z w c m B a) (fun _ _ => Iff.rfl)).trans (congrArg₂ (· * ·) h1 h2)
  rw [T.point_probability p hp q hq t ht β hb c hκ hr,h3]
  have hs := card_pos.mpr (show (univ.image (T.testMark κ z w)).Nonempty from
    ⟨_,mem_image_of_mem _ (mem_univ a)⟩)
  have hm := T.mark_count hκ hr
  have e (x : ℝ) (n : ℕ) (hn : 0 < n) : x ^ n = x ^ (n-1) * x := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e q (Fintype.card (Dir F I) / 2) (by omega),e β (Fintype.card (Dir F I)) (by omega)]
  ring

end
end AsymmetricCovering.Geometry.Tower
