module
public import SignBounds.Spectrum
public import SignBounds.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

theorem low_linear (f : Cube n → ℝ) (i : Fin n) :
    ∃ a : Fin n → ℝ, a i = 0 ∧ ∀ x, lowPart (diff i f) x = sign (x i) * lin a x := by
  have piece (s : Cube n) : ∃ a : Fin n → ℝ, a i = 0 ∧ ∀ x : Cube n,
      (if (bits s).card = 2 then coeff (diff i f) s * χ s x else 0) =
        sign (x i) * lin a x := by
    by_cases h : (bits s).card = 2 ∧ s i = true
    · have hi : i ∈ bits s := by simp [bits, h.2]
      have hc : ((bits s).erase i).card = 1 := by rw [card_erase_of_mem hi,h.1]
      obtain ⟨j,hj⟩ := card_eq_one.mp hc
      have hji : j ≠ i := by
        have : j ∈ (bits s).erase i := by simp [hj]
        exact (mem_erase.mp this).1
      refine ⟨fun k => if j = k then coeff (diff i f) s else 0, by simp [hji], ?_⟩
      intro x
      rw [ite_eq_left h.1, char_prod, ← mul_prod_erase _ _ hi, hj, prod_singleton]
      simp [lin, ite_mul]
      ring
    · refine ⟨fun _ => 0, rfl, ?_⟩
      intro x
      by_cases hs : (bits s).card = 2
      · have hn : s i ≠ true := fun e => h ⟨hs,e⟩
        simp [diff_coeff, hn, lin]
      · simp [hs,lin]
  choose a ha hb using piece
  refine ⟨fun j => ∑ s, a s j, by simp [ha], ?_⟩
  intro x
  simp_rw [lowPart, hb, ← mul_sum, lin, sum_mul]
  rw [sum_comm]

def edges (A : Finset (Cube n)) (i : Fin n) := A ∪ A.image (flip i)

theorem mem_edges {A : Finset (Cube n)} {x : Cube n} {i : Fin n} :
    x ∈ edges A i ↔ x ∈ A ∨ flip i x ∈ A := by
  simp only [edges, mem_union, mem_image]
  constructor
  · rintro (h|⟨y,h,rfl⟩)
    · exact .inl h
    · exact .inr (by simpa [flip_twice])
  · rintro (h|h)
    · exact .inl h
    · exact .inr ⟨_,h,flip_twice _ _⟩

theorem edges_card (A : Finset (Cube n)) (i : Fin n) :
    (edges A i).card ≤ 2*A.card := by
  apply (card_union_le _ _).trans
  have : (A.image (flip i)).card ≤ A.card := card_image_le
  omega

def mass (h : Cube n → ℝ) := ∑ x, h x ^ 2

theorem project_bound (box : LinearBox n) (f : Cube n → ℝ) (i : Fin n)
    (U : Finset (Cube n)) (hu : 4*U.card ≤ Fintype.card (Cube n))
    (hz : ∀ x, x ∉ U → diff i f x = 0) (a : Fin n → ℝ)
    (ha : ∀ x, lowPart (diff i f) x = sign (x i) * lin a x) :
    mass (lowPart (diff i f)) ≤ 3/4 * mass (diff i f) ∧
    (mass (lowPart (diff i f)) = 3/4 * mass (diff i f) →
      (∀ x ∈ U, lowPart (diff i f) x = 3/4 * diff i f x) ∧
      (3/4 * (∑ x, lin a x ^ 2) ≤ ∑ x ∈ U, lin a x ^ 2)) := by
  let g := lowPart (diff i f)
  let d := diff i f
  have sqr (x) : g x ^ 2 = lin a x ^ 2 := by
    unfold g
    rw [ha, mul_pow]
    cases x i <;> norm_num [sign]
  have h1 : ∑ x ∈ U, g x ^ 2 ≤ 3/4 * mass g := by
    simp_rw [mass,sqr]
    exact linear_bound box U hu a
  have h2 : ∑ x ∈ U, g x*d x = mass g := by
    rw [sum_subset (subset_univ U) (fun x _ hx => by simp [show d x = 0 from hz x hx])]
    exact low_self _
  have h3 : ∑ x ∈ U, d x ^ 2 = mass d := by
    exact sum_subset (subset_univ U) (fun x _ hx => by simp [show d x = 0 from hz x hx])
  have h4 : (∑ x ∈ U, (g x - 3/4*d x)^2) =
      (∑ x ∈ U, g x ^ 2) - 3/2*mass g + 9/16*mass d := by
    simp_rw [show ∀ x, (g x-3/4*d x)^2 = g x^2 - 3/2*(g x*d x) + 9/16*d x^2 from
      fun x => by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, h3]
  have hn : 0 ≤ ∑ x ∈ U, (g x - 3/4*d x)^2 := sum_nonneg fun x _ => sq_nonneg _
  change mass g ≤ 3/4 * mass d ∧ (mass g = 3/4 * mass d → _)
  refine ⟨by linarith, fun he => ?_⟩
  have heq : ∑ x ∈ U, (g x - 3/4*d x)^2 = 0 := by linarith
  constructor
  · intro x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp heq x hx))
  · have h : 3/4 * mass g ≤ ∑ x ∈ U, g x ^ 2 := by linarith
    simpa only [mass,sqr] using h
end QuadraticSigns
