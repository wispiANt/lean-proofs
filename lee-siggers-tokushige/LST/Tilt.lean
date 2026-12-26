module

public import LST.Cube

@[expose] public section

open Finset
namespace LST
noncomputable section
variable {n : ℕ} {s : Point n} {i : Fin n} {p : ℝ} {U Y X : Point n → ℝ}

theorem avg_mono (hp : 0 < p) (hq : p < 1) (h : ∀ a ⊆ s, U a ≤ Y a) :
    avg p s U ≤ avg p s Y := by
  have : 0 < 1-p := by linarith
  exact sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (h a (mem_powerset.mp ha)) (by positivity)

theorem avg_scale (p c : ℝ) (s : Point n) (f : Point n → ℝ) :
    avg p s (fun a => c*f a) = c * avg p s f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_const (p c : ℝ) (s : Point n) : avg p s (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul]
  have he := mass_full p s
  simp only [mass, mem_univ, ite_true] at he
  rw [he, one_mul]

/-- Edgewise bound on the tilt, stated without division. -/
def Edges (s : Point n) (c d : ℝ) (f : Point n → ℝ) : Prop :=
  ∀ a ⊆ s, ∀ i ∈ s, i ∉ a → c*f (insert i a) ≤ d*f a

theorem Edges.restrict {c d : ℝ} (h : Edges (insert i s) c d U) : Edges s c d U :=
  fun a ha j hj => h a (ha.trans (subset_insert _ _)) j (mem_insert_of_mem hj)

theorem Edges.lift {c d : ℝ} (hi : i ∉ s) (h : Edges (insert i s) c d U) :
    Edges s c d (fun a => U (insert i a)) := by
  intro a ha j hj hn
  have e : j ≠ i := fun e => hi (e ▸ hj)
  change c * U (insert i (insert j a)) ≤ d * U (insert i a)
  rw [insert_comm]
  exact h _ (insert_subset_insert i ha) j (mem_insert_of_mem hj) (by simp [hn,e])

theorem Edges.compare {c d : ℝ} (hp : 0 < p) (hq : p < 1)
    (hi : i ∉ s) (h : Edges (insert i s) c d U) :
    c * avg p s (fun a => U (insert i a)) ≤ d * avg p s U := by
  rw [← avg_scale, ← avg_scale]
  exact avg_mono hp hq fun a ha =>
    h a (ha.trans (subset_insert _ _)) i (mem_insert_self _ _) (fun he => hi (ha he))

/-- Direct two-bias form of the Harris step in §4. -/
theorem tilt (hp : 0 < p) (hq : p < 1)
    (hu : Edges s (p^2) ((1-p)^2) U) (hy : Edges s 1 1 Y) :
    avg (1-p) s Y * avg p s U ≤ avg p s (fun a => U a * Y a) := by
  have hp' : 0 < 1-p := by linarith
  have hq' : 1-p < 1 := by linarith
  induction s using Finset.induction_on generalizing U Y with
  | empty => simp [avg, mul_comm]
  | @insert i s hi ih =>
    have h0 := ih hu.restrict hy.restrict
    have h1 := ih (hu.lift hi) (hy.lift hi)
    have dy := hy.compare hp' hq' hi
    simp only [one_mul] at dy
    have extra := mul_nonneg (sub_nonneg.mpr (hu.compare hp hq hi)) (sub_nonneg.mpr dy)
    rw [avg_step hi, avg_step hi, avg_step hi]
    nlinarith only [extra, mul_le_mul_of_nonneg_left h0 hp'.le, mul_le_mul_of_nonneg_left h1 hp.le]

theorem avg_sub (p : ℝ) (s : Point n) (f g : Point n → ℝ) :
    avg p s (fun a => f a - g a) = avg p s f - avg p s g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_zero (hp : 0 < p) (hq : p < 1) (hf : ∀ a ⊆ s, 0 ≤ X a)
    (he : avg p s X = 0) : ∀ a ⊆ s, X a = 0 := by
  have hq' : 0 < 1-p := by linarith
  unfold avg at he
  rw [sum_eq_zero_iff_of_nonneg (fun a ha =>
    mul_nonneg (by positivity) (hf a (mem_powerset.mp ha)))] at he
  intro a ha
  exact (mul_eq_zero.mp (he a (mem_powerset.mpr ha))).resolve_left (by positivity)

/-- The normalized local estimate from the paper, including strictness. -/
def Cost (s : Point n) (ρ : ℝ) (U X Y : Point n → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ a ⊆ s,
    (ρ + (1-ρ)*α)*(X a-α) ≤ U a * (1-α*Y a) ∧
    ((ρ + (1-ρ)*α)*(X a-α) = U a * (1-α*Y a) → α = 1 ∧ X a ≤ 1)

theorem tail_product {ρ : ℝ} (hp : 0 < p) (hq : p < 1) (hu : ∀ a ⊆ s, 0 < U a)
    (hedge : Edges s (p^2) ((1-p)^2) U) (hy : Edges s 1 1 Y)
    (hcost : Cost s ρ U X Y) (ha : 0 < avg p s X) (hab : avg p s X ≤ avg (1-p) s Y) :
    avg p s X * avg (1-p) s Y ≤ 1 ∧
    (avg p s X * avg (1-p) s Y = 1 → ∀ a ⊆ s, X a = 1 ∧ Y a = 1) := by
  let A := avg p s X
  let B := avg (1-p) s Y
  let α := min 1 A
  have hα : 0 < α := lt_min zero_lt_one ha
  have hα1 : α ≤ 1 := min_le_left _ _
  let c := ρ + (1-ρ)*α
  let gap := fun a => U a * (1-α*Y a) - c*(X a-α)
  have hg : ∀ a ⊆ s, 0 ≤ gap a := fun a h => sub_nonneg.mpr (hcost α hα hα1 a h).1
  have nn : 0 ≤ avg p s gap := by
    simpa only [avg_const] using avg_mono hp hq hg
  have hq' : 0 < 1-p := by linarith
  have pos : 0 < avg p s U := sum_pos
    (fun a h => mul_pos (by positivity) (hu a (mem_powerset.mp h))) (powerset_nonempty _)
  have id : avg p s gap = avg p s U - α * avg p s (fun a => U a * Y a) - c*(A-α) := by
    have e : gap = fun a => (U a - α*(U a*Y a)) - c*(X a-α) := by
      funext a
      unfold gap
      ring
    rw [e, avg_sub, avg_sub, avg_scale, avg_scale, avg_sub, avg_const]
  have bound : avg p s gap ≤ (1-α*B) * avg p s U - c*(A-α) := by
    rw [id]
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_left (tilt hp hq hedge hy) hα.le]
  have hA : A ≤ 1 := by
    by_contra! h
    have e : α = 1 := min_eq_left h.le
    have ec : c = 1 := by unfold c; rw [e]; ring
    rw [ec,e] at bound
    have hb : 1 < B := h.trans_le hab
    nlinarith
  have e : α = A := min_eq_right hA
  rw [e, sub_self, mul_zero, sub_zero] at bound
  change A * B ≤ 1 ∧ (A * B = 1 → _)
  refine ⟨by nlinarith, fun he => ?_⟩
  rw [he, sub_self, zero_mul] at bound
  have z := avg_zero hp hq hg (le_antisymm bound nn)
  have sharp (a : Point n) (h : a ⊆ s) := (hcost α hα hα1 a h).2
    (sub_eq_zero.mp (z a h)).symm
  have one := (sharp ∅ (empty_subset _)).1
  have hx : ∀ a ⊆ s, X a = 1 := by
    have eq : avg p s (fun a => 1 - X a) = 0 := by
      rw [avg_sub, avg_const]
      exact sub_eq_zero.mpr (one.symm.trans e)
    intro a h
    exact (sub_eq_zero.mp (avg_zero hp hq (fun b hb =>
      sub_nonneg.mpr (sharp b hb).2) eq a h)).symm
  intro a h
  have hz := z a h
  unfold gap at hz
  rw [one, hx a h, sub_self, mul_zero, sub_zero, one_mul] at hz
  exact ⟨hx a h, (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hu a h).ne')).symm⟩
end
end LST
