module
public import Multipartite.Sample
@[expose] public section
namespace Gap.Law
open Finset Real
open scoped Classical
noncomputable section

variable {X B : Type} [Fintype X] [Fintype B] [Nonempty B]

def uniform (B : Type) [Fintype B] [Nonempty B] : Law B where
  mass _ := (Fintype.card B : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_mem (S : Finset B) :
    (uniform B).prob (fun b => b ∈ S) = S.card / (Fintype.card B : ℝ) := by
  classical
  have h : (∑ b ∈ S, (uniform B).mass b) = S.card / (Fintype.card B : ℝ) := by
    simp [uniform,div_eq_mul_inv]
  rw [← h, prob]
  have hs : univ.filter (fun b => b ∈ S) = S := by ext; simp
  conv_rhs => arg 1; rw [← hs]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]


variable [DecidableEq X] [DecidableEq B]

def load (W : Finset X) (S : Finset B) (f : X → B) : ℝ :=
  (W.filter fun x => f x ∈ S).card

omit [Fintype B] [Nonempty B] in
theorem load_hits (W : Finset X) (S : Finset B) (f : X → B) :
    load W S f = hits (β := fun _ => B) (fun i a => i ∈ W ∧ a ∈ S) f := by
  have hs : univ.filter (fun i => i ∈ W ∧ f i ∈ S) = W.filter (fun i => f i ∈ S) := by
    ext; simp
  have h : (∑ _i ∈ W.filter (fun i => f i ∈ S), (1 : ℝ)) = load W S f := by simp [load]
  rw [← h, ← hs, sum_filter, hits]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ W ∧ f i ∈ S <;> simp [hi]

omit [DecidableEq B] in
theorem load_mean (W : Finset X) (S : Finset B) :
    mean (β := fun _ : X => B) (fun _ => uniform B) (fun i a => i ∈ W ∧ a ∈ S) =
      W.card * (S.card / (Fintype.card B : ℝ)) := by
  have he (i : X) : (uniform B).prob (fun a => i ∈ W ∧ a ∈ S) =
      if i ∈ W then S.card / (Fintype.card B : ℝ) else 0 := by
    by_cases hi : i ∈ W
    · simpa [hi] using uniform_mem S
    · simp [hi,prob]
  simp only [mean, he, ← sum_filter]
  simp

theorem load_bound (W : Finset X) (S : Finset B) {t x : ℝ} (ht : 0 ≤ t) :
    (independent (β := fun _ : X => B) (fun _ => uniform B)).prob
      (fun f => x ≤ load W S f) ≤
      exp (W.card * (S.card / (Fintype.card B : ℝ)) * (exp t - 1) - t*x) := by
  simp only [load_hits, ← load_mean W S]
  exact chernoff _ _ _ ht

theorem load_quadratic (W : Finset X) (S : Finset B) {u x : ℝ} (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : W.card * (S.card / (Fintype.card B : ℝ)) ≤ (1-u)*x) :
    (independent (β := fun _ : X => B) (fun _ => uniform B)).prob
      (fun f => x ≤ load W S f) ≤ exp (-(u^2*x)/2) := by
  simp only [load_hits]
  exact quadratic _ _ hx hu hu' (by rwa [load_mean])


omit [DecidableEq X] [Fintype X] [Fintype B] [Nonempty B] in
theorem load_sum (W : Finset X) (S : Finset B) (f : X → B) :
    ∑ b ∈ S, load W {b} f = load W S f := by
  have h := sum_fiberwise_of_maps_to (s := W.filter fun i => f i ∈ S)
    (t := S) (g := f) (fun i hi => (mem_filter.mp hi).2) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun b hb => ?_
  unfold load
  congr 2
  ext i
  simp only [mem_filter,mem_singleton]
  grind

/-- All large bucket sets stay below the overload threshold. Small bucket sets
simultaneously preserve each marked set up to its own loss threshold. -/
theorem buckets {I J : Type} [Fintype I] [Fintype J]
    (W : I → Finset X) (M : J → Finset X) (x : J → ℝ)
    (d c : ℝ) (hc : 0 ≤ c)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hmean : ∀ i, (W i).card / (Fintype.card B : ℝ) ≤ (1-u)*c)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j)
    (r : ℝ) (hloss : ∀ j, (M j).card * (4*d / (Fintype.card B : ℝ)) *
      (exp (t j) - 1) - t j*x j ≤ -r)
    (budget : (Fintype.card I : ℝ) * ((2:ℝ)^Fintype.card B * exp (-(u^2*(c*d))/2)) +
      (Fintype.card J : ℝ) * ((2:ℝ)^Fintype.card B * exp (-r)) < 1) :
    ∃ f : X → B,
      (∀ i, ((univ.filter fun b => c < load (W i) {b} f).card : ℝ) ≤ d) ∧
      ∀ j (S : Finset B), (S.card : ℝ) ≤ 4*d → load (M j) S f < x j := by
  let D := independent (β := fun _ : X => B) (fun _ => uniform B)
  let A (i : I) (S : Finset B) (f : X → B) :=
    d < S.card ∧ c*S.card ≤ load (W i) S f
  let E (j : J) (S : Finset B) (f : X → B) :=
    (S.card : ℝ) ≤ 4*d ∧ x j ≤ load (M j) S f
  have ha (i : I) (S : Finset B) :
      D.prob (A i S) ≤ exp (-(u^2*(c*d))/2) := by
    by_cases hs : d < (S.card : ℝ)
    · refine (D.prob_mono (Q := fun f => c*S.card ≤ load (W i) S f)
        (fun _ h => h.2)).trans ?_
      refine (load_quadratic _ _ (by positivity) hu hu' ?_).trans ?_
      · convert mul_le_mul_of_nonneg_right (hmean i) (Nat.cast_nonneg (α := ℝ) S.card)
          using 1 <;> ring
      · apply exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.le hc)
          (sq_nonneg u)]
    · simp [A,hs,prob,(exp_pos _).le]
  have he (j : J) (S : Finset B) : D.prob (E j S) ≤ exp (-r) := by
    by_cases hs : (S.card : ℝ) ≤ 4*d
    · refine (D.prob_mono (Q := fun f => x j ≤ load (M j) S f)
        (fun _ h => h.2)).trans ((load_bound _ _ (ht j)).trans ?_)
      refine exp_le_exp.mpr (le_trans ?_ (hloss j))
      exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hs (by positivity)) (by positivity))
        (sub_nonneg.mpr (one_le_exp (ht j)))) le_rfl
    · simp [E,hs,prob,(exp_pos _).le]
  have ba := union_bound D _ fun i => union_bound D _ (ha i)
  have be := union_bound D _ fun j => union_bound D _ (he j)
  rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat] at ba be
  obtain ⟨f,hf⟩ := D.exists_avoid (lt_of_le_of_lt
    ((D.prob_or _ _).trans (add_le_add ba be)) budget)
  refine ⟨f,fun i => ?_, fun j S hs => lt_of_not_ge fun h => hf (.inr ⟨j,S,hs,h⟩)⟩
  let S := univ.filter fun b => c < load (W i) {b} f
  refine le_of_not_gt fun h => hf (.inl ⟨i,S,h,?_⟩)
  rw [← load_sum]
  have hle : ∑ _b ∈ S, c ≤ ∑ b ∈ S, load (W i) {b} f :=
    sum_le_sum fun b hb => (mem_filter.mp hb).2.le
  simpa [mul_comm] using hle
end
end Gap.Law
