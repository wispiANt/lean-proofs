module

public import Brualdi.Transfer.Round

@[expose] public section

namespace BipartiteFeedback

open Finset Brualdi.Round

variable {A : Type} [Fintype A]

private theorem choose_raw {I : Type} [Fintype I] {W : I → Type} [∀ i, Fintype (W i)]
    (q : ∀ i, W i → ℝ) (pay : ∀ i, W i → ℝ) (v : ∀ i, W i → A → ℝ)
    (E : ℝ) (hq : ∀ i o, 0 ≤ q i o) (hn : ∀ i, ∑ o, q i o = 1)
    (hz : ∀ a, (∑ i, ∑ o, q i o * v i o a) = 0)
    (he : (∑ a, ∑ i, ∑ o, q i o * v i o a ^ 2) ≤ E) :
    ∃ f : ∀ i, W i, (∀ i, 0 < q i (f i)) ∧
      (∑ i, ∑ o, q i o * pay i o) - Real.sqrt (Fintype.card A * E) / 2 ≤
        (∑ i, pay i (f i)) - ∑ a, max (∑ i, v i (f i) a) 0 := by
  let μ (i : I) (a : A) := ∑ o, q i o * v i o a
  apply independent_rounding q pay v μ E hq hn (fun _ _ => rfl) hz
  refine (sum_le_sum fun i _ =>
    variance_le_second_moment (q i) (hn i) (v i) (μ i) (fun _ => rfl)).trans ?_
  rw [sum_comm] at he
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  exact sum_comm

variable {R X : Type} [DecidableEq A] [Fintype R] [Fintype X]
    {Ω : X → Type} [∀ x, Fintype (Ω x)]

private abbrev Outcome (Ω : X → Type) : R ⊕ X → Type
  | .inl _ => Bool
  | .inr x => Ω x

private instance (j : R ⊕ X) : Fintype (Outcome Ω j) :=
  match j with
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr x => inferInstanceAs (Fintype (Ω x))

/-- Choose each request by a Bernoulli trial and one supported supply outcome
at each column. Positive deficits are charged against the retained payoff. -/
theorem choose_requests (req : R → Finset A) (w : R → ℝ)
    (p : ∀ x, Ω x → ℝ) (sup : ∀ x, Ω x → Finset A)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x o, 0 ≤ p x o) (hn : ∀ x, ∑ o, p x o = 1)
    (he : ∀ a, (∑ i, if a ∈ req i then w i else 0) =
      ∑ x, ∑ o, if a ∈ sup x o then p x o else 0) :
    ∃ (S : Finset R) (f : ∀ x, Ω x), (∀ x, 0 < p x (f x)) ∧
      (∑ i, w i) - Real.sqrt (Fintype.card A *
        (2 * ∑ a, ∑ i, if a ∈ req i then w i else 0)) / 2 ≤
      (S.card : ℝ) - ∑ a, max (((S.filter fun i => a ∈ req i).card : ℝ) -
        ((Finset.univ.filter fun x => a ∈ sup x (f x)).card : ℝ)) 0 := by
  let q : ∀ j : R ⊕ X, Outcome Ω j → ℝ
    | .inl i, b => if b then w i else 1 - w i
    | .inr x, o => p x o
  let pay : ∀ j : R ⊕ X, Outcome Ω j → ℝ
    | .inl _, b => if b then 1 else 0
    | .inr _, _ => 0
  let v : ∀ j : R ⊕ X, Outcome Ω j → A → ℝ
    | .inl i, b, a => if b = true ∧ a ∈ req i then 1 else 0
    | .inr x, o, a => -(if a ∈ sup x o then 1 else 0)
  have hq (j : R ⊕ X) (o : Outcome Ω j) : 0 ≤ q j o := by
    cases j with
    | inl i =>
      change 0 ≤ if o = true then w i else 1 - w i
      split
      · exact (hw i).1
      · exact sub_nonneg.mpr (hw i).2
    | inr x => exact hp x o
  have hnorm (j : R ⊕ X) : ∑ o, q j o = 1 := by
    cases j with
    | inl i =>
      change (∑ o : Bool, q (.inl i) o) = 1
      simp [q]
    | inr x => exact hn x
  have hz (a : A) : (∑ j, ∑ o, q j o * v j o a) = 0 := by
    rw [Fintype.sum_sum_type]
    simp [q, v, Outcome, mul_ite, sum_neg_distrib, he]
  have he' : (∑ a, ∑ j, ∑ o, q j o * v j o a ^ 2) ≤
      2 * ∑ a, ∑ i, if a ∈ req i then w i else 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [Fintype.sum_sum_type]
    simp [q, v, Outcome, ite_pow, mul_ite, he, two_mul]
  obtain ⟨g, hg, h⟩ := choose_raw q pay v _ hq hnorm hz he'
  let S : Finset R := univ.filter fun i => g (.inl i) = true
  let f (x : X) : Ω x := g (.inr x)
  refine ⟨S, f, fun x => hg (.inr x), ?_⟩
  have hpay : (∑ j, ∑ o, q j o * pay j o) = ∑ i, w i := by
    rw [Fintype.sum_sum_type]
    simp [q, pay, Outcome]
  have hcard : (∑ j, pay j (g j)) = (S.card : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [pay, S, sum_boole]
  have hv (a : A) : (∑ j, v j (g j) a) =
      ((S.filter fun i => a ∈ req i).card : ℝ) -
      ((univ.filter fun x => a ∈ sup x (f x)).card : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [v, S, f, sum_boole, filter_filter, sum_neg_distrib, sub_eq_add_neg]
  simpa only [hpay, hcard, hv] using h

end BipartiteFeedback
