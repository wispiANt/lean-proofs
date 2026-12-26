module

public import KSRect
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
Probability cost of the internal rectangular edge constraint. The sum over
the excess beyond two edges per row uses two finite exponential estimates.
-/
open Finset KSAttachment
namespace KSRect
noncomputable section
variable {L R : Type} {S : Finset L} {A : Finset R}
  {p θ : ℝ} {k : ℕ}

private theorem damped_choose (hθ : 0 ≤ θ) (k r : ℕ) :
    ((2*k+r).choose r : ℝ) * θ^r ≤
      Real.exp (2*k*θ) * Real.exp θ ^ r := by
  calc
    _ ≤ ((2*k+r : ℕ) : ℝ)^r / r.factorial * θ^r :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (((2*k+r : ℕ) : ℝ)*θ)^r / r.factorial := by rw [mul_pow]; ring
    _ ≤ Real.exp (((2*k+r : ℕ) : ℝ)*θ) :=
          Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul,
        Real.exp_add, Real.exp_natCast_mul]

theorem sum_excess (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hpk : p*k ≤ θ^2) (M : ℕ) :
    (∑ r ∈ range M, ((2*k+r).choose r : ℝ) * (p*k^2)^r / ↑(r+2).factorial) ≤
       Real.exp ((2+Real.exp θ)*k*θ) := by
  have b (r : ℕ) :
      ((2*k+r).choose r : ℝ) * (p*k^2)^r / ↑(r+2).factorial ≤
        Real.exp (2*k*θ) * ((Real.exp θ * (k*θ))^r / r.factorial) := by
    have h : p*k^2 ≤ θ*(k*θ) := by
      convert mul_le_mul_of_nonneg_right hpk (Nat.cast_nonneg k : (0:ℝ) ≤ k) using 1 <;> ring
    calc
      _ ≤ ((2*k+r).choose r : ℝ) * (p*k^2)^r / r.factorial :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      _ ≤ ((2*k+r).choose r : ℝ) * (θ*(k*θ))^r / r.factorial :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h _) (by positivity)) (by positivity)
      _ = (((2*k+r).choose r : ℝ) * θ^r) * ((k*θ)^r / r.factorial) := by
          rw [mul_pow]; ring
      _ ≤ Real.exp (2*k*θ) * Real.exp θ ^ r * ((k*θ)^r / r.factorial) :=
          mul_le_mul_of_nonneg_right (damped_choose hθ _ _) (by positivity)
      _ = _ := by rw [mul_pow (Real.exp θ)]; ring
  refine (sum_le_sum (s := range M) (fun r _ => b r)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity) M) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

def front (p : ℝ) (k a : ℕ) : ℝ :=
  (↑(2*k).factorial : ℝ) * k^2 * p^(2*k) / 2^(k+a)

private theorem box_term (hp : 0 ≤ p) (size : A.card + 1 = S.card) (r : ℕ) :
    ((boxes S A (2*S.card+r)).card : ℝ) * p^(2*S.card+r) ≤
      front p S.card A.card *
        (((2*S.card+r).choose r : ℝ) * (p*S.card^2)^r / ↑(r+2).factorial) := by
  have raw : ((boxes S A (2*S.card+r)).card : ℝ) *
      (2^(S.card+A.card) * (r.factorial : ℝ) * ↑(r+2).factorial) ≤
      (↑(2*S.card+r).factorial : ℝ) * (S.card : ℝ)^r * (A.card : ℝ)^(r+2) := by
    exact_mod_cast hall_boxes_bound (r := r) size
  have rq := raw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg A.card) (Nat.cast_le.mpr (show A.card ≤ S.card by omega)) (r+2))
      (by positivity))
  have rpos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have r2pos : 0 < (↑(r+2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have rr := (le_div_iff₀ (by positivity)).mpr rq
  refine (mul_le_mul_of_nonneg_right rr (show 0 ≤ p^(2*S.card+r) by positivity)).trans ?_
  unfold front
  rw [← Nat.add_choose_mul_factorial_mul_factorial (2*S.card) r, Nat.cast_mul, Nat.cast_mul]
  apply le_of_eq
  field_simp
  ring

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

theorem union_bound {ι : Type} {A : Finset (L × R) → Prop}
    (hp : 0 ≤ p) (hq : p ≤ 1) (s : Finset ι) (C : ι → Finset (L × R) → Prop)
    (h : ∀ z, A z → ∃ i ∈ s, C i z) :
    mass p A ≤ ∑ i ∈ s, mass p (C i) := by
  have z : mass p (fun _ : Finset (L × R) => False) = 0 := by simp [mass]
  simpa only [z, zero_add] using cover hp hq (A := A) (B := fun _ => False) s C
    (fun u hu => Or.inr (h u hu))

/-- The event is defined on the entire Bernoulli array, even though it
depends only on the entries indexed by S × A. -/
theorem internal_mass (hp : 0 ≤ p) (hq : p ≤ 1) (size : A.card + 1 = S.card)
    (hθ : 0 ≤ θ) (hpk : p*S.card ≤ θ^2) :
    mass p (fun z => KS.Internal (fun i j => (i,j) ∈ z) S A) ≤
      front p S.card A.card * Real.exp ((2+Real.exp θ)*S.card*θ) := by
  classical
  let M := (S ×ˢ A).card + 1
  let C := fun r (z : Finset (L × R)) => ∃ w ∈ boxes S A (2*S.card+r), w ⊆ z
  refine (union_bound hp hq (range M) C ?_).trans ?_
  · intro z hz
    let w := z ∩ (S ×ˢ A)
    have sub : w ⊆ S ×ˢ A := inter_subset_right
    have hw : w ∈ boxes S A w.card := by
      refine mem_boxes.mpr ⟨⟨sub,rfl⟩,?_,?_⟩
      · intro i hi
        obtain ⟨v,hv,u,hu,ne,ev,eu⟩ := hz.1 i hi
        exact ⟨v,hv,u,hu,ne,mem_inter.mpr ⟨ev,mem_product.mpr ⟨hi,hv⟩⟩,
          mem_inter.mpr ⟨eu,mem_product.mpr ⟨hi,hu⟩⟩⟩
      · intro j hj
        obtain ⟨v,hv,u,hu,ne,ev,eu⟩ := hz.2 j hj
        exact ⟨v,hv,u,hu,ne,mem_inter.mpr ⟨ev,mem_product.mpr ⟨hv,hj⟩⟩,
          mem_inter.mpr ⟨eu,mem_product.mpr ⟨hu,hj⟩⟩⟩
    refine ⟨w.card - 2*S.card,mem_range.mpr ?_,w,?_,inter_subset_left⟩
    · have := card_le_card sub
      unfold M
      omega
    · rwa [Nat.add_sub_of_le (min_edges hw).1]
  have b (r : ℕ) : mass p (C r) ≤
      front p S.card A.card *
        (((2*S.card+r).choose r : ℝ) * (p*S.card^2)^r / ↑(r+2).factorial) := by
    refine le_trans ?_ (box_term hp size r)
    refine (union_bound hp hq (boxes S A (2*S.card+r)) (fun w => cylinder w ∅) ?_).trans ?_
    · rintro z ⟨w,hw,sub⟩
      exact ⟨w,hw,sub,disjoint_empty_left _⟩
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    exact le_of_eq (by rw [cyl _ _ (disjoint_empty_right _),(mem_boxes.mp hw).1.2]; simp)
  refine (sum_le_sum fun r _ => b r).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_excess hp hθ hpk M) (by unfold front; positivity)

#print axioms internal_mass
end
end KSRect
