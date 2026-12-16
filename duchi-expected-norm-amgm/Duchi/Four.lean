module

public import Duchi.Counts
public import Duchi.Small
public import Duchi.Parameters

@[expose] public section

/-! The four-draw collision sum. In units of (n)₃ the pairs carry weight α
and constant words carry weight γ. The distinct words carry weight n − 3. -/

noncomputable section
namespace Duchi
open Equiv Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (A : ι → Op E) (a b c d : ι)

def pairs (f : List ι → ℝ) (a b : ι) :=
  f [a,a,a,b] + f [a,a,b,a] + f [a,a,b,b] + f [a,b,a,a] +
  f [a,b,a,b] + f [a,b,b,a] + f [a,b,b,b]
def triples (f : List ι → ℝ) (a b c : ι) :=
  f [a,a,b,c] + f [a,b,a,c] + f [a,b,b,c] + f [a,b,c,a] +
  f [a,b,c,b] + f [a,b,c,c]

def charge (n : ℝ) (f : List ι → ℝ) (a b c : ι) :=
  triples f a b c + α n * pairs f a b + γ n * f [a,a,a,a]

lemma countCharge (f : List ι → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (n : ℝ) (en : (Fintype.card ι : ℝ) = n) (hn : 4 ≤ n) :
    (Fintype.card (Perm ι) : ℝ) * iid 4 f =
    scale n * ((n-3)*shuffle [a,b,c,d] f +
      ∑ σ : Perm ι, charge n f (σ a) (σ b) (σ c)) := by
  rw [count4 f a b c d hab hac had hbc hbd hcd, en]
  simp only [charge, triples, pairs, shuffle, List.map_cons, List.map_nil,
    sum_add_distrib, ← mul_sum]
  have e : n-2 ≠ 0 := by linarith
  have g : n-1 ≠ 0 := by linarith
  unfold scale α γ
  field_simp
  ring

lemma permute (p : Perm ι) (f : Perm ι → ℝ) :
    (∑ σ : Perm ι, f (σ * p)) = ∑ σ : Perm ι, f σ :=
  Equiv.sum_comp (Equiv.mulRight p) f

lemma costSum (P : ∀ i, Proj (A i)) (hac : a ≠ c) (hab : a ≠ b) (hbc : b ≠ c) (n : ℝ) :
    (∑ σ : Perm ι, charge n (score A) (σ a) (σ b) (σ c)) =
    ∑ σ : Perm ι, cost (α n) (γ n) (A (σ a)) (A (σ b)) (A (σ c)) := by
  have single (i j k : ι) :
      charge n (score A) i j k =
      cost (α n) (γ n) (A i) (A j) (A k) + ‖A i*A j*A i*A k‖ +
        ‖A j*A k*A j*A i‖ - 2*‖A j*A i*A j*A k‖ := by
    have r := revNorm (A i*A j*A k*A j)
    simp only [star_mul, (P _).sym, ← mul_assoc] at r
    simp only [charge, pairs, triples, score, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, cost, H, ← mul_assoc,
      (P _).idem,
      (P i).alternate (P j), (P i).sandwich (P j)]
    linarith
  simp only [single, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have h := permute (swap a b) (fun σ => ‖A (σ b)*A (σ a)*A (σ b)*A (σ c)‖)
  have g := permute (swap a c) (fun σ => ‖A (σ b)*A (σ a)*A (σ b)*A (σ c)‖)
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
    swap_apply_of_ne_of_ne hac.symm hbc.symm,
    swap_apply_of_ne_of_ne hab.symm hbc] at h g
  linarith


lemma lowerFour (P : ∀ i, Proj (A i))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (n K : ℝ) (en : (Fintype.card ι : ℝ) = n) (hn : 4 ≤ n)
    (bound : Scalar (α n) (γ n) K) :
    scale n * (n-1+K) * shuffle [a,b,c,d] (score A) ≤
      (Fintype.card (Perm ι) : ℝ) * iid 4 (score A) := by
  have p : 0 < n-1 := by linarith
  have q : 0 < n-2 := by linarith
  have h := sum_le_sum (s := univ) (fun (σ : Perm ι) _ =>
    paired (by unfold α; positivity) (by unfold γ; positivity) bound
      (P (σ a)) (P (σ b)) (P (σ c)) (P (σ d)))
  rw [sum_add_distrib, ← mul_sum] at h
  have r := permute (swap a d * swap b c)
    (fun σ => cost (α n) (γ n) (A (σ a)) (A (σ b)) (A (σ c)))
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne hab hac,
    swap_apply_of_ne_of_ne hac.symm hcd, swap_apply_of_ne_of_ne hab.symm hbd] at r
  rw [r] at h
  rw [countCharge a b c d _ hab hac had hbc hbd hcd n en hn,
    costSum A a b c P hac hab hbc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; have : 0 < n := (by linarith); positivity)
  simp only [shuffle, score, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, ← mul_assoc]
  linarith only [h]

theorem four_to_seven (P : ∀ i, Proj (A i))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (lo : 4 ≤ Fintype.card ι) (hi : Fintype.card ι ≤ 7) :
    comparison [a,b,c,d] (score A) := by
  let n : ℝ := Fintype.card ι
  have hn : 4 ≤ n := by unfold n; exact_mod_cast lo
  have hu : n ≤ 7 := by unfold n; exact_mod_cast hi
  have p : 0 < n-1 := by linarith
  have q : 0 < n-2 := by linarith
  have u : 1/5 ≤ α n := (div_le_div_iff₀ (by norm_num) q).mpr (by linarith)
  have v : 1/30 ≤ γ n := (div_le_div_iff₀ (by norm_num) (mul_pos p q)).mpr (by nlinarith)
  have e : n^4 = scale n * (n-1+(4+7*α n+γ n)) := by
    unfold scale α γ
    field_simp
    ring
  change n^4 * _ ≤ _ * iid 4 _
  rw [e]
  exact lowerFour A a b c d P hab hac had hbc hbd hcd n _ rfl hn (smallScalar u v)

end Duchi
