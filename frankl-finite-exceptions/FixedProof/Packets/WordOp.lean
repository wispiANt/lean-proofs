module

public import FixedProof.Packets.Words

@[expose] public section

/-!
# Two rows at time zero

The words of two rows have independent uniform pairs of different letters. On functions of words this is
`Σ_S (-1/(r-1))^{|S|}` times the projections to the supports `S`, so only degrees `0` and `1` need a separate bound.
-/

open Finset LastTools

namespace Packets
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]

lemma prod_one_add_univ (f : ι → ℝ) : ∏ p, (1 + f p) = ∑ S : Finset ι, ∏ p ∈ S, f p := by
  rw [prod_one_add, powerset_univ]

/-- mean over uniform words -/
noncomputable def um (g : (ι → Fin r) → ℝ) : ℝ := imean (fun _ _ => 1 / (r : ℝ)) g

/-- `E[g | the letter of packet p is j]` -/
noncomputable def cnd (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : ℝ := r * um fun x => if x p = j then g x else 0

/-- square of the norm of the projection to constants plus sums of functions of single letters -/
noncomputable def degOne (g : (ι → Fin r) → ℝ) : ℝ := um g ^ 2 + ∑ p, (∑ j, (cnd g p j - um g) ^ 2) / r

/-- kernel of the projection to centred functions of a letter -/
noncomputable def kp (a b : Fin r) : ℝ := (if a = b then (r : ℝ) else 0) - 1

/-- component with support `S` -/
noncomputable def comp (S : Finset ι) (f : (ι → Fin r) → ℝ) (z : ι → Fin r) : ℝ := um fun x => f x * ∏ p ∈ S, kp (x p) (z p)

lemma um_prob : IsProb fun (_ : ι) (_ : Fin r) => 1 / (r : ℝ) := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  exact ⟨fun _ _ => by positivity, fun _ => by simp⟩

lemma um_eq (g : (ι → Fin r) → ℝ) : um g = (∏ _p : ι, 1 / (r : ℝ)) * ∑ x, g x := by unfold um imean; rw [mul_sum]
lemma um_nonneg {g : (ι → Fin r) → ℝ} (h : ∀ x, 0 ≤ g x) : 0 ≤ um g := by
  rw [um_eq]; exact mul_nonneg (prod_nonneg fun _ _ => by positivity) (sum_nonneg fun x _ => h x)
lemma um_mul (c : ℝ) (g : (ι → Fin r) → ℝ) : um (fun x => c * g x) = c * um g := imean_mul_left c g
lemma um_mul_r (c : ℝ) (g : (ι → Fin r) → ℝ) : um (fun x => g x * c) = um g * c := by
  rw [mul_comm, ← um_mul]; congr 1; funext x; ring
lemma um_add (f g : (ι → Fin r) → ℝ) : um (fun x => f x + g x) = um f + um g := imean_add f g
lemma um_sub (f g : (ι → Fin r) → ℝ) : um (fun x => f x - g x) = um f - um g := by
  rw [um_eq, um_eq, um_eq, sum_sub_distrib]; ring
lemma um_sum {κ : Type*} (s : Finset κ) (F : κ → (ι → Fin r) → ℝ) : um (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, um (F k) :=
  imean_sum s F
lemma um_comm (F : (ι → Fin r) → (ι → Fin r) → ℝ) : um (fun x => um fun y => F x y) = um fun y => um fun x => F x y := by
  simp only [um_eq, ← mul_sum]; rw [sum_comm]
lemma um_cs (f g : (ι → Fin r) → ℝ) : |um fun x => f x * g x| ≤ √(um fun x => f x ^ 2) * √(um fun x => g x ^ 2) := by
  rw [← Real.sqrt_mul (um_nonneg fun _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  have p : ∀ x : ι → Fin r, (0 : ℝ) ≤ ∏ _p : ι, 1 / (r : ℝ) := fun _ => prod_nonneg fun _ _ => by positivity
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (p x) (sq_nonneg _))
    (fun x _ => mul_nonneg (p x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)

lemma kp_symm (a b : Fin r) : kp a b = kp b a := by unfold kp; simp only [eq_comm]

lemma kp_proj (a b : Fin r) : ∑ c, 1 / (r : ℝ) * (kp a c * kp b c) = kp a b := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have : ∀ c, 1 / (r : ℝ) * (kp a c * kp b c) =
      (if a = c then (if b = c then (r : ℝ) else 0) else 0) - (if a = c then 1 else 0) - (if b = c then 1 else 0) + 1 / r := by
    intro c; unfold kp; split_ifs <;> field_simp <;> ring
  rw [sum_congr rfl fun c _ => this c, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold kp; simp only [eq_comm (a := b)]; field_simp; ring

/-- products of components -/
lemma comp_mul (S : Finset ι) (f g : (ι → Fin r) → ℝ) :
    um (fun z => comp S f z * comp S g z) = um fun x => um fun y => f x * g y * ∏ p ∈ S, kp (x p) (y p) := by
  have e : ∀ z, comp S f z * comp S g z = um fun x => um fun y => f x * g y * ∏ p ∈ S, (kp (x p) (z p) * kp (y p) (z p)) := by
    intro z
    unfold comp
    rw [← um_mul_r]; congr 1; funext x
    rw [← um_mul]; congr 1; funext y
    rw [prod_mul_distrib]; ring
  simp only [e]
  rw [um_comm]; congr 1; funext x
  rw [um_comm]; congr 1; funext y
  rw [um_mul]; congr 1
  have h1 : ∀ z : ι → Fin r, ∏ p ∈ S, (kp (x p) (z p) * kp (y p) (z p)) = ∏ p, if p ∈ S then kp (x p) (z p) * kp (y p) (z p) else 1 :=
    fun z => by rw [prod_ite_mem, univ_inter]
  simp only [h1]
  have h2 := imean_prod (fun (_ : ι) (_ : Fin r) => 1 / (r : ℝ)) fun p c => if p ∈ S then kp (x p) c * kp (y p) c else 1
  unfold um; rw [h2]
  have h3 : ∀ p, cmean (fun _ : Fin r => 1 / (r : ℝ)) (fun c => if p ∈ S then kp (x p) c * kp (y p) c else 1) =
      if p ∈ S then kp (x p) (y p) else 1 := by
    intro p; unfold cmean
    split_ifs with h
    · exact kp_proj _ _
    · have := (um_prob (ι := ι) (r := r)).sum_one p; simpa using this
  rw [show (∏ p ∈ S, kp (x p) (y p)) = ∏ p, if p ∈ S then kp (x p) (y p) else 1 by rw [prod_ite_mem, univ_inter]]
  exact prod_congr rfl fun p _ => h3 p

/-- Parseval -/
lemma parseval (f g : (ι → Fin r) → ℝ) : ∑ S : Finset ι, um (fun z => comp S f z * comp S g z) = um fun x => f x * g x := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [comp_mul]
  rw [← um_sum]; congr 1; funext x
  rw [← um_sum]
  have h1 : ∀ y, ∑ S : Finset ι, f x * g y * ∏ p ∈ S, kp (x p) (y p) = f x * g y * ∏ p, (if x p = y p then (r : ℝ) else 0) := by
    intro y
    rw [← mul_sum, ← prod_one_add_univ]; congr 1
    exact prod_congr rfl fun p _ => by unfold kp; ring
  simp only [h1]
  have h2 : ∀ y, f x * g y * ∏ p, (if x p = y p then (r : ℝ) else 0) = if y = x then f x * g x * ∏ _p : ι, (r : ℝ) else 0 := by
    intro y
    by_cases h : y = x
    · subst h; simp
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h, prod_eq_zero (mem_univ p) (by rw [ite_eq_right (Ne.symm hp)]), mul_zero]
  simp only [h2]
  rw [um_eq, sum_ite_eq' univ x fun _ => f x * g x * ∏ _p : ι, (r : ℝ)]
  simp only [mem_univ, ite_true]
  rw [mul_comm, mul_assoc, ← prod_mul_distrib]; simp [hr]

lemma comp_empty (f : (ι → Fin r) → ℝ) (z : ι → Fin r) : comp ∅ f z = um f := by simp [comp]

lemma comp_single (f : (ι → Fin r) → ℝ) (p : ι) (z : ι → Fin r) : comp {p} f z = cnd f p (z p) - um f := by
  unfold comp cnd
  rw [← um_mul, ← um_sub]; congr 1; funext x
  rw [prod_singleton]; unfold kp; split_ifs <;> ring

lemma um_one (c : ℝ) : um (fun _ : ι → Fin r => c) = c := by
  unfold um imean; rw [← sum_mul, (um_prob (ι := ι) (r := r)).sum_weight, one_mul]

lemma um_single (p : ι) (g : Fin r → ℝ) : um (fun x : ι → Fin r => g (x p)) = (∑ j, g j) / r := by
  have := imean_single (um_prob (ι := ι) (r := r)) p g
  unfold um; rw [this, cmean, ← mul_sum]; ring

lemma um_sq_empty (f : (ι → Fin r) → ℝ) : um (fun z => comp ∅ f z ^ 2) = um f ^ 2 := by
  simp only [comp_empty, um_one]

lemma um_sq_single (f : (ι → Fin r) → ℝ) (p : ι) : um (fun z => comp {p} f z ^ 2) = (∑ j, (cnd f p j - um f) ^ 2) / r := by
  simp only [comp_single]; exact um_single p fun j => (cnd f p j - um f) ^ 2

/-- the small supports -/
lemma degOne_eq (f : (ι → Fin r) → ℝ) : degOne f = ∑ S ∈ univ.filter (fun S : Finset ι => S.card ≤ 1), um (fun z => comp S f z ^ 2) := by
  have h : univ.filter (fun S : Finset ι => S.card ≤ 1) = insert ∅ (univ.map ⟨fun p : ι => ({p} : Finset ι), singleton_injective⟩) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Function.Embedding.coeFn_mk, card_le_one_iff_subset_singleton]
    constructor
    · intro h
      rcases S.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
      · exact Or.inl h0
      · right
        have := card_le_one.1 h
        exact ⟨p, by ext q; rw [mem_singleton]; exact ⟨fun h => h ▸ hp, fun hq => this q hq p hp⟩⟩
    · rintro (rfl | ⟨p, rfl⟩) <;> simp
  rw [h, sum_insert (by simp), sum_map, um_sq_empty, degOne]
  simp only [Function.Embedding.coeFn_mk, um_sq_single]

lemma degOne_nonneg (f : (ι → Fin r) → ℝ) : 0 ≤ degOne f := by
  rw [degOne_eq]; exact sum_nonneg fun _ _ => um_nonneg fun _ => sq_nonneg _

lemma degOne_le (f : (ι → Fin r) → ℝ) : degOne f ≤ um fun x => f x ^ 2 := by
  have := parseval f f
  simp only [← sq] at this
  rw [← this, degOne_eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => um_nonneg fun _ => sq_nonneg _

/-- **Two words with different letters in every packet** -/
theorem two_words (hr : 2 ≤ r) (f g : (ι → Fin r) → ℝ) :
    |um fun x => um fun y => f x * g y * ∏ p, (1 - 1 / ((r : ℝ) - 1) * kp (x p) (y p))| ≤
      (1 / ((r : ℝ) - 1)) ^ 2 * (√(um fun x => f x ^ 2) * √(um fun x => g x ^ 2)) + √(degOne f) * √(degOne g) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set q : ℝ := 1 / ((r : ℝ) - 1) with hq
  have q0 : 0 ≤ q := div_nonneg zero_le_one (by linarith)
  have q1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have e : (um fun x => um fun y => f x * g y * ∏ p, (1 - q * kp (x p) (y p))) =
      ∑ S : Finset ι, (-q) ^ S.card * um (fun z => comp S f z * comp S g z) := by
    simp only [comp_mul, ← um_mul]
    rw [← um_sum]; congr 1; funext x
    rw [← um_sum]; congr 1; funext y
    have : ∏ p, (1 - q * kp (x p) (y p)) = ∑ S : Finset ι, (-q) ^ S.card * ∏ p ∈ S, kp (x p) (y p) := by
      rw [show ∏ p, (1 - q * kp (x p) (y p)) = ∏ p, (1 + (-q) * kp (x p) (y p)) from prod_congr rfl fun p _ => by ring,
        prod_one_add_univ]
      exact sum_congr rfl fun S _ => by rw [prod_mul_distrib, prod_const]
    rw [this, mul_sum]; exact sum_congr rfl fun S _ => by ring
  rw [e]
  set F : Finset ι → ℝ := fun S => um fun z => comp S f z ^ 2 with hF
  set G : Finset ι → ℝ := fun S => um fun z => comp S g z ^ 2 with hG
  have F0 : ∀ S, 0 ≤ F S := fun S => um_nonneg fun _ => sq_nonneg _
  have G0 : ∀ S, 0 ≤ G S := fun S => um_nonneg fun _ => sq_nonneg _
  have b : ∀ S, |(-q) ^ S.card * um (fun z => comp S f z * comp S g z)| ≤ q ^ S.card * (√(F S) * √(G S)) := fun S => by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg q0]
    exact mul_le_mul_of_nonneg_left (um_cs _ _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => b S).trans ?_)
  rw [← sum_filter_not_add_sum_filter univ fun S : Finset ι => S.card ≤ 1]
  have cs : ∀ T : Finset (Finset ι), ∑ S ∈ T, √(F S) * √(G S) ≤ √(∑ S ∈ T, F S) * √(∑ S ∈ T, G S) := fun T => by
    have := Real.sum_mul_le_sqrt_mul_sqrt T (fun S => √(F S)) fun S => √(G S)
    simpa only [Real.sq_sqrt (F0 _), Real.sq_sqrt (G0 _)] using this
  have PF := parseval f f; have PG := parseval g g
  simp only [← sq] at PF PG
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset ι => ¬ S.card ≤ 1), q ^ 2 * (√(F S) * √(G S)) := by
          refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [mem_filter] at hS
          exact pow_le_pow_of_le_one q0 q1 (by omega)
      _ ≤ ∑ S : Finset ι, q ^ 2 * (√(F S) * √(G S)) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((cs univ).trans (le_of_eq ?_)) (by positivity)
          rw [PF, PG]
  · calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset ι => S.card ≤ 1), √(F S) * √(G S) :=
          sum_le_sum fun S _ => mul_le_of_le_one_left (by positivity) (pow_le_one₀ q0 q1)
      _ ≤ _ := (cs _).trans (le_of_eq (by rw [degOne_eq, degOne_eq]))

end
end Packets
