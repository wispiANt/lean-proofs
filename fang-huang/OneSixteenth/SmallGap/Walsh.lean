module
public import OneSixteenth.LargeCoord

@[expose] public section


/-! Walsh facts for the random projection:
orthogonality in the subset index, spectral parts, merging two points along a coordinate set `J`,
the projections `P_J`, `R_J`, and the product weights `p^|J| (1-p)^(n-|J|)`. -/
namespace FangHuang
namespace SG
open Finset
variable {n : ℕ}

/-- `±1` sign of a coordinate. -/
noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem chi_eq_prod (S : Finset (Fin n)) (x : Vertex n) :
    chi S x = ∏ i, if i ∈ S then sg (x i) else 1 := by
  rw [chi, prod_ite_mem, univ_inter]; rfl

theorem sum_chi (U : Finset (Fin n)) : ∑ x : Vertex n, chi U x = if U = ∅ then (2:ℝ)^n else 0 := by
  simp_rw [chi_eq_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if i ∈ U then sg b else 1)]
  have e (i : Fin n) : ∑ b : Bool, (if i ∈ U then sg b else 1) = if i ∈ U then 0 else 2 := by
    by_cases h : i ∈ U <;> simp [h, sg]
  simp_rw [e]
  split
  · next h => subst h; simp
  · next h =>
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem chi_mul_chi (S T : Finset (Fin n)) (x : Vertex n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  simp_rw [chi_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT, sg_sq]

theorem ex_chi_mul (S T : Finset (Fin n)) :
    ex (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]
  rw [ex, sum_chi]
  by_cases h : S = T
  · subst h; simp [two_pow_pos'.ne']
  · rw [if_neg, if_neg h, zero_div]
    intro h'; exact h ((symmDiff_eq_bot (a := S) (b := T)).mp h')

theorem chi_congr {S : Finset (Fin n)} {x y : Vertex n} (h : ∀ i ∈ S, x i = y i) : chi S x = chi S y := by
  unfold chi; exact prod_congr rfl fun i hi => by rw [h i hi]

/-! ### Spectral parts -/

/-- The part of `φ` with level weights `c`. -/
noncomputable def part (c : ℕ → ℝ) (φ : Vertex n → ℝ) (x : Vertex n) : ℝ :=
  ∑ S, c S.card * ft φ S * chi S x

theorem ft_part (c : ℕ → ℝ) (φ : Vertex n → ℝ) (T : Finset (Fin n)) :
    ft (part c φ) T = c T.card * ft φ T := by
  unfold ft part
  simp_rw [sum_mul]
  rw [ex_sum]
  have e (S : Finset (Fin n)) : ex (fun x => c S.card * ft φ S * chi S x * chi T x) =
      if S = T then c T.card * ft φ T else 0 := by
    rw [show (fun x => c S.card * ft φ S * chi S x * chi T x) =
      fun x => (c S.card * ft φ S) * (chi S x * chi T x) from
        funext fun x => by ring, ex_mul, ex_chi_mul]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl fun S _ => e S, sum_ite_eq', if_pos (mem_univ _)]; rfl

theorem ex_part (c : ℕ → ℝ) (φ : Vertex n → ℝ) : ex (part c φ) = c 0 * ft φ ∅ := by
  rw [← ft_empty, ft_part, card_empty]

theorem ex_part_mul (c d : ℕ → ℝ) (φ : Vertex n → ℝ) :
    ex (fun x => part c φ x * part d φ x) = ∑ S, c S.card * d S.card * ft φ S ^ 2 := by
  rw [← parseval_two]
  refine sum_congr rfl fun S _ => ?_
  rw [ft_part, ft_part]; ring

theorem part_one (φ : Vertex n → ℝ) (x : Vertex n) : part (fun _ => 1) φ x = φ x := by
  have h := walsh_inversion φ x
  unfold part ft ex
  have e : ∑ S : Finset (Fin n), 1 * ((∑ z, φ z * chi S z) / 2^n) * chi S x =
      (∑ S : Finset (Fin n), (∑ z, φ z * chi S z) * chi S x) / 2^n := by
    rw [sum_div]; exact sum_congr rfl fun S _ => by ring
  rw [e, h]; field_simp

theorem part_add (c d : ℕ → ℝ) (φ : Vertex n → ℝ) (x : Vertex n) :
    part (fun k => c k + d k) φ x = part c φ x + part d φ x := by
  unfold part; rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring

theorem part_anti (c : ℕ → ℝ) (φ : Vertex n → ℝ) (x : Vertex n) :
    part c φ (anti x) = part (fun k => (-1)^k * c k) φ x := by
  unfold part; refine sum_congr rfl fun S _ => ?_
  rw [chi_anti]; ring

/-! ### Merging along `J` -/

/-- Coordinates in `J` from `x`, the others from `z`. -/
def mrg (J : Finset (Fin n)) (x z : Vertex n) : Vertex n := fun i => if i ∈ J then x i else z i

theorem sum_mrg (J : Finset (Fin n)) (g : Vertex n → ℝ) :
    ∑ x, ∑ z, g (mrg J x z) = 2^n * ∑ y, g y := by
  let e : Vertex n × Vertex n ≃ Vertex n × Vertex n :=
    { toFun := fun q => (mrg J q.1 q.2, mrg J q.2 q.1)
      invFun := fun q => (mrg J q.1 q.2, mrg J q.2 q.1)
      left_inv := fun q => by
        ext i <;> simp only [mrg] <;> split_ifs <;> rfl
      right_inv := fun q => by
        ext i <;> simp only [mrg] <;> split_ifs <;> rfl }
  have h1 : ∑ x, ∑ z, g (mrg J x z) = ∑ q : Vertex n × Vertex n, g (e q).1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, Equiv.sum_comp e (fun q => g q.1), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]; push_cast; rfl

theorem ex_ex (G : Vertex n → Vertex n → ℝ) :
    ex (fun x => ex (fun z => G x z)) = (∑ x, ∑ z, G x z) / (2^n * 2^n) := by
  simp only [ex, sum_div, div_div]

theorem ex_comm (G : Vertex n → Vertex n → ℝ) :
    ex (fun z => ex (fun x => G x z)) = ex (fun x => ex (fun z => G x z)) := by
  rw [ex_ex, ex_ex, sum_comm]

theorem ex_mrg (J : Finset (Fin n)) (g : Vertex n → ℝ) :
    ex (fun x => ex (fun z => g (mrg J x z))) = ex g := by
  rw [ex_ex, sum_mrg, ex]; field_simp

/-- `P_J(x) = 𝔼_z f(x_J, z_{Jᶜ})`. -/
noncomputable def PP (f : Vertex n → ℝ) (J : Finset (Fin n)) (x : Vertex n) : ℝ :=
  ex fun z => f (mrg J x z)
/-- `R_J(z) = 𝔼_x f(x_J, z_{Jᶜ})`. -/
noncomputable def RR (f : Vertex n → ℝ) (J : Finset (Fin n)) (z : Vertex n) : ℝ :=
  ex fun x => f (mrg J x z)

theorem ex_PP (f : Vertex n → ℝ) (J : Finset (Fin n)) : ex (PP f J) = ex f := ex_mrg J f

theorem mrg_toggle_left (J : Finset (Fin n)) {i : Fin n} (hi : i ∉ J) (x z : Vertex n) :
    mrg J (toggle i x) z = mrg J x z := by
  funext j; simp only [mrg, toggle]
  split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd h1 hi)

theorem mrg_toggle_right (J : Finset (Fin n)) {i : Fin n} (hi : i ∈ J) (x z : Vertex n) :
    mrg J x (toggle i z) = mrg J x z := by
  funext j; simp only [mrg, toggle]
  split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd hi h1)

theorem ft_PP (f : Vertex n → ℝ) (J S : Finset (Fin n)) :
    ft (PP f J) S = if S ⊆ J then ft f S else 0 := by
  split_ifs with h
  · have hc : ∀ x z, chi S (mrg J x z) = chi S x := fun x z =>
      chi_congr fun i hi => by simp only [mrg, if_pos (h hi)]
    unfold ft PP
    have e (x : Vertex n) : ex (fun z => f (mrg J x z)) * chi S x =
        ex (fun z => f (mrg J x z) * chi S (mrg J x z)) := by
      rw [mul_comm, ← ex_mul]; exact ex_congr fun z => by rw [hc]; ring
    simp_rw [e]
    exact ex_mrg J (fun y => f y * chi S y)
  · obtain ⟨i, hiS, hiJ⟩ := not_subset.mp h
    exact LC.ft_inv_zero i _ (fun x => by unfold PP; simp_rw [mrg_toggle_left J hiJ]) hiS

theorem ft_RR (f : Vertex n → ℝ) (J S : Finset (Fin n)) :
    ft (RR f J) S = if Disjoint S J then ft f S else 0 := by
  split_ifs with h
  · have hc : ∀ x z, chi S (mrg J x z) = chi S z := fun x z =>
      chi_congr fun i hi => by simp only [mrg, if_neg (disjoint_left.mp h hi)]
    unfold ft RR
    have e (z : Vertex n) : ex (fun x => f (mrg J x z)) * chi S z =
        ex (fun x => f (mrg J x z) * chi S (mrg J x z)) := by
      rw [mul_comm, ← ex_mul]; exact ex_congr fun x => by rw [hc]; ring
    simp_rw [e]
    rw [ex_comm (fun x z => f (mrg J x z) * chi S (mrg J x z))]
    exact ex_mrg J (fun y => f y * chi S y)
  · obtain ⟨i, hiS, hiJ⟩ := not_disjoint_iff.mp h
    exact LC.ft_inv_zero i _ (fun z => by unfold RR; simp_rw [mrg_toggle_right J hiJ]) hiS

/-! ### Product weights -/

/-- Probability of `J` when each coordinate is included independently with probability `p`. -/
noncomputable def wtJ (p : ℝ) (J : Finset (Fin n)) : ℝ := ∏ i, if i ∈ J then p else 1 - p

theorem sum_prod_ite (u v : Fin n → ℝ) :
    ∑ J : Finset (Fin n), ∏ i, (if i ∈ J then u i else v i) = ∏ i, (u i + v i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

theorem wtJ_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (J : Finset (Fin n)) : 0 ≤ wtJ p J :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

theorem wt_subset (p : ℝ) (S : Finset (Fin n)) :
    ∑ J, wtJ p J * (if S ⊆ J then 1 else 0) = p ^ S.card := by
  have e (J : Finset (Fin n)) : wtJ p J * (if S ⊆ J then 1 else 0) =
      ∏ i, (if i ∈ J then p else (if i ∈ S then 0 else 1 - p)) := by
    unfold wtJ
    split_ifs with h
    · rw [mul_one]; refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ J
      · simp [hi]
      · have : i ∉ S := fun h' => hi (h h')
        simp [hi, this]
    · rw [mul_zero]; obtain ⟨i, hiS, hiJ⟩ := not_subset.mp h
      exact (prod_eq_zero (mem_univ i) (by simp [hiS, hiJ])).symm
  simp_rw [e]
  rw [sum_prod_ite]
  have : ∀ i, p + (if i ∈ S then 0 else 1 - p) = if i ∈ S then p else 1 := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem wt_disj (p : ℝ) (S : Finset (Fin n)) :
    ∑ J, wtJ p J * (if Disjoint S J then 1 else 0) = (1 - p) ^ S.card := by
  have e (J : Finset (Fin n)) : wtJ p J * (if Disjoint S J then 1 else 0) =
      ∏ i, (if i ∈ J then (if i ∈ S then 0 else p) else 1 - p) := by
    unfold wtJ
    split_ifs with h
    · rw [mul_one]; refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ J
      · have : i ∉ S := fun h' => disjoint_left.mp h h' hi
        simp [hi, this]
      · simp [hi]
    · rw [mul_zero]; obtain ⟨i, hiS, hiJ⟩ := not_disjoint_iff.mp h
      exact (prod_eq_zero (mem_univ i) (by simp [hiS, hiJ])).symm
  simp_rw [e]
  rw [sum_prod_ite]
  have : ∀ i, (if i ∈ S then 0 else p) + (1 - p) = if i ∈ S then 1 - p else 1 := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem wt_sum (p : ℝ) : ∑ J : Finset (Fin n), wtJ p J = 1 := by
  have := wt_subset (n := n) p ∅
  simpa using this

/-- Averaging a disjointness-filtered spectral sum over `J`. -/
theorem avg_disj (p : ℝ) (h : Finset (Fin n) → ℝ) :
    ∑ J, wtJ p J * ∑ S, h S * (if Disjoint S J then 1 else 0) = ∑ S, h S * (1 - p) ^ S.card := by
  simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← wt_disj, mul_sum]; exact sum_congr rfl fun J _ => by ring

theorem avg_subset (p : ℝ) (h : Finset (Fin n) → ℝ) :
    ∑ J, wtJ p J * ∑ S, h S * (if S ⊆ J then 1 else 0) = ∑ S, h S * p ^ S.card := by
  simp_rw [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← wt_subset, mul_sum]; exact sum_congr rfl fun J _ => by ring

end SG
end FangHuang
