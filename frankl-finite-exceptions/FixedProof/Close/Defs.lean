module

public import Joined.Last.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-!
# Shared definitions for Part B (§§5–6): coupling, prefix vectors, Gaussian sets

Paper text: `research/earlier work on this problem` §§0, 1, 5, 6.
Shared combinatorial definitions (`inside`, `Sized`, `Feasible`, `Shifted`, `block`, `Data`)
are imported verbatim from `Last.Defs`.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace

namespace LastClose

/-- Euclidean space `ℝⁿ` with the standard inner product. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard basis vector `e_i` in `ℝⁿ`. -/
noncomputable def basisVec (n : ℕ) (i : Fin n) : Eucl n :=
  EuclideanSpace.single i 1

/-- The prefix vector `V_j = 1_{[j]} - (j/n) 1` in `ℝⁿ`. -/
noncomputable def prefVec (n j : ℕ) : Eucl n :=
  WithLp.toLp _ fun i => (if i.val < j then (1 : ℝ) else 0) - (j : ℝ) / n

/-- The unit prefix vector `U_j = V_j / ‖V_j‖`. -/
noncomputable def unitPref (n j : ℕ) : Eucl n :=
  ‖prefVec n j‖⁻¹ • prefVec n j

lemma prefVec_apply (n j : ℕ) (i : Fin n) :
    prefVec n j i = (if i.val < j then (1 : ℝ) else 0) - (j : ℝ) / n := rfl

lemma basisVec_apply (n : ℕ) (i k : Fin n) :
    basisVec n i k = if k = i then (1 : ℝ) else 0 := by
  simp [basisVec, Pi.single_apply]

lemma inner_eucl {n : ℕ} (x y : Eucl n) : ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma norm_sq_eucl {n : ℕ} (x : Eucl n) : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  have := real_inner_self_eq_norm_sq x
  rw [← this, inner_eucl]
  refine sum_congr rfl fun i _ => ?_; ring

lemma inner_basisVec {n : ℕ} (i : Fin n) (x : Eucl n) : ⟪x, basisVec n i⟫ = x i := by
  simp [inner_eucl, basisVec_apply]

lemma norm_basisVec {n : ℕ} (i : Fin n) : ‖basisVec n i‖ = 1 := by
  have hsq : ‖basisVec n i‖ ^ 2 = 1 := by
    rw [norm_sq_eucl]; simp [basisVec_apply]
  nlinarith [norm_nonneg (basisVec n i)]

lemma card_inside {n j : ℕ} (hj : j ≤ n) : (Last.inside n j).card = j := by
  have : Last.inside n j = univ.filter fun x : Fin n => x.val < j := rfl
  rw [this]
  have e : (univ.filter fun x : Fin n => x.val < j).card = (range j).card := by
    refine card_bij (fun x _ => x.val) (fun x hx => by simpa using (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
    have hk' : k < j := mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hk' hj⟩, by simp [hk'], rfl⟩
  rw [e, card_range]

lemma sum_prefVec {n j : ℕ} (hj : j ≤ n) : ∑ i : Fin n, prefVec n j i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [prefVec_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ i : Fin n, (if i.val < j then (1 : ℝ) else 0) = (j : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_inside hj
  rw [h1]; field_simp; ring

lemma inner_prefVec_le {n i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    ⟪prefVec n i, prefVec n j⟫ = (i : ℝ) * (1 - (j : ℝ) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : i = 0 := by omega
    subst this; rw [inner_eucl]; simp
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [inner_eucl]
  have h1 : ∀ k : Fin n, prefVec n i k * prefVec n j k =
      (if k.val < i then (1 : ℝ) else 0) - ((j : ℝ) / n) * (if k.val < i then (1 : ℝ) else 0)
      - ((i : ℝ) / n) * (if k.val < j then (1 : ℝ) else 0) + ((i : ℝ) / n) * ((j : ℝ) / n) := by
    intro k; simp only [prefVec_apply]
    split_ifs with hki hkj hkj
    · ring
    · omega
    · ring
    · ring
  simp_rw [h1]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have ci : ∑ k : Fin n, (if k.val < i then (1 : ℝ) else 0) = (i : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_inside (hi.trans hj)
  have cj : ∑ k : Fin n, (if k.val < j then (1 : ℝ) else 0) = (j : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_inside hj
  rw [ci, cj]; field_simp; ring

lemma inner_prefVec_nonneg {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    0 ≤ ⟪prefVec n i, prefVec n j⟫ := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rw [inner_eucl]; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  rcases le_total i j with hle | hle
  · rw [inner_prefVec_le hle hj]
    have : (j : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
    have : 0 ≤ 1 - (j : ℝ) / n := by linarith
    positivity
  · rw [real_inner_comm, inner_prefVec_le hle hi]
    have : (i : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hi)
    have : 0 ≤ 1 - (i : ℝ) / n := by linarith
    positivity

lemma norm_sq_prefVec {n j : ℕ} (hj : j ≤ n) :
    ‖prefVec n j‖ ^ 2 = (j : ℝ) * (1 - (j : ℝ) / n) := by
  rw [← real_inner_self_eq_norm_sq, inner_prefVec_le le_rfl hj]

lemma norm_prefVec_pos {n j : ℕ} (h0 : 0 < j) (hj : j < n) : 0 < ‖prefVec n j‖ := by
  have h1 : 0 < ‖prefVec n j‖ ^ 2 := by
    rw [norm_sq_prefVec hj.le]
    have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hjr : (0 : ℝ) < j := by exact_mod_cast h0
    have : (j : ℝ) / n < 1 := (div_lt_one hnr).mpr (by exact_mod_cast hj)
    have : 0 < 1 - (j : ℝ) / n := by linarith
    positivity
  by_contra hcon; push Not at hcon
  have : ‖prefVec n j‖ = 0 := le_antisymm hcon (norm_nonneg _)
  simp [this] at h1

lemma norm_unitPref {n j : ℕ} (h0 : 0 < j) (hj : j < n) : ‖unitPref n j‖ = 1 := by
  unfold unitPref
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_prefVec_pos h0 hj).ne']

lemma inner_unitPref_sq {n j m : ℕ} (hj0 : 0 < j) (hjn : j < n) (hm0 : 0 < m) (hmn : m < n) :
    ⟪unitPref n j, unitPref n m⟫ ^ 2 =
      min (((j : ℝ) * (n - m)) / ((m : ℝ) * (n - j)))
          (((m : ℝ) * (n - j)) / ((j : ℝ) * (n - m))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpj := norm_prefVec_pos hj0 hjn
  have hpm := norm_prefVec_pos hm0 hmn
  have h1 : ⟪unitPref n j, unitPref n m⟫ ^ 2 =
      ⟪prefVec n j, prefVec n m⟫ ^ 2 / (‖prefVec n j‖ ^ 2 * ‖prefVec n m‖ ^ 2) := by
    simp only [unitPref, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [h1, norm_sq_prefVec hjn.le, norm_sq_prefVec hmn.le]
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnj : (0 : ℝ) < (n : ℝ) - j := by
    have hlt : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  have hnm : (0 : ℝ) < (n : ℝ) - m := by
    have hlt : (m : ℝ) < n := by exact_mod_cast hmn
    linarith
  rcases le_total j m with h | h
  · rw [inner_prefVec_le h hmn.le]
    have hle : ((j : ℝ) * (n - m)) / ((m : ℝ) * (n - j)) ≤
        ((m : ℝ) * (n - j)) / ((j : ℝ) * (n - m)) := by
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : (j : ℝ) * (n - m) ≤ (m : ℝ) * (n - j) := by nlinarith
      exact mul_self_le_mul_self (by positivity) h0
    rw [min_eq_left hle]
    field_simp
  · rw [real_inner_comm, inner_prefVec_le h hjn.le]
    have hle : ((m : ℝ) * (n - j)) / ((j : ℝ) * (n - m)) ≤
        ((j : ℝ) * (n - m)) / ((m : ℝ) * (n - j)) := by
      have hmj : (m : ℝ) ≤ j := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : (m : ℝ) * (n - j) ≤ (j : ℝ) * (n - m) := by nlinarith
      exact mul_self_le_mul_self (by positivity) h0
    rw [min_eq_right hle]
    field_simp

lemma inner_prefVec_basisVec {n j : ℕ} (i : Fin n) :
    ⟪prefVec n j, basisVec n i⟫ = (if i.val < j then (1 : ℝ) else 0) - (j : ℝ) / n := by
  rw [inner_basisVec, prefVec_apply]

lemma abs_inner_prefVec_basisVec_le_one {n j : ℕ} (hj : j ≤ n) (i : Fin n) :
    |⟪prefVec n j, basisVec n i⟫| ≤ 1 := by
  rw [inner_prefVec_basisVec]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd i.2 (by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (j : ℝ) / n := by positivity
  have h1 : (j : ℝ) / n ≤ 1 := (div_le_one hnr).mpr (by exact_mod_cast hj)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma inner_prefVec_swap_le {n j : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    ⟪prefVec n j, basisVec n ⟨i.val + 1, hi⟩ - basisVec n i⟫ ≤ 0 := by
  rw [inner_sub_right, inner_prefVec_basisVec, inner_prefVec_basisVec]
  split_ifs with h1 h2 <;> norm_num at * <;> omega

/-- `σ = √(p(1-p))`. -/
noncomputable def sig {r : ℕ} (x : Last.Data r) : ℝ := √(x.p * (1 - x.p))

/-- `z_j = (t + u j / n) / (r σ ‖V_j‖)`. -/
noncomputable def zCut {r : ℕ} (x : Last.Data r) (j : ℕ) : ℝ :=
  ((x.t : ℝ) + x.u * j / x.n) / (r * sig x * ‖prefVec x.n j‖)

/-- `λ_j = z_j / z`. -/
noncomputable def lam {r : ℕ} (x : Last.Data r) (j : ℕ) : ℝ := zCut x j / x.z

/-- The Gaussian set `E(F, e) = ⋃_{X ∈ F} {g | ∀ 1 ≤ j < n, p j + σ ⟨V_j, g⟩ ≤ X_j + e_j}`. -/
def gaussSet {r : ℕ} (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (e : ℕ → ℝ) :
    Set (Eucl x.n) :=
  ⋃ X ∈ F, {g : Eucl x.n | ∀ j : ℕ, 1 ≤ j → j < x.n →
    x.p * j + sig x * ⟪prefVec x.n j, g⟫ ≤ ((X ∩ Last.inside x.n j).card : ℝ) + e j}

lemma isClosed_gaussSet {r : ℕ} (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (e : ℕ → ℝ) :
    IsClosed (gaussSet x F e) := by
  refine F.finite_toSet.isClosed_biUnion fun X _ => ?_
  have : {g : Eucl x.n | ∀ j : ℕ, 1 ≤ j → j < x.n →
      x.p * j + sig x * ⟪prefVec x.n j, g⟫ ≤ ((X ∩ Last.inside x.n j).card : ℝ) + e j} =
      ⋂ j : Fin x.n, ⋂ (_ : 1 ≤ j.val), {g : Eucl x.n |
        x.p * j.val + sig x * ⟪prefVec x.n j.val, g⟫ ≤ ((X ∩ Last.inside x.n j.val).card : ℝ) + e j.val} := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h j hj => h j.val hj j.2, fun h j h1 h2 => h ⟨j, h2⟩ h1⟩
  rw [this]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  refine isClosed_le ?_ continuous_const
  exact continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))

lemma gaussSet_inv_of_nonpos {r : ℕ} (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (e : ℕ → ℝ)
    {v : Eucl x.n} (hv : ∀ j : ℕ, 1 ≤ j → j < x.n → ⟪prefVec x.n j, v⟫ ≤ 0)
    {g : Eucl x.n} (hg : g ∈ gaussSet x F e) {s : ℝ} (hs : 0 ≤ s) :
    g + s • v ∈ gaussSet x F e := by
  simp only [gaussSet, Set.mem_iUnion, Set.mem_ofPred_eq] at hg ⊢
  obtain ⟨X, hX, hXg⟩ := hg
  refine ⟨X, hX, fun j h1 h2 => ?_⟩
  rw [inner_add_right, real_inner_smul_right]
  have hsig : 0 ≤ sig x := sqrt_nonneg _
  have := mul_nonpos_of_nonneg_of_nonpos hs (hv j h1 h2)
  have := mul_nonpos_of_nonneg_of_nonpos hsig this
  linarith [hXg j h1 h2]

end LastClose
