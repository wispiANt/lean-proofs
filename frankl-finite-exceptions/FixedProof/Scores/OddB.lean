module

public import FixedProof.Scores.OddA
public import FixedProof.Last.RowSplit

@[expose] public section

/-! Lemma 43 (b), second claim: `P E [ψ(Y₀) - Y₀ φ(Y₀)] = O(A S² / m)`. -/
open Finset LastTools
open scoped Pointwise

namespace Last.Sc
variable {n m : ℕ}

/-- `h₀(z) = P ψ(z/P) - z φ(z/P)` -/
noncomputable def hz (lam P z : ℝ) : ℝ := P * psi lam (z / P) - z * phi lam (z / P)

theorem phi_deriv (lam x : ℝ) : HasDerivAt (phi lam) (-(lam * x) * phi lam x) x := by
  have h : HasDerivAt (fun x : ℝ => -(lam * x ^ 2 / 2)) (-(lam * x)) x := by
    have := (((hasDerivAt_id x).pow 2).const_mul lam).div_const 2 |>.neg
    refine (show HasDerivAt (fun x : ℝ => -(lam * x ^ 2 / 2)) _ x from this).congr_deriv ?_
    simp only [id, Nat.cast_ofNat]; ring
  exact (show HasDerivAt (phi lam) _ x from h.exp).congr_deriv (mul_comm _ _)

theorem phi_le_one {lam : ℝ} (hl : 0 ≤ lam) (x : ℝ) : phi lam x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
theorem phi_pos (lam x : ℝ) : 0 < phi lam x := Real.exp_pos _

/-- moments of the exponential weight -/
theorem phi_mom {lam : ℝ} (hl : 0 ≤ lam) (x : ℝ) : lam * x ^ 2 * phi lam x ≤ 2 ∧ lam ^ 2 * x ^ 4 * phi lam x ≤ 8 := by
  set t := lam * x ^ 2 / 2 with ht
  have t0 : 0 ≤ t := by positivity
  have h1 : phi lam x * Real.exp t = 1 := by unfold phi; rw [← ht, ← Real.exp_add]; simp
  have h2 := Real.quadratic_le_exp_of_nonneg t0
  have p0 := phi_pos lam x
  have h3 : t * phi lam x ≤ 1 := by
    rw [← h1, mul_comm]; gcongr; nlinarith [sq_nonneg t]
  have h4 : t ^ 2 / 2 * phi lam x ≤ 1 := by
    rw [← h1, mul_comm]; gcongr; linarith
  have e1 : lam * x ^ 2 = 2 * t := by rw [ht]; ring
  have e2 : lam ^ 2 * x ^ 4 = 4 * t ^ 2 := by rw [ht]; ring
  rw [e1, e2]; constructor <;> linarith

section
variable {lam P : ℝ}

theorem phi_scaled (hP : 0 < P) (z : ℝ) : HasDerivAt (fun z => phi lam (z / P)) (-(lam * (z / P)) * phi lam (z / P) / P) z := by
  have := (phi_deriv lam (z / P)).comp z ((hasDerivAt_id z).div_const P)
  exact (show HasDerivAt (fun z => phi lam (z / P)) _ z from this).congr_deriv (by ring)

theorem hz_d1 (hP : 0 < P) (z : ℝ) : HasDerivAt (hz lam P) (lam * (z / P) ^ 2 * phi lam (z / P)) z := by
  have h1 := ((psi_deriv lam (z / P)).comp z ((hasDerivAt_id z).div_const P)).const_mul P
  have h2 := (hasDerivAt_id z).mul (phi_scaled (lam := lam) hP z)
  refine (show HasDerivAt (hz lam P) _ z from h1.sub h2).congr_deriv ?_
  simp only [id]; field_simp; ring

theorem hz_d2 (hP : 0 < P) (z : ℝ) : HasDerivAt (fun z => lam * (z / P) ^ 2 * phi lam (z / P))
    (lam / P * (2 * (z / P) - lam * (z / P) ^ 3) * phi lam (z / P)) z := by
  have h1 := (((hasDerivAt_id z).div_const P).pow 2).const_mul lam
  refine (show HasDerivAt (fun z => lam * (z / P) ^ 2 * phi lam (z / P)) _ z from h1.mul (phi_scaled (lam := lam) hP z)).congr_deriv ?_
  simp only [id, Pi.pow_apply]; push_cast; ring

theorem hz_d3 (hP : 0 < P) (z : ℝ) : HasDerivAt (fun z => lam / P * (2 * (z / P) - lam * (z / P) ^ 3) * phi lam (z / P))
    (lam / P ^ 2 * (2 - 5 * lam * (z / P) ^ 2 + lam ^ 2 * (z / P) ^ 4) * phi lam (z / P)) z := by
  have h0 := (hasDerivAt_id z).div_const P
  have h1 := ((h0.const_mul 2).sub ((h0.pow 3).const_mul lam)).const_mul (lam / P)
  refine (show HasDerivAt (fun z => lam / P * (2 * (z / P) - lam * (z / P) ^ 3) * phi lam (z / P)) _ z from
    h1.mul (phi_scaled (lam := lam) hP z)).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.sub_apply]; push_cast; ring

theorem hz_d3_le (hl : 0 ≤ lam) (z : ℝ) : |lam / P ^ 2 * (2 - 5 * lam * (z / P) ^ 2 + lam ^ 2 * (z / P) ^ 4) * phi lam (z / P)| ≤ 20 * lam / P ^ 2 := by
  obtain ⟨h1, h2⟩ := phi_mom hl (z / P)
  have p0 := phi_pos lam (z / P)
  have p1 := phi_le_one hl (z / P)
  have a1 : 0 ≤ lam * (z / P) ^ 2 * phi lam (z / P) := by positivity
  have a2 : 0 ≤ lam ^ 2 * (z / P) ^ 4 * phi lam (z / P) := by positivity
  have e : lam / P ^ 2 * (2 - 5 * lam * (z / P) ^ 2 + lam ^ 2 * (z / P) ^ 4) * phi lam (z / P) = lam / P ^ 2 *
    (2 * phi lam (z / P) - 5 * (lam * (z / P) ^ 2 * phi lam (z / P)) + lam ^ 2 * (z / P) ^ 4 * phi lam (z / P)) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam / P ^ 2), show 20 * lam / P ^ 2 = lam / P ^ 2 * 20 by ring]
  gcongr
  rw [abs_le]; constructor <;> linarith

theorem hz_lip (hl : 0 ≤ lam) (hP : 0 < P) (x y : ℝ) : |lam / P * (2 * (x / P) - lam * (x / P) ^ 3) * phi lam (x / P) -
    lam / P * (2 * (y / P) - lam * (y / P) ^ 3) * phi lam (y / P)| ≤ 20 * lam / P ^ 2 * |x - y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (hz_d3 (lam := lam) hP z).hasDerivWithinAt)
    (fun z _ => hz_d3_le hl z) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using this

theorem hz_odd (hP : 0 < P) (z : ℝ) : hz lam P (-z) = -hz lam P z := by
  have h1 : ∀ x, phi lam (-x) = phi lam x := fun x => by unfold phi; rw [neg_sq]
  have h2 : psi lam (-(z / P)) = -psi lam (z / P) := by
    unfold psi
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := z / P) (phi lam)
    simp only [h1, neg_zero] at this
    rw [this, intervalIntegral.integral_symm]
  unfold hz; rw [neg_div, h1, h2]; ring
end

/-- **Lemma 43 (b), second claim**, with explicit constant: for scores centred on both sides and `|c_x| ≤ A` -/
theorem lemma43b_odd (hm : m ≤ n) {lam P A : ℝ} (hl : 0 ≤ lam) (hP : 0 < P) (hA : 0 ≤ A) {c : Fin n → ℝ} (hc : Centred m c) (h : ∀ x, |c x| ≤ A)
    (X : Finset (Fin n)) :
    |avg n m fun σ => P * psi lam (lin c (σ • X) / P) - lin c (σ • X) * phi lam (lin c (σ • X) / P)| ≤ 720 * lam * A * normSq c / P ^ 2 := by
  classical
  have dX : ∀ σ : Equiv.Perm (Fin n), lin c (σ • X) = ∑ x ∈ σ • (X ∩ inside n m), c x + ∑ x ∈ σ • (X \ inside n m), c x := fun σ => by
    unfold lin
    rw [← sum_union, ← smul_finset_union]
    · congr 2; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rw [disjoint_iff_inter_eq_empty, ← smul_inter']
      have : (X ∩ inside n m) ∩ (X \ inside n m) = ∅ := by ext x; simp only [mem_inter, mem_sdiff, notMem_empty]; tauto
      rw [this, smul_finset_empty]
  change |avg n m fun σ => hz lam P (lin c (σ • X))| ≤ _
  simp only [dX]
  have s1 : X ∩ inside n m ⊆ inside n m := inter_subset_right
  have s2 : X \ inside n m ⊆ (inside n m)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  rw [avg_pair rfl rfl s1 s2 fun U V => hz lam P (∑ x ∈ U, c x + ∑ x ∈ V, c x)]
  have key := two_sides (card_le_card s1) (card_le_card s2) hc.1 hc.2 hA (B := 20 * lam / P ^ 2) (by positivity) (fun x _ => h x) (fun x _ => h x)
    (hz_d1 (lam := lam) hP) (hz_d2 hP) (hz_lip hl hP) (fun x => by simpa using hz_lip (lam := lam) hl hP x 0) (hz_odd hP)
  have e : ∑ x ∈ inside n m, c x ^ 2 + ∑ x ∈ (inside n m)ᶜ, c x ^ 2 = normSq c := sum_add_sum_compl _ _
  rw [e] at key
  refine le_trans (le_of_eq ?_) (key.trans_eq (by ring))
  rfl

end Last.Sc
