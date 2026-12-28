module

public import FixedProof.DesignationPositions
public import FixedProof.DesignatedFourth

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

private theorem smul_disjoint (σ : Equiv.Perm (Fin n)) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) : Disjoint (σ • X) (σ • Y) :=
  disjoint_left.mpr fun _x hx hy => disjoint_left.mp h
    (mem_smul_iff.mp hx) (mem_smul_iff.mp hy)

/-- Fourth moment of the true versus free-recentered zero-rank score in
the actual prescribed experiment. This is the score gap needed in
the prescribed version of Lemma 58(b). -/
theorem prescribed_score_gap (p : Prescription) (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (nonempty : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {A V : ℝ} (A₀ : 0 ≤ A)
    (bound : ∀ x, |c x| ≤ A)
    (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
    (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V) :
    dmean n m t u (pin p m G) (fun σ =>
      (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d D K) -
        lin c (σ • rowPos n m d D K) / √m) ^ 4) ≤ 16 * fourthEnvelope A V / (m : ℝ) ^ 2 := by
  have hm : 0 < m := by have := s.hm; omega
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have P₀ : 0 < √(m : ℝ) := Real.sqrt_pos.mpr mp
  have pos := designation_positions s hD
  obtain ⟨momH, momR⟩ := designated_fourths p s ht hG nonempty centre A₀ bound Vi Vo
  have g₀ := (pin_probability p s ht hG nonempty).1
  let H := holes n m t
  let R := reps n (u + t - 1)
  let X := rowPos n m d D K
  have subH : H ⊆ inside n m := by
    intro x hx
    simp only [H, holes, mem_filter, mem_univ, true_and] at hx
    exact mem_inside.mpr hx.2
  have subR : R ⊆ (inside n m)ᶜ := by
    have hN := s.mn
    intro x hx
    simp only [R, reps, mem_filter, mem_univ, true_and] at hx
    exact mem_compl.mpr (fun hi => by rw [mem_inside] at hi; omega)
  have point (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
      (freeY m c (σ • H) (σ • R) (σ • X) - lin c (σ • X) / √m) ^ 4 ≤
        (8 / (m : ℝ) ^ 2) * (lin c (σ • H) ^ 4 + lin c (σ • R) ^ 4) := by
    have hH : σ • H ⊆ inside n m := by
      rw [← smul_inside hσ]; exact smul_finset_subset_smul_finset subH
    have hR : σ • R ⊆ (inside n m)ᶜ := by
      rw [← smul_side (.inr rfl) hσ]; exact smul_finset_subset_smul_finset subR
    have hX : Disjoint (σ • X) (σ • R) ∨ σ • R ⊆ σ • X :=
      pos.2.imp (smul_disjoint σ) smul_finset_subset_smul_finset
    have gap := score_gap centre hm hH hR (smul_disjoint σ pos.1) hX
    let A := lin c (σ • H)
    let B := lin c (σ • R)
    let Y := freeY m c (σ • H) (σ • R) (σ • X)
    let Z := lin c (σ • X)
    have eq : |Y - Z / √m| = |Z - √m * Y| / √m := by
      rw [show Y - Z / √m = -(Z - √m * Y) / √m by field_simp [P₀.ne']; ring,
        abs_div, abs_neg, abs_of_pos P₀]
    have pow := pow_le_pow_left₀ (abs_nonneg (Y - Z / √m))
      (eq.trans_le (div_le_div_of_nonneg_right gap P₀.le)) 4
    have fourth_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    have Ppow : √(m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt mp.le]
    rw [fourth_eq, div_pow, Ppow] at pow
    change (Y - Z / √m) ^ 4 ≤ _
    have num := add_fourth_bound |A| |B|
    simp only [fourth_eq] at num
    refine pow.trans ((div_le_div_of_nonneg_right num (sq_nonneg (m : ℝ))).trans_eq ?_)
    change _ = (8 / (m : ℝ) ^ 2) * (A ^ 4 + B ^ 4)
    ring
  refine (dmean_mono g₀ point).trans ?_
  rw [dmean_const_mul, dmean_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add momH momR) (by positivity)).trans_eq ?_
  ring

end Last.Signs
