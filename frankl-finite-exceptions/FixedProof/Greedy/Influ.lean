module

public import FixedProof.Greedy.Point

@[expose] public section

/-! Lemma 32: the projection coefficient of the cutoff as a sum of influences over the offsets. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K B L r t u : ℕ}

namespace Test
variable (f : Test n m d K B L)

/-- acceptance of the uniform chain at the offset `l` -/
noncomputable def fl (l : ℤ) (σ : Equiv.Perm (Fin n)) : ℝ := by classical exact if f.acc l (chain m d σ (rank K l)) then 1 else 0

/-- the labels of the chain of offset `l` on one side -/
def pos (n m d K : ℕ) (I : Finset (Fin n)) (l : ℤ) : Finset (Fin n) := start n m d (rank K l) ∩ I

/-- the mean of acceptance if `x` is at a position of the set, as a mean over the positions -/
noncomputable def e1 (I : Finset (Fin n)) (x : Fin n) (l : ℤ) : ℝ := (∑ z ∈ pos n m d K I l, pt m (f.fl l) x z) / (pos n m d K I l).card
/-- the same for the positions outside the set -/
noncomputable def e2 (I : Finset (Fin n)) (x : Fin n) (l : ℤ) : ℝ := (∑ z ∈ I \ pos n m d K I l, pt m (f.fl l) x z) / (I \ pos n m d K I l).card

/-- the influence `α_x(l) = E[f_l | x ∈ X_l] - E[f_l | x ∉ X_l]` -/
noncomputable def al (I : Finset (Fin n)) (x : Fin n) (l : ℤ) : ℝ := I.card * (f.e1 I x l - f.e2 I x l)

theorem cut_sum (σ : Equiv.Perm (Fin n)) : (f.cut σ : ℝ) = -(B : ℝ) + ∑ l ∈ Ioc (-(B : ℤ)) L, f.fl l σ := by
  classical
  unfold cut fl; push_cast; rw [sum_boole]

theorem fl_swap {I : Finset (Fin n)} {l : ℤ} {z z' : Fin n} (hz : z ∈ I) (hz' : z' ∈ I)
    (h : z ∈ pos n m d K I l ↔ z' ∈ pos n m d K I l) (σ : Equiv.Perm (Fin n)) : f.fl l (σ * Equiv.swap z z') = f.fl l σ := by
  unfold fl
  rw [chain_eq, chain_eq, mul_smul, swap_smul_same]
  simpa [pos, hz, hz'] using h

theorem two {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) (l : ℤ) :
    Two m I (pos n m d K I l) (f.fl l) x (f.e1 I x l) (f.e2 I x l) where
  hI := hI
  hA := inter_subset_right
  hx := hx
  h1 z hz := by
    unfold e1
    have h0 : ((pos n m d K I l).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨z, hz⟩).ne'
    have zI := (mem_inter.mp hz).2
    rw [eq_div_iff h0, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun z' hz' => pt_swap ((side_iff hI zI).mp (mem_inter.mp hz').2) fun σ _ =>
      f.fl_swap zI (mem_inter.mp hz').2 (iff_of_true hz hz') σ
  h2 z hz := by
    unfold e2
    have h0 : ((I \ pos n m d K I l).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨z, hz⟩).ne'
    obtain ⟨zI, zA⟩ := mem_sdiff.mp hz
    rw [eq_div_iff h0, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun z' hz' => pt_swap ((side_iff hI zI).mp (mem_sdiff.mp hz').1) fun σ _ =>
      f.fl_swap zI (mem_sdiff.mp hz').1 (iff_of_false zA (mem_sdiff.mp hz').2) σ

/-! ## The projection -/

theorem on_side {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m)
    (A : Finset (Fin n)) : on x (σ • A) = on x (σ • (A ∩ I)) := by
  have h : σ⁻¹ x ∈ I := (side_apply hI ((sides n m).inv_mem hσ)).mpr hx
  simp only [on, mem_smul_iff, mem_inter, h, and_true]

/-- the coefficient of the influence of the offset `l` -/
noncomputable def kap (n m d K : ℕ) (I : Finset (Fin n)) (l : ℤ) : ℝ :=
  if (pos n m d K I 0).card ≤ (pos n m d K I l).card then ((I.card : ℝ) - (pos n m d K I l).card) / (I.card - (pos n m d K I 0).card)
  else (pos n m d K I l).card / (pos n m d K I 0).card

theorem cov_cut {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) (h0 : 0 < (pos n m d K I 0).card)
    (h1 : (pos n m d K I 0).card < I.card)
    (hn : ∀ l ∈ Ioc (-(B : ℤ)) L, pos n m d K I 0 ⊆ pos n m d K I l ∨ pos n m d K I l ⊆ pos n m d K I 0) :
    (cov1 m (fun σ => (f.cut σ : ℝ)) (start n m d K) x - (pos n m d K I 0).card / I.card * avg n m fun σ => (f.cut σ : ℝ)) =
      vfac I.card (pos n m d K I 0).card * ((1 - 1 / I.card) * ∑ l ∈ Ioc (-(B : ℤ)) L, kap n m d K I l * f.al I x l) := by
  set a := (pos n m d K I 0).card with ha
  have hst : pos n m d K I 0 = start n m d K ∩ I := by unfold pos rank; simp
  have a0 : (0 : ℝ) < a := by exact_mod_cast h0
  have a1 : (0 : ℝ) < I.card - a := by rw [sub_pos]; exact_mod_cast h1
  have M1 : (1 : ℝ) < I.card := by exact_mod_cast (by omega : 1 < I.card)
  have e1 : cov1 m (fun σ => (f.cut σ : ℝ)) (start n m d K) x =
      -(B : ℝ) * (a / I.card) + ∑ l ∈ Ioc (-(B : ℤ)) L, avg n m fun σ => f.fl l σ * on x (σ • pos n m d K I 0) := by
    have c0 : avg n m (fun σ => (1 : ℝ) * on x (σ • pos n m d K I 0)) = a / I.card := by
      rw [pt_on (Φ := fun _ => (1 : ℝ)), eq_div_iff (by linarith), mul_comm, mul_sum,
        sum_congr rfl fun z (hz : z ∈ pos n m d K I 0) => pt_one hI hx (mem_inter.mp hz).2, sum_const, nsmul_eq_mul, mul_one]
    rw [← c0, ← avg_mul, ← avg_sum, ← avg_add]
    refine avg_congr fun σ hσ => ?_
    dsimp only
    rw [on_side hI hx hσ, hst, f.cut_sum, add_mul, sum_mul]; ring
  have e2 : (avg n m fun σ => (f.cut σ : ℝ)) = -(B : ℝ) + ∑ l ∈ Ioc (-(B : ℤ)) L, avg n m (f.fl l) := by
    have h := avg_const (n := n) (m := m) (-(B : ℝ))
    rw [← avg_sum]; nth_rw 1 [← h]
    rw [← avg_add]; exact avg_congr fun σ _ => f.cut_sum σ
  rw [e1, e2, mul_add, mul_sum, mul_sum, mul_sum]
  have : ∀ l ∈ Ioc (-(B : ℤ)) L, vfac I.card a * ((1 - 1 / I.card) * (kap n m d K I l * f.al I x l)) =
      avg n m (fun σ => f.fl l σ * on x (σ • pos n m d K I 0)) - a / I.card * avg n m (f.fl l) := fun l hl => by
    rw [(f.two hI hx l).cov (hn l hl) inter_subset_right]
    unfold vfac kap al
    rw [← ha]
    have : (I.card : ℝ) - 1 ≠ 0 := by linarith
    split <;> field_simp
  rw [sum_congr rfl this, sum_sub_distrib]; ring

theorem sum_cov1 {I : Finset (Fin n)} (hI : IsSide n m I) (T : Equiv.Perm (Fin n) → ℝ) (A : Finset (Fin n)) :
    ∑ y ∈ I, cov1 m T A y = (A ∩ I).card * avg n m T := by
  unfold cov1
  rw [← avg_sum, ← avg_mul]
  refine avg_congr fun σ hσ => ?_
  rw [← mul_sum, mul_comm]
  congr 1
  rw [sum_congr rfl fun y hy => on_side hI hy hσ A]
  unfold on
  rw [sum_boole, ← card_smul' σ (A ∩ I)]
  congr 2
  ext y; rw [mem_filter, and_iff_right_iff_imp]
  intro h; rw [mem_smul_iff] at h
  exact (side_apply hI ((sides n m).inv_mem hσ)).mp (mem_inter.mp h).2

/-- the projection coefficient is a sum of influences -/
theorem proj_cut (hmn : m ≤ n) {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) (h0 : 0 < (pos n m d K I 0).card)
    (h1 : (pos n m d K I 0).card < I.card)
    (hn : ∀ l ∈ Ioc (-(B : ℤ)) L, pos n m d K I 0 ⊆ pos n m d K I l ∨ pos n m d K I l ⊆ pos n m d K I 0) :
    proj m (fun σ => (f.cut σ : ℝ)) (start n m d K) x = (1 - 1 / I.card) * ∑ l ∈ Ioc (-(B : ℤ)) L, kap n m d K I l * f.al I x l := by
  have key := f.cov_cut hI hx h0 h1 hn
  have hst : pos n m d K I 0 = start n m d K ∩ I := by unfold pos rank; simp
  have hv := vfac_pos h0 h1
  have c := sum_cov1 hI (fun σ => (f.cut σ : ℝ)) (start n m d K)
  rcases hI with rfl | rfl
  · rw [card_inside hmn] at key hv ⊢
    rw [proj_in hx, c, ← hst, div_eq_iff hv.ne', mul_comm _ (vfac _ _)]
    rw [← key]; ring
  · rw [card_out hmn] at key hv ⊢
    rw [proj_out hx, c, sdiff_eq_inter_compl, ← hst, div_eq_iff hv.ne', mul_comm _ (vfac _ _)]
    rw [← key]; ring

/-! ## The size of the influences -/

/-- the step at zero -/
def st (l : ℤ) : ℝ := if l ≤ 0 then 1 else 0

theorem layers {T : ℤ} {b c : ℤ} (hb : b ≤ T) (hc : T ≤ c) (hb0 : b ≤ 0) (hc0 : 0 ≤ c) :
    ∑ l ∈ Ioc b c, |(if l ≤ T then (1 : ℝ) else 0) - st l| = |(T : ℝ)| ∧
      ∑ l ∈ Ioc b c, |(l : ℝ)| * |(if l ≤ T then (1 : ℝ) else 0) - st l| ≤ (T : ℝ) ^ 2 := by
  have e : ∀ l : ℤ, |(if l ≤ T then (1 : ℝ) else 0) - st l| = if l ∈ Ioc (min T 0) (max T 0) then 1 else 0 := fun l => by
    simp only [st, mem_Ioc]
    by_cases h1 : l ≤ T <;> by_cases h2 : l ≤ 0
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by omega)]; simp
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; simp
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; simp
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; simp
  have s : (Ioc b c).filter (· ∈ Ioc (min T 0) (max T 0)) = Ioc (min T 0) (max T 0) := by
    ext l; simp only [mem_filter, mem_Ioc]; omega
  have k : ((Ioc (min T 0) (max T 0)).card : ℝ) = |(T : ℝ)| := by
    rw [Int.card_Ioc, ← Int.cast_natCast, ← Int.cast_abs]; congr 1
    rcases le_total T 0 with h | h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega
  constructor
  · rw [sum_congr rfl fun l _ => e l, sum_boole, s, k]
  · rw [sum_congr rfl fun l _ => by rw [e l, mul_ite, mul_one, mul_zero], ← sum_filter, s, ← sq_abs, sq, ← k, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun l hl => ?_
    rw [k, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
    rw [mem_Ioc] at hl; rcases le_total T 0 with h | h
    · rw [abs_of_nonpos h, abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg h, abs_of_nonneg (by omega)]; omega

end Test
end Last
