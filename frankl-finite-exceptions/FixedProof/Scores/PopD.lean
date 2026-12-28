module

public import FixedProof.Scores.PopC

@[expose] public section

/-! # Proposition 47, step (ii) for families: pieces -/

open Finset LastTools
open scoped BigOperators Classical
namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem avg_abs (f : Equiv.Perm (Fin n) → ℝ) : |avg n m f| ≤ avg n m fun σ => |f σ| := by
  have h1 : avg n m f ≤ avg n m fun σ => |f σ| := avg_mono fun σ _ => le_abs_self _
  have h2 : avg n m (fun σ => -1 * |f σ|) ≤ avg n m f := avg_mono fun σ _ => by linarith [neg_abs_le (f σ)]
  rw [avg_mul] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem BL_real (hr : 1 ≤ r) (L : ℕ) : ((BL r L : ℤ) : ℝ) = (r - 1) * L := by unfold BL; push_cast [Nat.cast_sub hr]; ring

/-- the ranks of the clip exist -/
theorem Cut.clip_ranks (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) : BL r L ≤ K ∧ (K : ℤ) + L ≤ d := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have R0 : (0 : ℤ) ≤ RR r L := by unfold RR; positivity
  have := hn.toNum.room.one (j := -BL r L) (l := 0) (by rw [abs_neg, abs_of_nonneg hB]; linarith) (by simpa using by linarith)
  exact ⟨by linarith [this.1], by have := hn.e1; have := hn.LB.2; linarith⟩

/-- exponential moments of the scores along the chain -/
theorem Cut.score_avg (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD : 0 < D) {v : Fin n → ℝ}
    (hv : Centred m v) (hQ : normSq v ≤ D ^ 2) {j : ℤ} (j1 : -BL r L ≤ j) (j2 : j ≤ L) : avg n m (fun σ => Real.exp (|lin v (chain m d σ (rank K j))| / D)) ≤ 1000 := by
  have hmn : m ≤ n := by have := c.hdm; omega
  obtain ⟨hK', hd'⟩ := c.clip_ranks hη hL hLm
  have sub : ∀ I : Finset (Fin n), ∑ x ∈ I, v x ^ 2 ≤ D ^ 2 := fun I => (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _).trans hQ
  refine (le_of_eq (avg_E2 hmn _ _ fun σ => ?_)).trans (Sc.score_exp (U := IU n m) (V := OV n m) (κ := K) (e := (d : ℤ) - K) hD ⟨hv.1, hv.2, sub _, sub _⟩ j)
  have k1 := chain_parts (K := K) (d := d) hmn σ (l := j) (by linarith) (by linarith)
  obtain ⟨p1, p2⟩ := union_parts (n := n) (m := m) (Od.im_sub (wU hmn σ) (pI _ K j)) (Od.im_sub (wV hmn σ) (pO _ ((d : ℤ) - K) j))
  rw [lin_parts (m := m) v, k1, p1, p2]; rfl

/-- the mean of a partner lies in the clip -/
theorem partner_abs (hr : 1 ≤ r) (L : ℕ) (X : Finset (Fin n)) : |partnerMean r m d K L F X| ≤ (r - 1) * ((r - 1) * L + L) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  unfold partnerMean FF
  rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
  refine mul_le_mul_of_nonneg_left ((E2_abs_le _).trans ((E2_mono fun w w' => ?_).trans_eq (E2_const _))) (by linarith)
  have h1 := cut_ge (fun l => famT n m (((r - 1) * L : ℕ) : ℤ) L F l (w.im (pI _ K l)) (w'.im (pO _ ((d : ℤ) - K) l))) (-(((r - 1) * L : ℕ) : ℤ)) L
  have h2 := cut_le (fun l => famT n m (((r - 1) * L : ℕ) : ℤ) L F l (w.im (pI _ K l)) (w'.im (pO _ ((d : ℤ) - K) l))) (show -(((r - 1) * L : ℕ) : ℤ) ≤ L by omega)
  have b := BL_real hr L
  unfold BL at b
  have h1' : (-(((r - 1) * L : ℕ) : ℤ) : ℝ) ≤ (co (famT n m (((r - 1) * L : ℕ) : ℤ) L F) K ((d : ℤ) - K) (((r - 1) * L : ℕ) : ℤ) L w w' : ℝ) := by unfold co; exact_mod_cast h1
  have h2' : (co (famT n m (((r - 1) * L : ℕ) : ℤ) L F) K ((d : ℤ) - K) (((r - 1) * L : ℕ) : ℤ) L w w' : ℝ) ≤ (L : ℝ) := by unfold co; exact_mod_cast h2
  rw [b] at h1'
  have : 0 ≤ (r - 1 : ℝ) * L := mul_nonneg (by linarith) L0
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem cutoff_abs_clip (hr : 1 ≤ r) (L : ℕ) (σ : Equiv.Perm (Fin n)) : |(cutoff r m d K L F σ : ℝ)| ≤ (r - 1) * L + L := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h1 : ((-((r - 1 : ℕ) * L : ℤ) : ℤ) : ℝ) ≤ (cutoff r m d K L F σ : ℝ) := by exact_mod_cast cutoff_ge (m := m) (d := d) (K := K) (F := F) L σ
  have h2 : (cutoff r m d K L F σ : ℝ) ≤ (L : ℝ) := by exact_mod_cast cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
  push_cast [Nat.cast_sub hr] at h1
  have : 0 ≤ (r - 1 : ℝ) * L := mul_nonneg (by linarith) L0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `M(1) = E T` -/
theorem Mfam_one (p : Fin n → ℝ) (L : ℕ) : Mfam r m d K L F p (fun _ => 1) = avg n m fun σ => (cutoff r m d K L F σ : ℝ) := by
  unfold Mfam
  rw [← avg_sum]
  refine avg_congr fun σ _ => ?_
  simp only [mul_one]
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  rw [sum_sub_distrib]
  have e1 : ∑ j ∈ Ioc (-BL r L) (L : ℤ), (if j ≤ 0 then (1 : ℝ) else 0) = BL r L := by
    rw [← sum_filter]
    have : (Ioc (-BL r L) (L : ℤ)).filter (fun j => j ≤ 0) = Ioc (-BL r L) 0 := by ext j; simp only [mem_filter, mem_Ioc]; omega
    rw [this, sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
    have : (((0 - -BL r L).toNat : ℤ) : ℝ) = BL r L := by rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    exact_mod_cast this
  rw [e1]
  unfold cutoff ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold BL; push_cast; ring

theorem Mfam_sub (p : Fin n → ℝ) (L : ℕ) (g g' : ℝ → ℝ) : Mfam r m d K L F p (fun x => g x - g' x) = Mfam r m d K L F p g - Mfam r m d K L F p g' := by
  unfold Mfam
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← avg_sub]; exact avg_congr fun σ _ => by ring

/-- a function with an exponential bound -/
theorem Cut.Mfam_small (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD : 0 < D) {v : Fin n → ℝ}
    (hv : Centred m v) (hQ : normSq v ≤ D ^ 2) {ρ : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E) (hρ : ∀ x, |ρ x| ≤ E * Real.exp (√(m : ℝ) / D * |x|)) :
    |Mfam r m d K L F (fun x => v x / √(m : ℝ)) ρ| ≤ 1000 * r * L * E := by
  have m0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 c.m0'
  have r1 : 1 ≤ r := by have := c.hr; omega
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  unfold Mfam
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1000 * E) fun j hj => ?_).trans_eq ?_)
  · obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
    have s := c.score_avg hη hL hLm hD hv hQ j1.le j2
    refine (avg_abs _).trans ?_
    calc _ ≤ avg n m fun σ => E * Real.exp (|lin v (chain m d σ (rank K j))| / D) := avg_mono fun σ _ => ?_
      _ = E * avg n m fun σ => Real.exp (|lin v (chain m d σ (rank K j))| / D) := avg_mul _ _
      _ ≤ E * 1000 := by gcongr
      _ = _ := by ring
    have e : lin (fun x => v x / √(m : ℝ)) (chain m d σ (rank K j)) = lin v (chain m d σ (rank K j)) / √(m : ℝ) := by unfold lin; rw [sum_div]
    have l1 : |ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0| ≤ 1 := by unfold ind; split_ifs <;> norm_num
    rw [abs_mul]
    refine (mul_le_mul l1 (hρ _) (abs_nonneg _) zero_le_one).trans_eq ?_
    rw [one_mul, e, abs_div, abs_of_pos m0]
    congr 2; field_simp
  · rw [Int.card_Ioc, nsmul_eq_mul]
    have : ((((L : ℤ) - -BL r L).toNat : ℤ) : ℝ) = r * L := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; rw [BL_real r1]; ring
    have : (((L : ℤ) - -BL r L).toNat : ℝ) = r * L := by exact_mod_cast this
    rw [this]; ring

/-- exponential moments of the score at the cutoff -/
theorem Cut.score_cut (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD : 0 < D) {v : Fin n → ℝ}
    (hv : Centred m v) (hQ : normSq v ≤ D ^ 2) : avg n m (fun σ => Real.exp (|lin v (atCut r m d K L F σ)| / D)) ≤ 2000 * r * L := by
  have r1 : 1 ≤ r := by have := c.hr; omega
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc _ ≤ avg n m fun σ => ∑ j ∈ Icc (-BL r L) (L : ℤ), Real.exp (|lin v (chain m d σ (rank K j))| / D) := avg_mono fun σ _ => by
        have h1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L σ
        have h2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
        exact single_le_sum (f := fun j => Real.exp (|lin v (chain m d σ (rank K j))| / D)) (fun _ _ => (Real.exp_pos _).le) (mem_Icc.2 ⟨by unfold BL; push_cast; exact h1, h2⟩)
    _ = ∑ j ∈ Icc (-BL r L) (L : ℤ), avg n m fun σ => Real.exp (|lin v (chain m d σ (rank K j))| / D) := avg_sum _ _
    _ ≤ (Icc (-BL r L) (L : ℤ)).card • (1000 : ℝ) := sum_le_card_nsmul _ _ _ fun j hj => c.score_avg hη hL hLm hD hv hQ (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
    _ = (r * L + 1) * 1000 := by
        rw [Int.card_Icc, nsmul_eq_mul]
        have : ((((L : ℤ) + 1 - -BL r L).toNat : ℤ) : ℝ) = r * L + 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; push_cast; rw [BL_real r1]; ring
        have : (((L : ℤ) + 1 - -BL r L).toNat : ℝ) = r * L + 1 := by exact_mod_cast this
        rw [this]
    _ ≤ _ := by nlinarith

end Last
