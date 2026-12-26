module
public import CrossMany.Near
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
namespace Large
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ} (h : Large r ε p θ t n G a)
include h
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p

theorem cap_bound (i : Fin r) : (a i:ℝ) ≤ (1-1/K)*M := by
  have le := (single_le_sum (fun j _ => (h.line_pos j).le) (mem_univ i)).trans h.slack
  exact (h.caps.rank i).le.trans (mul_le_mul_of_nonneg_right le (by positivity))

theorem cap_lt_dim (i : Fin r) : a i < n+1 := by
  have b := h.cap_bound i
  have m0 : 0 < M := by positivity
  have u : (a i:ℝ) < M := b.trans_lt (mul_lt_of_lt_one_left m0 (sub_lt_self _ (one_div_pos.mpr h.pos)))
  exact_mod_cast u

theorem raise_factor (i : Fin r) :
    1 ≤ 2*K*p i*factor p (n+1) a i (a i+1) := by
  have k0 := h.pos
  have k1 : 1 ≤ K := by linarith [h.big]
  have m0 : 0 < M := by positivity
  have hw : 0 < w i := odds_pos (h.valid i)
  have hp := (h.valid i).1
  have b : z (w i) (n+1) (a i) ≤ 1-1/K :=
    le_of_mul_le_mul_right ((z_bound hw (Nat.succ_pos n) _).trans (h.cap_bound i)) m0
  have u : z (w i) (n+1) (a i+1) ≤ 1 :=
    le_of_mul_le_mul_right ((z_bound hw (Nat.succ_pos n) _).trans
      (by rw [one_mul]; exact_mod_cast h.cap_lt_dim i)) m0
  have sp := S_pos hw (n+1) (a i)
  have l : w i * (1/K) ≤ factor p (n+1) a i (a i+1) := by
    rw [factor,le_div_iff₀ sp,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith : 1/K ≤ 1-z (w i) (n+1) (a i)) sp.le) hw.le).trans
    rw [← z_identity hw (Nat.succ_pos n)]
    exact mul_le_of_le_one_left (S_pos hw _ _).le u
  have m : 1 ≤ factor p (n+1) a i (a i+1) := by
    rw [factor,one_le_div sp,S_succ]
    exact le_add_of_nonneg_right (by positivity)
  have v : 1-p i ≤ K*p i*factor p (n+1) a i (a i+1) := by
    unfold oddsVec odds at l; field_simp at l; linarith
  have y := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le k1 m) hp.le
  linarith

theorem transfer_one {i j : Fin r} (hne : j ≠ i) (hj : 1 ≤ a j) :
    S (w j) (n+1) (a j-1) ≤ 4*K*p i*S (w j) (n+1) (a j) := by
  have k0 := h.pos
  have hw : 0 < w j := odds_pos (h.valid j)
  have hp := (h.valid i).1
  have u := (h.obs.transfer h.rows h.valid a h.caps.budget hne hj).trans h.ratio_bounds.1
  have v : 1+1/(2*K) ≤ 2 := by
    have b : 1/(2*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [h.big])
    linarith
  have l : 0 ≤ factor p (n+1) a j (a j-1) := div_nonneg (S_pos hw _ _).le (S_pos hw _ _).le
  rw [← div_le_iff₀ (S_pos hw _ _)]
  change factor p (n+1) a j (a j-1) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h.raise_factor i) l,
    mul_le_mul_of_nonneg_left (u.trans v) (by positivity : 0 ≤ K*p i)]

theorem relative_deficit {i j : Fin r} (hne : j ≠ i) :
    shortfall (w j) (n+1) (a j) ≤ 8*K^2*p i := by
  have hw : 0 < w j := odds_pos (h.valid j)
  have hp := (h.valid i).1
  have k0 := h.pos
  have hm := Nat.succ_pos n
  by_cases hj : a j = 0
  · rw [hj,shortfall,z_zero]; simp; positivity
  have hj' : 1 ≤ a j := by omega
  have u := h.transfer_one hne hj'
  have b := h.exhaust.2 j
  have hjn := (h.cap_lt_dim j).le
  generalize a j = k at u b hjn ⊢
  cases k with
  | zero => simp [shortfall]; positivity
  | succ k =>
    rw [Nat.add_sub_cancel] at u
    let D := shortfall (w j) (n+1) (k+1)
    have e := shortfall_sum hw hm (k+1)
    rw [sum_range_succ,← shortfall_sum hw hm k,S_succ] at e
    have d := mul_le_mul_of_nonneg_right (shortfall_mono hw hm (Nat.le_succ k) hjn)
      (S_pos hw (n+1) k).le
    have v : D*topAtom (w j) (n+1) (k+1) ≤ S (w j) (n+1) k := by
      unfold D topAtom ThreeWise.bin
      linarith only [e,d]
    apply le_of_mul_le_mul_right _ (S_pos hw (n+1) (k+1))
    have l := mul_le_mul_of_nonneg_left b (shortfall_nonneg hw hm (k+1))
    change D*_ ≤ D*_ at l
    change D*_ ≤ _
    linarith only [l,mul_le_mul_of_nonneg_left (v.trans u) k0.le]

theorem cap_relative {i j : Fin r} (hne : j ≠ i) :
    (a j:ℝ) ≤ M*rates p θ j + 16*K^2*p i := by
  have e := h.relative_deficit hne
  have hw : 0 < w j := odds_pos (h.valid j)
  have hm := Nat.succ_pos n
  have u := mean_deficit hw (h.obs.right j) Fin.le_last (h.cap_lt_dim j).le
  rw [← shortfall_mul hw hm] at u
  have b := (le_div_iff₀ (S_pos hw (n+1) (a j))).mp (h.ratio_bounds.2 j)
  have v := mul_le_mul_of_nonneg_right e (S_pos hw (n+1) (a j)).le
  have d := h.obs.pos h.valid j
  have y := (div_le_iff₀ d).mp (h.obs.last_le h.rows h.valid h.root j)
  apply le_of_mul_le_mul_right _ d
  have hp := (h.valid i).1
  linarith only [u,v,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (n+1) : 0 ≤ M),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ K^2*p i)]

theorem relative (i : Fin r) :
    (∑ j ∈ univ.erase i, (a j:ℝ)/M) ≤ p i*(1+K^6/M) := by
  have u := sum_le_sum (s := univ.erase i) fun j hj => h.cap_relative (mem_erase.mp hj).1
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u
  have m0 : 0 < M := by positivity
  have hp := (h.valid i).1
  have b := mul_le_mul_of_nonneg_left (other_rates h.valid h.root i) m0.le
  have rK : (r:ℝ) ≤ K := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1
  have s : ((univ.erase i).card:ℝ) ≤ K := le_trans (by exact_mod_cast card_finset_fin_le _) rK
  have f : ((univ.erase i).card:ℝ)*(16*K^2) ≤ K^6 := by
    have k1 : 1 ≤ K := by linarith [h.big]
    apply le_trans _ (pow_le_pow_right₀ k1 (by decide : 4 ≤ 6))
    linarith only [mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ 16*K^2),
      mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ K^3),pow_pos (h.pos) 3]
  rw [← sum_div,div_le_iff₀ m0, mul_assoc,add_mul,div_mul_cancel₀ _ m0.ne']
  linarith only [b,u,mul_le_mul_of_nonneg_right f hp.le]
end Large
end CrossMany
