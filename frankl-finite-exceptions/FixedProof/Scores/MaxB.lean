module

public import FixedProof.Scores.MaxA

@[expose] public section

/-! **Lemma 45, step (1)** in abstract form: between two stopping times `σ ≤ ρ` an adapted process changes by at most `θ (1 + ρ - σ)`, outside an
event of probability `16 (ν_d + 2 ν_v)/θ²`, where `ν_d`, `ν_v` are the mean squares of the largest drift and the mean of the largest conditional variance. -/
open Finset
open scoped BigOperators Classical

namespace Last.Sc
variable {𝔊 Ω : Type*} [Group 𝔊] [Fintype 𝔊] [MulAction 𝔊 Ω] [Fintype Ω] [Nonempty Ω]
variable {G : ℕ → Subgroup 𝔊} {M : ℕ → Ω → ℝ}

/-- the drift of the step `i → i + 1` -/
noncomputable def dr (G : ℕ → Subgroup 𝔊) (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := ce (G i) (M (i + 1)) ω - M i ω
/-- the martingale part of the step -/
noncomputable def xi (G : ℕ → Subgroup 𝔊) (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := M (i + 1) ω - ce (G i) (M (i + 1)) ω
/-- its conditional variance -/
noncomputable def vr (G : ℕ → Subgroup 𝔊) (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := ce (G i) (fun ω => xi G M i ω ^ 2) ω

/-- a stopping time -/
def Stop (G : ℕ → Subgroup 𝔊) (σ : Ω → ℕ) : Prop := ∀ i, ∀ h ∈ G i, ∀ ω, (σ (h • ω) ≤ i ↔ σ ω ≤ i)

/-- the indicator of `σ ≤ i < ρ` -/
noncomputable def win (σ ρ : Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ := if σ ω ≤ i ∧ ¬ ρ ω ≤ i then 1 else 0

theorem anti_le (hG : ∀ i, G (i + 1) ≤ G i) {i k : ℕ} (h : i ≤ k) : G k ≤ G i := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (hG k).trans ih

theorem win_meas {σ ρ : Ω → ℕ} (hσ : Stop G σ) (hρ : Stop G ρ) (i : ℕ) : Meas (G i) (win σ ρ i) := fun h hh ω => by
  unfold win; simp only [hσ i h hh ω, hρ i h hh ω]

theorem xi_meas (hG : ∀ i, G (i + 1) ≤ G i) (hM : ∀ i, Meas (G i) (M i)) {i k : ℕ} (h : i < k) : Meas (G k) (xi G M i) := by
  have m1 := (hM (i + 1)).anti (anti_le hG (show i + 1 ≤ k by omega))
  have m2 : Meas (G k) (ce (G i) (M (i + 1))) := ce_meas.anti (anti_le hG h.le)
  intro g hg ω; unfold xi; rw [m1 g hg ω, m2 g hg ω]

theorem ce_xi (hM : ∀ i, Meas (G i) (M i)) (i : ℕ) : ce (G i) (xi G M i) = fun _ => 0 := by
  unfold xi; rw [ce_sub, ce_of_meas (ce_meas (H := G i) (f := M (i + 1)))]; ext; ring

theorem win_tele {σ ρ : Ω → ℕ} {n : ℕ} (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρ : ∀ ω, ρ ω ≤ n) (ω : Ω) :
    ∑ i ∈ range n, win σ ρ i ω * (dr G M i ω + xi G M i ω) = M (ρ ω) ω - M (σ ω) ω := by
  have e : ∀ i, dr G M i ω + xi G M i ω = M (i + 1) ω - M i ω := fun i => by unfold dr xi; ring
  simp only [e, win, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have f : (range n).filter (fun i => σ ω ≤ i ∧ ¬ ρ ω ≤ i) = Ico (σ ω) (ρ ω) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico, not_le]; constructor
    · rintro ⟨_, a, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith [hρ ω], a, b⟩
  rw [f, sum_Ico_eq_sub _ (hσρ ω), sum_range_sub (fun k => M k ω), sum_range_sub (fun k => M k ω)]; ring

theorem win_count {σ ρ : Ω → ℕ} {n : ℕ} (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρ : ∀ ω, ρ ω ≤ n) (ω : Ω) :
    ∑ i ∈ range n, win σ ρ i ω = (ρ ω - σ ω : ℕ) := by
  simp only [win]
  rw [← sum_filter]
  have f : (range n).filter (fun i => σ ω ≤ i ∧ ¬ ρ ω ≤ i) = Ico (σ ω) (ρ ω) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico, not_le]; constructor
    · rintro ⟨_, a, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith [hρ ω], a, b⟩
  rw [f]; simp

theorem win01 (σ ρ : Ω → ℕ) (i : ℕ) (ω : Ω) : 0 ≤ win σ ρ i ω ∧ win σ ρ i ω ≤ 1 := by unfold win; split_ifs <;> norm_num

/-- the martingale part between two stopping times: orthogonality of increments -/
theorem mart_sq (hG : ∀ i, G (i + 1) ≤ G i) (hM : ∀ i, Meas (G i) (M i)) {σ ρ : Ω → ℕ} (hσ : Stop G σ) (hρ : Stop G ρ) (n : ℕ) :
    EE (fun ω => (∑ i ∈ range n, win σ ρ i ω * xi G M i ω) ^ 2) = ∑ i ∈ range n, EE (fun ω => win σ ρ i ω * vr G M i ω) := by
  have cross : ∀ i k, i < k → EE (fun ω => win σ ρ i ω * xi G M i ω * (win σ ρ k ω * xi G M k ω)) = 0 := by
    intro i k hik
    have m : Meas (G k) (fun ω => win σ ρ i ω * xi G M i ω * win σ ρ k ω) := by
      intro g hg ω
      have a := (win_meas hσ hρ i).anti (anti_le hG hik.le) g hg ω
      have b := xi_meas hG hM hik g hg ω
      have c := win_meas hσ hρ k g hg ω
      simp only [a, b, c]
    have := EE_mul_ce m (xi G M k)
    rw [ce_xi hM k] at this
    simp only [mul_zero, EE_const] at this
    rw [← this]; congr 1; ext ω; ring
  have diag : ∀ i, EE (fun ω => win σ ρ i ω * xi G M i ω * (win σ ρ i ω * xi G M i ω)) = EE (fun ω => win σ ρ i ω * vr G M i ω) := by
    intro i
    have e : (fun ω => win σ ρ i ω * xi G M i ω * (win σ ρ i ω * xi G M i ω)) = fun ω => win σ ρ i ω * xi G M i ω ^ 2 := by
      ext ω; have : win σ ρ i ω * win σ ρ i ω = win σ ρ i ω := by unfold win; split_ifs <;> norm_num
      linear_combination xi G M i ω ^ 2 * this
    rw [e]; exact EE_mul_ce (win_meas hσ hρ i) _
  simp only [sq, sum_mul_sum, EE_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single i (fun k _ hk => ?_) (fun h => absurd hi h), diag]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [← cross k i h]; congr 1; ext ω; ring
  · exact cross i k h

theorem markov {X : Ω → ℝ} {c : ℝ} (hc : 0 < c) : EE (fun ω => if c < |X ω| then (1 : ℝ) else 0) ≤ EE (fun ω => X ω ^ 2) / c ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← EE_mul]
  refine EE_mono fun ω => ?_
  split_ifs with h
  · rw [mul_one, ← sq_abs (X ω)]; exact pow_le_pow_left₀ hc.le h.le 2
  · simp; positivity

/-- **Step (1) of Lemma 45**, abstract form -/
theorem window (hG : ∀ i, G (i + 1) ≤ G i) (hM : ∀ i, Meas (G i) (M i)) {σ ρ : Ω → ℕ} (hσ : Stop G σ) (hρ : Stop G ρ) {n : ℕ}
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρn : ∀ ω, ρ ω ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    EE (fun ω => if θ * (1 + (ρ ω - σ ω : ℕ)) < |M (ρ ω) ω - M (σ ω) ω| then (1 : ℝ) else 0) ≤
      16 / θ ^ 2 * (EE (fun ω => rmax (fun i => |dr G M i ω|) n ^ 2) + 2 * EE (fun ω => rmax (fun i => vr G M i ω) n)) := by
  set νv := EE (fun ω => rmax (fun i => vr G M i ω) n)
  set R : Ω → ℝ := fun ω => rmax (fun i => |dr G M i ω|) n
  have v0 : ∀ i ω, 0 ≤ vr G M i ω := fun i ω => by
    unfold vr ce; exact expect_nonneg fun _ _ => sq_nonneg _
  -- truncated stopping times
  set ρk : ℕ → Ω → ℕ := fun k ω => min (ρ ω) (σ ω + 2 ^ k)
  have sk : ∀ k, Stop G (ρk k) := by
    intro k i h hh ω
    simp only [ρk, min_le_iff]
    have a := hρ i h hh ω
    have b : σ (h • ω) + 2 ^ k ≤ i ↔ σ ω + 2 ^ k ≤ i := by
      by_cases hk : 2 ^ k ≤ i
      · have := hσ (i - 2 ^ k) h ((anti_le hG (Nat.sub_le i (2 ^ k))) hh) ω
        constructor <;> intro c <;> [have := this.1 (by omega); have := this.2 (by omega)] <;> omega
      · constructor <;> intro <;> omega
    rw [a, b]
  have k1 : ∀ k ω, σ ω ≤ ρk k ω := fun k ω => le_min (hσρ ω) (Nat.le_add_right _ _)
  have k2 : ∀ k ω, ρk k ω ≤ n := fun k ω => (min_le_left _ _).trans (hρn ω)
  set N : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ range n, win σ (ρk k) i ω * xi G M i ω
  have NN : ∀ k, EE (fun ω => N k ω ^ 2) ≤ 2 ^ k * νv := by
    intro k
    rw [mart_sq hG hM hσ (sk k) n, ← EE_sum, ← EE_mul]
    refine EE_mono fun ω => ?_
    calc ∑ i ∈ range n, win σ (ρk k) i ω * vr G M i ω ≤ ∑ i ∈ range n, win σ (ρk k) i ω * rmax (fun i => vr G M i ω) n :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_rmax (fun j => vr G M j ω) (mem_range.mp hi).le) (win01 _ _ _ _).1
      _ = ((ρk k ω - σ ω : ℕ) : ℝ) * rmax (fun i => vr G M i ω) n := by rw [← sum_mul, win_count (k1 k) (k2 k)]
      _ ≤ 2 ^ k * rmax (fun i => vr G M i ω) n := by
          refine mul_le_mul_of_nonneg_right ?_ (rmax_nonneg (fun i => v0 i ω) n)
          have : ρk k ω - σ ω ≤ 2 ^ k := Nat.sub_le_iff_le_add'.2 (min_le_right (ρ ω) (σ ω + 2 ^ k))
          exact_mod_cast this
  -- the pointwise inequality
  have pt : ∀ ω, (if θ * (1 + (ρ ω - σ ω : ℕ)) < |M (ρ ω) ω - M (σ ω) ω| then (1 : ℝ) else 0) ≤
      (if θ / 4 < |R ω| then 1 else 0) + ∑ k ∈ range (n + 1), (if θ * 2 ^ k / 4 < |N k ω| then (1 : ℝ) else 0) := by
    intro ω
    have s0 : 0 ≤ ∑ k ∈ range (n + 1), (if θ * 2 ^ k / 4 < |N k ω| then (1 : ℝ) else 0) := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    split_ifs with hB hd
    · linarith
    · push_neg at hd
      set W := ρ ω - σ ω with hW
      have W1 : 1 ≤ W := by
        by_contra h0
        have : ρ ω = σ ω := by have := hσρ ω; omega
        rw [this, sub_self, abs_zero] at hB
        have : (0 : ℝ) ≤ θ * (1 + (W : ℝ)) := by positivity
        linarith
      set k := Nat.log 2 W
      have p1 : 2 ^ k ≤ W := Nat.pow_log_le_self 2 (by omega)
      have p2 : W < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) W
      have kn : k + 1 < n + 1 := by have := Nat.lt_two_pow_self (n := k); have := hρn ω; omega
      have ek : ρk (k + 1) ω = ρ ω := by simp only [ρk]; omega
      have tele := win_tele (G := G) (M := M) (k1 (k + 1)) (k2 (k + 1)) ω
      rw [ek] at tele
      simp only [mul_add, sum_add_distrib] at tele
      have dbd : |∑ i ∈ range n, win σ (ρk (k + 1)) i ω * dr G M i ω| ≤ W * (θ / 4) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have e : ∑ i ∈ range n, win σ (ρk (k + 1)) i ω = W := by rw [win_count (k1 (k + 1)) (k2 (k + 1)), ek]
        rw [← e, sum_mul]
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (win01 _ _ _ _).1]
        refine mul_le_mul_of_nonneg_left ?_ (win01 _ _ _ _).1
        refine le_trans ?_ ((le_abs_self _).trans hd)
        exact le_rmax (fun i => |dr G M i ω|) (by have := mem_range.1 hi; omega)
      have big : θ * 2 ^ (k + 1) / 4 < |N (k + 1) ω| := by
        have a1 : |M (ρ ω) ω - M (σ ω) ω| ≤ W * (θ / 4) + |N (k + 1) ω| := by
          rw [← tele]; exact (abs_add_le _ _).trans (add_le_add dbd le_rfl)
        have a2 : (2 : ℝ) ^ k ≤ W := by exact_mod_cast p1
        have a3 : θ * 2 ^ (k + 1) / 4 ≤ θ * (1 + W) - W * (θ / 4) := by
          rw [pow_succ]; nlinarith
        linarith
      have := single_le_sum (f := fun k => if θ * 2 ^ k / 4 < |N k ω| then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)
        (mem_range.2 kn)
      simp only [big, if_true] at this
      linarith
    · positivity
    · positivity
  refine (EE_mono pt).trans ?_
  rw [EE_add, EE_sum]
  have t1 := markov (X := R) (c := θ / 4) (by positivity)
  have t2 : ∀ k ∈ range (n + 1), EE (fun ω => if θ * 2 ^ k / 4 < |N k ω| then (1 : ℝ) else 0) ≤ 16 * νv / θ ^ 2 * (1 / 2) ^ k := fun k _ => by
    refine (markov (X := N k) (c := θ * 2 ^ k / 4) (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine (NN k).trans (le_of_eq ?_)
    rw [one_div, inv_pow]; field_simp; ring
  have t3 : ∑ k ∈ range (n + 1), 16 * νv / θ ^ 2 * (1 / 2 : ℝ) ^ k ≤ 16 * νv / θ ^ 2 * 2 := by
    rw [← mul_sum]
    have : 0 ≤ νv := EE_nonneg fun ω => rmax_nonneg (fun i => v0 i ω) n
    gcongr; exact sum_geometric_two_le _
  have t4 : EE (fun ω => R ω ^ 2) / (θ / 4) ^ 2 = 16 / θ ^ 2 * EE (fun ω => R ω ^ 2) := by field_simp; ring
  calc _ ≤ EE (fun ω => R ω ^ 2) / (θ / 4) ^ 2 + 16 * νv / θ ^ 2 * 2 := add_le_add t1 ((sum_le_sum t2).trans t3)
    _ = _ := by rw [t4]; ring

end Last.Sc
