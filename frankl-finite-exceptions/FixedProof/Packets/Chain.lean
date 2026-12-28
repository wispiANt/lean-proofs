module

public import FixedProof.Packets.Start

@[expose] public section

/-!
# The positions `H_k` are random starts

Tails of `H_k`, and the observations that determine `{H_k ≥ s}`.
-/

open Finset LastTools
open scoped Fin.NatCast Fin.CommRing

namespace Packets

section rows
variable {r : ℕ} [NeZero r]

/-- the rows `c + n`, `n ∈ I` -/
def rows (c : Fin r) (I : Finset ℕ) : Finset (Fin r) := univ.filter fun j => (j - c).val ∈ I

lemma off_val (c : Fin r) {n : ℕ} (hn : n < r) : (c + (n : Fin r) - c).val = n := by
  rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hn]

lemma mem_rows (c : Fin r) (I : Finset ℕ) {n : ℕ} (hn : n < r) : c + (n : Fin r) ∈ rows c I ↔ n ∈ I := by
  rw [rows, mem_filter, off_val c hn]; simp only [mem_univ, true_and]

lemma exists_off (c j : Fin r) : ∃ n < r, j = c + (n : Fin r) :=
  ⟨(j - c).val, (j - c).2, by rw [Fin.cast_val_eq_self]; ring⟩

lemma off_succ (c : Fin r) (n : ℕ) : c + (n : Fin r) + 1 = c + ((n + 1 : ℕ) : Fin r) := by push_cast; ring

lemma off_inj (c : Fin r) {m n : ℕ} (hm : m < r) (hn : n < r) : c + (m : Fin r) = c + (n : Fin r) ↔ m = n := by
  constructor
  · intro h; have := off_val c hm; rw [h, off_val c hn] at this; exact this.symm
  · rintro rfl; rfl

lemma obs_rows (c : Fin r) {I J : Finset ℕ} {z : ℕ → ℤ} {i l : ℕ} (hi : i < r) (hl : l < r) (hI : ∀ n ∈ I, n + 1 < r)
    (h1 : ∀ n ∈ J, n ∈ I ∧ n + 1 ∈ I ∧ z n = 0) (h2 : ∀ n ∈ I, n ∉ J → n + 1 ∉ I) (h3 : i ∉ I) (h4 : l ∉ I) (h5 : i ≠ l) :
    Obs (rows c I) (fun j => z (j - c).val) (rows c J) (c + (i : Fin r)) (c + (l : Fin r)) := by
  refine ⟨fun e he => ?_, fun e he he' => ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := exists_off c e
    rw [mem_rows c _ hn] at he
    obtain ⟨a, b, d⟩ := h1 n he
    rw [mem_rows c _ hn, off_succ, mem_rows c _ (hI n a), off_val c hn]; exact ⟨a, b, d⟩
  · obtain ⟨n, hn, rfl⟩ := exists_off c e
    rw [mem_rows c _ hn] at he he'
    rw [off_succ, mem_rows c _ (hI n he)]; exact h2 n he he'
  · rwa [mem_rows c _ hi]
  · rwa [mem_rows c _ hl]
  · rwa [Ne, off_inj c hi hl]

end rows

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- the position after `k` rows, starting with the row `c` -/
def H (D : Fin r → Finset (X.ι → Fin r)) (c : Fin r) (k : ℕ) (ω : X.Ω) : ℤ :=
  pos X.B X.L (fun j x y => X.Y j x y ω ∈ D j) c k

variable {X} {ϑ : ℝ} {D : Fin r → Finset (X.ι → Fin r)}

lemma H_zero (c : Fin r) (ω : X.Ω) : X.H D c 0 ω = 0 := rfl

lemma H_succ (c : Fin r) (k : ℕ) (ω : X.Ω) :
    X.H D c (k + 1) ω = X.H D c k ω + X.T (D (c + (k : Fin r))) (c + (k : Fin r)) (X.H D c k ω) ω := rfl

lemma H_abs (c : Fin r) (k : ℕ) (ω : X.Ω) : |X.H D c k ω| ≤ (k * X.B : ℕ) := by
  have h1 := pos_le (B := X.B) (L := X.L) (φ := fun j x y => X.Y j x y ω ∈ D j) c k
  have h2 := pos_ge (B := X.B) (L := X.L) (φ := fun j x y => X.Y j x y ω ∈ D j) c k
  have h3 : ((k * X.L : ℕ) : ℤ) ≤ (k * X.B : ℕ) := by exact_mod_cast Nat.mul_le_mul_left k X.B_ge
  push_cast at h3 ⊢
  exact abs_le.2 ⟨h2, h1.trans h3⟩

/-- constant of the tails of the positions -/
noncomputable def cH (r : ℕ) : ℝ := (4 * r ^ 2) ^ 8 * (r * cW + 1)

lemma cW_ge : 1 ≤ cW := by
  have h1 : (1 : ℝ) ≤ Real.exp (1 / 16 + 1 / 4) := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ Nat.factorial 8 := by norm_num [Nat.factorial]
  unfold cW; nlinarith

lemma cH_ge : 1 ≤ cH r := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have h1 : (1 : ℝ) ≤ (4 * r ^ 2) ^ 8 := one_le_pow₀ (by nlinarith)
  have h2 := cW_ge
  have h3 : 1 ≤ r * cW + 1 := by nlinarith
  unfold cH; nlinarith

lemma w_scale {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {s t : ℝ} (h : |s| ≤ 2 * k * |t|) : w t ≤ 4 * r ^ 2 * w s := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ r := by exact_mod_cast hkr
  unfold w
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : s ^ 2 ≤ (2 * k * |t|) ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs] at h3
  have h4 : (k : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg t)]

/-- **Tails of the positions** -/
lemma H_tail (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {s : ℤ} (hs : |s| ≤ X.N) :
    X.E (fun ω => (ind (s ≤ X.H D c k ω) - ind (s ≤ 0)) ^ 2) ≤ cH r * w (X.η * s) ^ 8 := by
  have hη := X.η_pos
  have hkR : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have b1 : ∀ ω, (ind (s ≤ X.H D c k ω) - ind (s ≤ 0)) ^ 2 ≤ 1 := fun ω => by unfold ind; split_ifs <;> norm_num
  have hws := w_pos (X.η * s)
  rcases lt_or_ge |s| k with h0 | h0
  · refine (X.E_mono fun ω _ => b1 ω).trans ?_
    rw [X.E_const]
    have h1 : 1 ≤ 4 * r ^ 2 * w (X.η * s) := by
      have h2 : |(s : ℝ)| ≤ k := by exact_mod_cast h0.le
      have h3 : (X.η * s) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_of_pos hη]; have := X.η_le_one; nlinarith [abs_nonneg (s : ℝ)]
      unfold w; rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
    calc (1 : ℝ) ≤ (4 * r ^ 2 * w (X.η * s)) ^ 8 := one_le_pow₀ h1
      _ = (4 * r ^ 2) ^ 8 * 1 * w (X.η * s) ^ 8 := by ring
      _ ≤ _ := by unfold cH; have := cW_pos; gcongr; nlinarith
  -- steps of equal length
  set t : ℤ := |s| / k with ht
  have hk0 : (0 : ℤ) < k := by omega
  have ht1 : 1 ≤ t := (Int.le_ediv_iff_mul_le hk0).2 (by omega)
  have ht2 : k * t ≤ |s| := Int.mul_ediv_self_le hk0.ne'
  have ht3 : |s| < k * (t + 1) := by have := Int.lt_ediv_add_one_mul_self |s| hk0; rw [mul_comm]; exact this
  have hwt : w (X.η * t) ≤ 4 * r ^ 2 * w (X.η * s) := by
    refine w_scale hk hkr ?_
    rw [abs_mul, abs_mul, abs_of_pos hη]
    have h1 : |s| ≤ 2 * k * |t| := by rw [abs_of_pos (by omega : 0 < t)]; nlinarith
    have h2 : |(s : ℝ)| ≤ 2 * k * |(t : ℝ)| := by exact_mod_cast h1
    nlinarith
  have mt : ∀ m < k, |((m : ℤ) * t)| ≤ X.N ∧ |(((m : ℤ) + 1) * t)| ≤ X.N := fun m hm => by
    have h2 : ((m : ℤ) + 1) * t ≤ k * t := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h3 : 0 ≤ (m : ℤ) * t := by positivity
    rw [abs_of_nonneg h3, abs_of_nonneg (by positivity)]
    constructor <;> nlinarith
  have fin : ∀ G : ℕ → X.Ω → ℝ, (∀ m < k, X.E (G m) ≤ cW * w (X.η * t) ^ 8) →
      X.E (fun ω => ∑ m ∈ range k, G m ω) ≤ cH r * w (X.η * s) ^ 8 := by
    intro G hG
    rw [X.E_sum]
    refine (sum_le_sum fun m hm => hG m (mem_range.1 hm)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have := cW_pos; have := w_pos (X.η * t)
    calc k * (cW * w (X.η * t) ^ 8) ≤ r * (cW * (4 * r ^ 2 * w (X.η * s)) ^ 8) := by gcongr
      _ = (4 * r ^ 2) ^ 8 * (r * cW) * w (X.η * s) ^ 8 := by ring
      _ ≤ _ := by unfold cH; gcongr; linarith
  rcases lt_or_ge 0 s with h1 | h1
  · rw [abs_of_pos h1] at ht2 ht3
    refine (X.E_mono fun ω hω => ?_).trans (fin (fun (m : ℕ) ω => X.bet (D (c + (m : Fin r))) t
      (X.Y (c + (m : Fin r)) (m * t) ((m + 1) * t) ω) ^ 2) fun m hm => ?_)
    · by_cases h2 : s ≤ X.H D c k ω
      · obtain ⟨m, hm, h3⟩ := pos_up (Test.phi h hω) c ht1 (X.L_pos.trans X.B_ge) (ht2.trans h2) hk
        refine (b1 ω).trans (le_trans (le_of_eq ?_) (single_le_sum (f := fun m : ℕ => X.bet (D (c + (m : Fin r))) t
          (X.Y (c + (m : Fin r)) (m * t) ((m + 1) * t) ω) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hm)))
        simp [bet, ind, h3, show ¬ t ≤ 0 by omega]
      · rw [ind_false h2, ind_false (by omega)]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sum_nonneg fun _ _ => sq_nonneg _
    · have := (h (c + (m : Fin r))).tail (c + (m : Fin r)) (mt m hm).1 (mt m hm).2
      rw [show ((m : ℤ) + 1) * t - m * t = t by ring] at this
      refine this.trans (le_of_eq ?_); push_cast; ring_nf
  · rw [abs_of_nonpos h1] at ht2 ht3
    refine (X.E_mono fun ω hω => ?_).trans (fin (fun (m : ℕ) ω => X.bet (D (c + (m : Fin r))) (-t)
      (X.Y (c + (m : Fin r)) (-(m * t)) (-((m + 1) * t)) ω) ^ 2) fun m hm => ?_)
    · by_cases h2 : s ≤ X.H D c k ω
      · rw [ind_true h2, ind_true h1]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sum_nonneg fun _ _ => sq_nonneg _
      · have h2' : X.H D c k ω < -(k * t) := by omega
        obtain ⟨m, hm, h3⟩ := pos_down (Test.phi h hω) c (by omega : 0 ≤ t) h2'
        refine (b1 ω).trans (le_trans (le_of_eq ?_) (single_le_sum (f := fun m : ℕ => X.bet (D (c + (m : Fin r))) (-t)
          (X.Y (c + (m : Fin r)) (-(m * t)) (-((m + 1) * t)) ω) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hm)))
        simp [bet, ind, h3, show 0 ≤ t by omega]
    · have := (h (c + (m : Fin r))).tail (c + (m : Fin r)) (x := -(m * t)) (y := -((m + 1) * t))
        (by rw [abs_neg]; exact (mt m hm).1) (by rw [abs_neg]; exact (mt m hm).2)
      rw [show -(((m : ℤ) + 1) * t) - -(m * t) = -t by ring] at this
      refine this.trans (le_of_eq ?_); push_cast
      rw [← w_neg (X.η * t)]; ring_nf

/-- the event `{H_{k+1} ≥ s}` in terms of the last step -/
def reach (D : Fin r → Finset (X.ι → Fin r)) (c : Fin r) (k : ℕ) (s : ℤ) (ω : X.Ω) : Prop :=
  s ≤ X.H D c k ω - X.B ∨ (s ≤ X.H D c k ω + X.L ∧ X.Y (c + (k : Fin r)) (X.H D c k ω) s ω ∈ D (c + (k : Fin r)))

instance (c : Fin r) (k : ℕ) (s : ℤ) (ω : X.Ω) : Decidable (X.reach D c k s ω) := by unfold reach; infer_instance

lemma reach_iff (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) (k : ℕ) (s : ℤ) {ω : X.Ω} (hω : X.Good ω) :
    X.reach D c k s ω ↔ s ≤ X.H D c (k + 1) ω :=
  (cut_iff (B := X.B) (L := X.L) (Test.phi h hω) (c + (k : Fin r)) (X.H D c k ω) s).symm

/-- the observation determines the positions along inner edges -/
lemma H_dep {c : Fin r} {I J : Finset ℕ} {z : ℕ → ℤ} {i l : Fin r} (ho : Obs (rows c I) (fun j => z (j - c).val) (rows c J) i l)
    {ω ω' : X.Ω} (hs : ∀ p, see (rows c I) (fun j => z (j - c).val) (rows c J) (ω p) =
      see (rows c I) (fun j => z (j - c).val) (rows c J) (ω' p)) {k : ℕ} (hk : ∀ n < k, n ∈ J ∧ n ∈ I) (hkr : k < r) :
    X.H D c k ω = X.H D c k ω' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (fun n hn => hk n (by omega)) (by omega)
    rw [H_succ, H_succ, ← e]
    congr 1
    unfold T
    congr 1; funext u
    have : X.Y (c + (k : Fin r)) (X.H D c k ω) (X.H D c k ω + u) ω = X.Y (c + (k : Fin r)) (X.H D c k ω) (X.H D c k ω + u) ω' := by
      funext p
      refine see_rd ho (hs p) ((mem_rows c I (by omega)).2 (hk k (by omega)).2) ?_ (Or.inl ((mem_rows c J (by omega)).2 (hk k (by omega)).1))
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · right; rfl
      · left
        rw [show c + (k : Fin r) - 1 = c + ((k - 1 : ℕ) : Fin r) by rw [Nat.cast_sub h0]; push_cast; ring, mem_rows c J (by omega)]
        exact (hk (k - 1) (by omega)).1
    rw [this]

lemma reach_dep {c : Fin r} {I J : Finset ℕ} {z : ℕ → ℤ} {i l : Fin r} (ho : Obs (rows c I) (fun j => z (j - c).val) (rows c J) i l)
    {ω ω' : X.Ω} (hs : ∀ p, see (rows c I) (fun j => z (j - c).val) (rows c J) (ω p) =
      see (rows c I) (fun j => z (j - c).val) (rows c J) (ω' p)) {k : ℕ} (hk : ∀ n < k, n ∈ J ∧ n ∈ I) (hkI : k ∈ I) (hkr : k < r) :
    X.reach D c k (z k) ω ↔ X.reach D c k (z k) ω' := by
  unfold reach
  rw [← H_dep ho hs hk hkr]
  have : X.Y (c + (k : Fin r)) (X.H D c k ω) (z k) ω = X.Y (c + (k : Fin r)) (X.H D c k ω) (z k) ω' := by
    funext p
    refine see_rd ho (hs p) ((mem_rows c I hkr).2 hkI) ?_ (Or.inr (by beta_reduce; rw [off_val c hkr]))
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · right; rfl
    · left
      rw [show c + (k : Fin r) - 1 = c + ((k - 1 : ℕ) : Fin r) by rw [Nat.cast_sub h0]; push_cast; ring, mem_rows c J (by omega)]
      exact (hk (k - 1) (by omega)).1
  rw [this]

lemma M_le {k : ℕ} (hk : k + 1 < r) : k * X.B + X.B ≤ X.N := by
  rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (by omega)).trans X.B_N

/-- the position `H_{k+1}` as a random start for the row `c + k + 1` -/
theorem rand_H (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k : ℕ} (hk : k + 2 < r) :
    X.Rand (rows c (range (k + 1))) (fun s j => if (j - c).val = k then s else 0) (rows c (range k)) (c + ((k + 1 : ℕ) : Fin r))
      (c + ((r - 1 : ℕ) : Fin r)) ((k + 1) * X.B) (X.H D c (k + 1)) (fun _ => 1)
      (fun s ω => ind (X.reach D c k s ω) - ind (s ≤ 0)) (cH r) := by
  have ho : ∀ s : ℤ, Obs (rows c (range (k + 1))) (fun j => (fun n => if n = k then s else 0) (j - c).val) (rows c (range k))
      (c + ((k + 1 : ℕ) : Fin r)) (c + ((r - 1 : ℕ) : Fin r)) := fun s => by
    refine obs_rows c (I := range (k + 1)) (J := range k) (z := fun n => if n = k then s else 0) (i := k + 1) (l := r - 1) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [mem_range]) <;> try omega
  refine ⟨ho, M_le (by omega), H_abs c (k + 1), fun s ω ω' hs => ?_, fun s ω hω => ?_, by linarith [cH_ge (r := r)], fun s hs => ?_⟩
  · have := reach_dep (D := D) (c := c) (I := range (k + 1)) (J := range k) (z := fun n => if n = k then s else 0) (ho s) hs (k := k) (fun n hn => ⟨mem_range.2 hn, mem_range.2 (by omega)⟩) (mem_range.2 (by omega)) (by omega)
    simp only [ite_true] at this
    beta_reduce; rw [ind_congr this]
  · rw [one_mul, ind_congr (reach_iff h c k s hω)]
  · have hN : |s| ≤ X.N := by have := M_le (X := X) (k := k + 1) (by omega); omega
    have h1 := H_tail h c (k := k + 1) (by omega) (by omega) hN
    have h2 := cH_ge (r := r); have h3 := w_pos (X.η * s)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (X.E_congr fun ω hω => by rw [ind_congr (reach_iff h c k s hω)]).trans_le (h1.trans ?_)
    calc cH r * w (X.η * s) ^ 8 ≤ cH r ^ 2 * w (X.η * s) ^ 4 := by
          exact mul_le_mul (le_self_pow₀ h2 (by norm_num)) (pow_le_pow_of_le_one h3.le (w_le_one _) (by norm_num))
            (by positivity) (by positivity)
      _ = _ := by ring

/-- the same with a second row, read with the left time `0` -/
theorem rand_H2 (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k n : ℕ} (hk : k + 1 < n) (hn : n + 1 < r) {u : ℤ} (hu : |u| ≤ X.N) :
    X.Rand (rows c (insert n (range (k + 1)))) (fun s j => if (j - c).val = k then s else if (j - c).val = n then u else 0)
      (rows c (range k)) (c + ((k + 1 : ℕ) : Fin r)) (c + ((r - 1 : ℕ) : Fin r)) ((k + 1) * X.B) (X.H D c (k + 1))
      (fun ω => X.bet (D (c + (n : Fin r))) u (X.Y (c + (n : Fin r)) 0 u ω))
      (fun s ω => X.bet (D (c + (n : Fin r))) u (X.Y (c + (n : Fin r)) 0 u ω) * (ind (X.reach D c k s ω) - ind (s ≤ 0)))
      (cW * cH r * w (X.η * u) ^ 2) := by
  have ho : ∀ s : ℤ, Obs (rows c (insert n (range (k + 1))))
      (fun j => (fun m => if m = k then s else if m = n then u else 0) (j - c).val) (rows c (range k))
      (c + ((k + 1 : ℕ) : Fin r)) (c + ((r - 1 : ℕ) : Fin r)) := fun s => by
    refine obs_rows c (I := insert n (range (k + 1))) (J := range k) (z := fun m => if m = k then s else if m = n then u else 0) (i := k + 1) (l := r - 1) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [mem_range, mem_insert]) <;> try omega
  have h2 := cH_ge (r := r); have h4 := cW_ge; have h5 := w_pos (X.η * u)
  refine ⟨ho, M_le (by omega), H_abs c (k + 1), fun s ω ω' hs => ?_, fun s ω hω => ?_, by positivity, fun s hs => ?_⟩
  · have := reach_dep (D := D) (c := c) (I := insert n (range (k + 1))) (J := range k) (z := fun m => if m = k then s else if m = n then u else 0) (ho s) hs (k := k) (fun n hn => ⟨mem_range.2 hn, mem_insert_of_mem (mem_range.2 (by omega))⟩)
      (mem_insert_of_mem (mem_range.2 (by omega))) (by omega)
    simp only [ite_true] at this
    have e : X.Y (c + (n : Fin r)) 0 u ω = X.Y (c + (n : Fin r)) 0 u ω' := by
      funext p
      refine see_rd (ho s) (hs p) ((mem_rows c _ (by omega)).2 (mem_insert_self _ _)) (Or.inr rfl) (Or.inr ?_)
      beta_reduce
      rw [off_val c (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    beta_reduce; rw [ind_congr this, e]
  · rw [ind_congr (reach_iff h c k s hω)]
  · have hN : |s| ≤ X.N := by have := M_le (X := X) (k := k + 1) (by omega); omega
    have h1 := H_tail h c (k := k + 1) (by omega) (by omega) hN
    have h3 := w_pos (X.η * s)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have t1 := (h (c + (n : Fin r))).tail (c + (n : Fin r)) (x := 0) (y := u) (by simp) hu
    simp only [sub_zero, Int.cast_zero] at t1
    set χ : X.Ω → ℝ := fun ω => X.bet (D (c + (n : Fin r))) u (X.Y (c + (n : Fin r)) 0 u ω) with hχ
    set G : X.Ω → ℝ := fun ω => ind (s ≤ X.H D c (k + 1) ω) - ind (s ≤ 0) with hG
    have a1 : ∀ ω, |G ω| ≤ 1 := fun ω => by simp only [hG]; unfold ind; split_ifs <;> norm_num
    have a2 : ∀ ω, |χ ω| ≤ 1 := fun ω => abs_bet_le _ _ _
    have a3 : X.E (fun ω => (χ ω * (ind (X.reach D c k s ω) - ind (s ≤ 0))) ^ 2) ≤ X.E fun ω => |χ ω| * |G ω| := by
      refine X.E_mono fun ω hω => ?_
      rw [ind_congr (reach_iff h c k s hω)]
      change (χ ω * G ω) ^ 2 ≤ _
      rw [← sq_abs, abs_mul]
      have := mul_le_one₀ (a2 ω) (abs_nonneg _) (a1 ω)
      nlinarith [mul_nonneg (abs_nonneg (χ ω)) (abs_nonneg (G ω))]
    refine a3.trans ((X.E_cs _ _).trans ?_)
    simp only [sq_abs]
    have b1 : √(X.E fun ω => χ ω ^ 2) ≤ cW * w (X.η * u) ^ 4 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, t1.trans ?_⟩
      calc cW * w (X.η * u) ^ 8 ≤ cW ^ 2 * w (X.η * u) ^ 8 := by gcongr; exact le_self_pow₀ h4 (by norm_num)
        _ = _ := by ring
    have b2 : √(X.E fun ω => G ω ^ 2) ≤ cH r * w (X.η * s) ^ 4 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
      calc cH r * w (X.η * s) ^ 8 ≤ cH r ^ 2 * w (X.η * s) ^ 8 := by gcongr; exact le_self_pow₀ h2 (by norm_num)
        _ = _ := by ring
    calc _ ≤ (cW * w (X.η * u) ^ 4) * (cH r * w (X.η * s) ^ 4) := by gcongr
      _ = (cW * cH r) * (w (X.η * u) ^ 4 * w (X.η * s) ^ 4) := by ring
      _ ≤ (cW * cH r) ^ 2 * (w (X.η * u) ^ 4 * w (X.η * s) ^ 4) := by
          gcongr; exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le h4 h2) (by norm_num)
      _ = _ := by ring

end World
end Packets
