module

public import OddHulls.C.Tents
public import OddHulls.C.Direct

/-! The two norms of the star bound: `β |·|` and the norm with weights `A` on odd and `B` on even multiples of `t/2`
(`contactNorm` is the case `A = 2r`, `B = N₁`). Both satisfy `Hub`: prices with mean at most `b₀` and `MA ≤ 0`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot)
variable {k : ℕ} [NeZero k]

/-! ### `|cos (d t + φ)|` on the lines -/

def wav (k : ℕ) (φ : ℝ) (d : ZMod k) : ℝ := |cos (d.val * ang k + φ)|

theorem abs_cos_int_mul_pi (x : ℝ) (q : ℤ) : |cos (x + q * π)| = |cos x| := by
  rw [cos_add_int_mul_pi, abs_mul]; simp [abs_zpow]

omit [NeZero k] in
theorem wav_int (hk : 5 ≤ k) (φ : ℝ) (a : ℤ) : wav k φ (a : ZMod k) = |cos (a * ang k + φ)| := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (((a : ZMod k).val : ℕ) : ℤ) = a % k := ZMod.val_intCast a
  have h2 : (a : ℝ) = ((a : ZMod k).val : ℝ) + (a / k : ℤ) * k := by
    have h4 := Int.emod_add_mul_ediv a k
    rw [← h1] at h4
    have h5 : (((a : ZMod k).val : ℕ) : ℝ) + (k : ℝ) * ((a / k : ℤ) : ℝ) = a := by exact_mod_cast h4
    linarith
  rw [wav, h2, show (((a : ZMod k).val : ℝ) + (a / k : ℤ) * k) * ang k + φ =
    ((a : ZMod k).val * ang k + φ) + (a / k : ℤ) * π by rw [← mul_ang hk]; ring, abs_cos_int_mul_pi]

omit [NeZero k] in
theorem wav_mop (hk : 5 ≤ k) (φ : ℝ) (i : ZMod k) : mop (wav k φ) i ≤ 0 := by
  have : NeZero k := ⟨by omega⟩
  have hc : 0 ≤ cos (ang k) := cos_nonneg_of_mem_Icc
    ⟨by linarith [ang_pos hk, pi_pos], by linarith [ang_le hk, pi_pos]⟩
  have hi : i = ((i.val : ℤ) : ZMod k) := by simp
  have e1 := wav_int hk φ (i.val + 1); have e2 := wav_int hk φ (i.val - 1); have e3 := wav_int hk φ i.val
  push_cast at e1 e2 e3
  rw [ZMod.natCast_zmod_val] at e1 e2 e3
  rw [mop, e1, e2, e3]
  set x := (i.val : ℝ) * ang k + φ
  have a1 : ((i.val : ℝ) + 1) * ang k + φ = x + ang k := by simp only [x]; ring
  have a2 : ((i.val : ℝ) - 1) * ang k + φ = x - ang k := by simp only [x]; ring
  have h := abs_add_le (cos (x + ang k)) (cos (x - ang k))
  rw [show cos (x + ang k) + cos (x - ang k) = 2 * cos (ang k) * cos x by rw [cos_add, cos_sub]; ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * cos (ang k))] at h
  rw [a1, a2]; linarith

/-- The sum over the lines, if some line has angle `-π/2 + u`. -/
theorem wav_sum (hk : 5 ≤ k) {φ u : ℝ} {n : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ ang k) (hφ : φ + n * ang k = -(π / 2) + u) :
    ∑ i, wav k φ i = cos (u - ang k / 2) / si k := by
  have hs := si_pos hk
  have h2 : ∑ i, wav k φ i = ∑ j ∈ range k, cos (-(π / 2) + u + j * ang k) := by
    rw [← Equiv.sum_comp (Equiv.addRight ((n : ℤ) : ZMod k))]
    refine sum_nbij' ZMod.val (fun j => (j : ZMod k)) (fun i _ => mem_range.2 (ZMod.val_lt i)) (by simp) (by simp)
      (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj)) fun i _ => ?_
    have := wav_int hk φ (i.val + n)
    push_cast at this; rw [ZMod.natCast_zmod_val] at this
    rw [Equiv.coe_addRight, this, show ((i.val : ℝ) + n) * ang k + φ = -(π / 2) + u + i.val * ang k by linarith]
    refine abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by have := ang_pos hk; have : 0 ≤ (i.val : ℝ) * ang k := by positivity
                                                    linarith, ?_⟩)
    have : ((i.val : ℝ) + 1) * ang k ≤ π := by
      rw [← mul_ang hk]; refine mul_le_mul_of_nonneg_right ?_ (ang_pos hk).le
      exact_mod_cast ZMod.val_lt i
    linarith
  have h3 : ∀ m : ℕ, 2 * si k * ∑ j ∈ range m, cos (-(π / 2) + u + j * ang k) =
      sin (-(π / 2) + u + (m - 1 / 2) * ang k) - sin (-(π / 2) + u - ang k / 2) := fun m => by
    induction m with
    | zero => simp; ring_nf
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      have a := sin_add (-(π / 2) + u + m * ang k) (ang k / 2)
      have b := sin_sub (-(π / 2) + u + m * ang k) (ang k / 2)
      rw [show -(π / 2) + u + ((m + 1 : ℕ) - 1 / 2) * ang k = -(π / 2) + u + m * ang k + ang k / 2 by push_cast; ring,
        show -(π / 2) + u + ((m : ℝ) - 1 / 2) * ang k = -(π / 2) + u + m * ang k - ang k / 2 by ring, a, b, si]
      ring
  have h4 := h3 k
  rw [show -(π / 2) + u + ((k : ℝ) - 1 / 2) * ang k = (u - ang k / 2) + π / 2 by
      rw [sub_mul, mul_ang hk]; ring, sin_add_pi_div_two,
    show -(π / 2) + u - ang k / 2 = (u - ang k / 2) - π / 2 by ring, sin_sub_pi_div_two] at h4
  rw [h2, eq_div_iff hs.ne']; linarith

theorem wav_sum_le (hk : 5 ≤ k) (φ : ℝ) : ∑ i, wav k φ i ≤ 1 / si k := by
  have ht := ang_pos hk
  have h1 := Int.floor_le ((φ + π / 2) / ang k); have h2 := Int.lt_floor_add_one ((φ + π / 2) / ang k)
  rw [le_div_iff₀ ht] at h1; rw [div_lt_iff₀ ht] at h2
  rw [wav_sum hk (φ := φ) (n := -⌊(φ + π / 2) / ang k⌋) (u := φ + π / 2 - ⌊(φ + π / 2) / ang k⌋ * ang k)
    (by linarith) (by linarith) (by push_cast; ring)]
  exact div_le_div_of_nonneg_right (cos_le_one _) (si_pos hk).le

/-- At half-integer distance from the lines the sum is smaller. -/
theorem wav_sum_half (hk : 5 ≤ k) (ho : Odd k) {y : ℤ} (hy : Odd y) : ∑ i, wav k (-(y * (ang k / 2))) i = co k / si k := by
  obtain ⟨p, hp⟩ := ho; obtain ⟨q, hq⟩ := hy
  rw [wav_sum hk (n := q - p) le_rfl (ang_pos hk).le, zero_sub, cos_neg, co]
  have h := mul_ang hk
  have hp' : (k : ℝ) = 2 * p + 1 := by exact_mod_cast hp
  have hq' : (y : ℝ) = 2 * q + 1 := by exact_mod_cast hq
  rw [hp'] at h; rw [hq']; push_cast; linear_combination (-1 / 2) * h

/-! ### Hub prices -/

structure Hub (k : ℕ) [NeZero k] (κ : ℝ) (N : Point → ℝ) (ν b₀ : ℝ) : Prop where
  gauge : Gauge N
  ray : ∀ j : ℤ, N (ray k κ j) = ν
  hub : ∀ W z : Fin k → ℝ, (∀ l, |z l| ≤ W l) → ∃ A : ZMod k → ℝ, (∀ i, 0 ≤ A i) ∧ (∀ i, mop A i ≤ 0) ∧
    ∑ i, A i ≤ k * b₀ ∧ N (∑ l, z l • OddHulls.ray k κ l.val) ≤ ∑ l, A (res k l) * W l

omit [NeZero k] in
theorem dot_ray (κ : ℝ) (l : ℤ) (θ : ℝ) : dot (ray k κ l) (unit θ) = cos (l * ang k + (κ * ang k - θ)) := by
  rw [show (l : ℝ) * ang k + (κ * ang k - θ) = (l + κ) * ang k - θ by ring, cos_sub]
  simp [dot, ray, unit]

theorem dot_sum {ι : Type} (S : Finset ι) (z : ι → ℝ) (x : ι → Point) (v : Point) :
    dot (∑ l ∈ S, z l • x l) v = ∑ l ∈ S, z l * dot (x l) v := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_hub (hk : 5 ≤ k) (κ θ : ℝ) {W z : Fin k → ℝ} (h : ∀ l, |z l| ≤ W l) :
    dot (∑ l, z l • ray k κ l.val) (unit θ) ≤ ∑ l, wav k (κ * ang k - θ) (res k l) * W l := by
  rw [dot_sum]
  refine sum_le_sum fun l _ => ?_
  have : wav k (κ * ang k - θ) (res k l) = |cos (((l.val : ℤ) : ℝ) * ang k + (κ * ang k - θ))| := by
    rw [← wav_int hk]; simp [res]
  rw [dot_ray, this, mul_comm]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h l) (abs_nonneg _)

omit [NeZero k] in
theorem mop_smul (c : ℝ) (y : ZMod k → ℝ) (i : ZMod k) : mop (fun p => c * y p) i = c * mop y i := by simp only [mop]; ring

theorem len_unit (θ : ℝ) : len (unit θ) = 1 := by simp [len, unit]

theorem len_polar (z : Point) : ∃ θ : ℝ, len z = dot z (unit θ) := by
  obtain ⟨ρ, θ, hρ, rfl⟩ := polar z
  refine ⟨θ, ?_⟩
  rw [len_smul, len_unit, abs_of_nonneg hρ]
  simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (-ρ) * cos_sq_add_sin_sq θ

theorem dot_le_len (z : Point) (θ : ℝ) : dot z (unit θ) ≤ len z := by
  obtain ⟨ρ, φ, hρ, rfl⟩ := polar z
  rw [len_smul, len_unit, abs_of_nonneg hρ]
  have : dot (ρ • unit φ) (unit θ) = ρ * cos (φ - θ) := by
    rw [cos_sub]; simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this]; exact mul_le_mul_of_nonneg_left (cos_le_one _) hρ

theorem hub_len (hk : 5 ≤ k) (κ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : Hub k κ (fun z => β * len z) β (β / (k * si k)) where
  gauge := gauge_len hβ
  ray j := by simp [ray, len_unit]
  hub W z h := by
    have hs := si_pos hk
    have hk0 : (k : ℝ) ≠ 0 := by have := NeZero.ne k; positivity
    obtain ⟨θ, hθ⟩ := len_polar (∑ l, z l • ray k κ l.val)
    refine ⟨fun p => β * wav k (κ * ang k - θ) p, fun i => mul_nonneg hβ (abs_nonneg _), fun i => ?_, ?_, ?_⟩
    · rw [mop_smul]; exact mul_nonpos_of_nonneg_of_nonpos hβ (wav_mop hk _ i)
    · rw [← mul_sum]
      calc _ ≤ β * (1 / si k) := mul_le_mul_of_nonneg_left (wav_sum_le hk _) hβ
        _ = _ := by field_simp
    · dsimp only
      rw [hθ]; simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (dot_hub hk κ θ h) hβ

/-! ### Weighted norms -/

def wnorm (k : ℕ) (A B : ℝ) (z : Point) : ℝ :=
  ⨆ j : Fin (4 * k), (if j.val % 2 = 1 then A else B) * dot z (unit (j.val * (ang k / 2)))

theorem contactNorm_eq (k : ℕ) : contactNorm k = wnorm k (2 * Chains.rad k) (contactOne k) := rfl

section
omit [NeZero k]
variable {A B : ℝ}

def wt (A B : ℝ) (y : ℤ) : ℝ := if y % 2 = 1 then A else B

theorem wt_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (y : ℤ) : 0 ≤ wt A B y := by unfold wt; split_ifs <;> assumption

theorem wnorm_le (hk : 5 ≤ k) {z : Point} {C : ℝ} (h : ∀ y : ℤ, wt A B y * dot z (unit (y * (ang k / 2))) ≤ C) :
    wnorm k A B z ≤ C := by
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  refine ciSup_le fun j => ?_
  have h1 := h j.val
  rw [wt] at h1
  simpa only [Int.cast_natCast, show ((j.val : ℤ) % 2 = 1) ↔ j.val % 2 = 1 by omega] using h1

theorem le_wnorm (hk : 5 ≤ k) (z : Point) (y : ℤ) : wt A B y * dot z (unit (y * (ang k / 2))) ≤ wnorm k A B z := by
  have h0 := Int.emod_nonneg y (show ((4 * k : ℕ) : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos y (show 0 < ((4 * k : ℕ) : ℤ) by omega)
  have h2 := Int.emod_add_mul_ediv y (4 * k : ℕ)
  let j : Fin (4 * k) := ⟨(y % (4 * k : ℕ)).toNat, by omega⟩
  have hj : ((j.val : ℕ) : ℤ) = y % (4 * k : ℕ) := by simp only [j]; omega
  have h3 : (y : ℝ) * (ang k / 2) = j.val * (ang k / 2) + (y / (4 * k : ℕ) : ℤ) * (2 * π) := by
    have : (y : ℝ) = (j.val : ℝ) + (4 * k : ℝ) * (y / (4 * k : ℕ) : ℤ) := by
      have := h2.symm; rw [← hj] at this; exact_mod_cast this
    rw [this, ← mul_ang hk]; ring
  have h4 : unit (y * (ang k / 2)) = unit (j.val * (ang k / 2)) := by
    rw [h3]; simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have h5 : wt A B y = if j.val % 2 = 1 then A else B := by
    unfold wt
    have : (y % 2 = 1) ↔ j.val % 2 = 1 := by
      have : (y % (4 * k : ℕ)) % 2 = y % 2 := Int.emod_emod_of_dvd y ⟨(2 * k : ℕ), by push_cast; ring⟩
      omega
    simp only [this]
  rw [h4, h5]
  exact le_ciSup (f := fun j : Fin (4 * k) => (if j.val % 2 = 1 then A else B) * dot z (unit (j.val * (ang k / 2))))
    (Set.finite_range _).bddAbove j

theorem wnorm_exists (hk : 5 ≤ k) (z : Point) : ∃ y : ℤ, wnorm k A B z = wt A B y * dot z (unit (y * (ang k / 2))) := by
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin (4 * k) => (if j.val % 2 = 1 then A else B) * dot z (unit (j.val * (ang k / 2))))
  refine ⟨j.val, ?_⟩
  rw [wnorm, ← hj, wt]
  simp only [Int.cast_natCast, show ((j.val : ℤ) % 2 = 1) ↔ j.val % 2 = 1 by omega]

theorem dot_add_left (x y v : Point) : dot (x + y) v = dot x v + dot y v := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring
theorem dot_smul_left (z : ℝ) (x v : Point) : dot (z • x) v = z * dot x v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem gauge_wnorm (hk : 5 ≤ k) : Gauge (wnorm k A B) := by
  have neg : ∀ x, wnorm k A B (-x) ≤ wnorm k A B x := fun x => wnorm_le hk fun y => by
    refine le_trans (le_of_eq ?_) (le_wnorm hk x (y + 2 * k))
    have h1 : unit (((y + 2 * k : ℤ) : ℝ) * (ang k / 2)) = -unit (y * (ang k / 2)) := by
      have : ((y + 2 * k : ℤ) : ℝ) * (ang k / 2) = y * (ang k / 2) + π := by rw [← mul_ang hk]; push_cast; ring
      rw [this]; simp only [unit, cos_add_pi, sin_add_pi, Prod.neg_mk]
    have h2 : wt A B (y + 2 * k) = wt A B y := by unfold wt; rw [show (y + 2 * k) % 2 = y % 2 by omega]
    rw [h1, h2]; simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
  have pos : ∀ (z : ℝ) x, 0 ≤ z → wnorm k A B (z • x) ≤ z * wnorm k A B x := fun z x hz => wnorm_le hk fun y => by
    rw [dot_smul_left, mul_left_comm]; exact mul_le_mul_of_nonneg_left (le_wnorm hk x y) hz
  refine ⟨fun x y => wnorm_le hk fun j => ?_, fun z x => ?_⟩
  · rw [dot_add_left, mul_add]; exact add_le_add (le_wnorm hk x j) (le_wnorm hk y j)
  · have abs : ∀ (z : ℝ) x, wnorm k A B (z • x) ≤ |z| * wnorm k A B x := fun z x => by
      rcases abs_cases z with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h]; exact pos z x h'
      · rw [h, show z • x = -(-z • x) by simp]; exact (neg _).trans (pos _ _ (by linarith))
    refine le_antisymm (abs z x) ?_
    by_cases hz : z = 0
    · subst hz; rw [zero_smul, abs_zero, zero_mul]; simpa [dot] using le_wnorm (A := A) (B := B) hk (0 : Point) 0
    · have := abs z⁻¹ (z • x)
      rw [smul_smul, inv_mul_cancel₀ hz, one_smul, abs_inv, ← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 hz)] at this
      linarith

theorem wnorm_le_len (hk : 5 ≤ k) (hB : 0 ≤ B) (hBA : B ≤ A) (z : Point) : wnorm k A B z ≤ A * len z :=
  wnorm_le hk fun y => by
    have h1 := dot_le_len z (y * (ang k / 2))
    have h2 : 0 ≤ len z := sqrt_nonneg _
    unfold wt; split_ifs
    · exact mul_le_mul_of_nonneg_left h1 (hB.trans hBA)
    · exact (mul_le_mul_of_nonneg_left h1 hB).trans (mul_le_mul_of_nonneg_right hBA h2)

/-- An odd multiple of `t/2` is at distance at least `t/2` from every multiple of `π`. -/
theorem cos_odd_le (hk : 5 ≤ k) {y : ℤ} (hy : Odd y) : cos (y * (ang k / 2)) ≤ co k := by
  rw [co, ← cos_abs (y * (ang k / 2))]
  have hs : 0 < si k := si_pos hk
  -- `cos θ ≤ cos (t/2)` from `sin ((θ+t/2)/2) sin ((θ-t/2)/2) ≥ 0`, both factors being consecutive multiples of `t/2`
  rw [cos_abs, ← sub_nonneg, cos_sub_cos]
  obtain ⟨p, hp⟩ := hy
  have hy' : (y : ℝ) = 2 * p + 1 := by exact_mod_cast hp
  have e1 : (ang k / 2 + y * (ang k / 2)) / 2 = ((p + 1 : ℤ) : ℝ) * (ang k / 2) := by rw [hy']; push_cast; ring
  have e2 : (ang k / 2 - y * (ang k / 2)) / 2 = -((p : ℝ) * (ang k / 2)) := by rw [hy']; ring
  rw [e1, e2, sin_neg]
  have key : 0 ≤ sin (((p + 1 : ℤ) : ℝ) * (ang k / 2)) * sin ((p : ℝ) * (ang k / 2)) := by
    have h0 := Int.emod_nonneg p (show ((2 * k : ℕ) : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos p (show 0 < ((2 * k : ℕ) : ℤ) by omega)
    have h2 := Int.emod_add_mul_ediv p (2 * k : ℕ)
    set r := p % (2 * k : ℕ); set n := p / (2 * k : ℕ)
    have hp' : (p : ℝ) = r + 2 * k * n := by exact_mod_cast h2.symm
    have a1 : (p : ℝ) * (ang k / 2) = r * (ang k / 2) + n * π := by rw [hp', ← mul_ang hk]; ring
    have a2 : ((p + 1 : ℤ) : ℝ) * (ang k / 2) = (r + 1) * (ang k / 2) + n * π := by push_cast; rw [hp', ← mul_ang hk]; ring
    rw [a1, a2, sin_add_int_mul_pi, sin_add_int_mul_pi]
    have ht := ang_pos hk
    have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    have hr1 : (r : ℝ) + 1 ≤ 2 * k := by exact_mod_cast h1
    have b1 : 0 ≤ sin (r * (ang k / 2)) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [← mul_ang hk]; nlinarith)
    have b2 : 0 ≤ sin ((r + 1) * (ang k / 2)) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [← mul_ang hk]; nlinarith)
    have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
    calc 0 ≤ sin ((r + 1) * (ang k / 2)) * sin (r * (ang k / 2)) := mul_nonneg b2 b1
      _ = ((-1 : ℝ) ^ n * (-1) ^ n) * (sin ((r + 1) * (ang k / 2)) * sin (r * (ang k / 2))) := by rw [this, one_mul]
      _ = _ := by ring
  linarith

theorem wnorm_ray (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) (j : ℤ) : wnorm k A B (ray k 0 j) = B := by
  have e : ∀ y : ℤ, dot (ray k 0 j) (unit (y * (ang k / 2))) = cos ((2 * j - y : ℤ) * (ang k / 2)) := fun y => by
    rw [dot_ray]; congr 1; push_cast; ring
  refine le_antisymm (wnorm_le hk fun y => ?_) ?_
  · rw [e]; unfold wt; split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (cos_odd_le hk (by rw [Int.odd_iff]; omega)) hA).trans hAB
    · exact mul_le_of_le_one_right hB (cos_le_one _)
  · have h := le_wnorm (A := A) (B := B) hk (ray k 0 j) (2 * j)
    rw [e, wt, ite_eq_right (by omega), sub_self] at h; simpa using h
end

theorem hub_wnorm (hk : 5 ≤ k) (ho : Odd k) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) :
    Hub k 0 (wnorm k A B) B (B / (k * si k)) where
  gauge := gauge_wnorm hk
  ray := wnorm_ray hk hA hB hAB
  hub W z h := by
    have hs := si_pos hk
    have hk0 : (k : ℝ) ≠ 0 := by have := NeZero.ne k; positivity
    obtain ⟨y, hy⟩ := wnorm_exists (A := A) (B := B) hk (∑ l, z l • ray k 0 l.val)
    have hw := wt_nonneg hA hB y
    refine ⟨fun p => wt A B y * wav k (0 * ang k - y * (ang k / 2)) p, fun i => mul_nonneg hw (abs_nonneg _),
      fun i => ?_, ?_, ?_⟩
    · rw [mop_smul]; exact mul_nonpos_of_nonneg_of_nonpos hw (wav_mop hk _ i)
    · rw [← mul_sum, show k * (B / (k * si k)) = B / si k by field_simp]
      unfold wt; split_ifs with h
      · rw [zero_mul, zero_sub, wav_sum_half hk ho (by rwa [Int.odd_iff]), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAB hs.le
      · exact (mul_le_mul_of_nonneg_left (wav_sum_le hk _) hB).trans (le_of_eq (by ring))
    · rw [hy]; simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (dot_hub hk 0 _ h) hw

end OddHulls.C
