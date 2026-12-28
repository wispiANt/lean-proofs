module

public import FixedProof.Compose.Hyb
public import FixedProof.Compose.Reas

@[expose] public section

/-! One layer of a row with a fixed start: the scores of the other rows are replaced by normal variables, and the score of the row by its central value. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N N' r : ℕ}

/-- the average over both orders -/
noncomputable def Av (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : ℝ := avg N 0 fun π => avg N' 0 fun π' => f π π'
/-- the L⁴ norm -/
noncomputable def m4 (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : ℝ := √√(Av fun π π' => f π π' ^ 4)

theorem Av_add (f g : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : Av (fun π π' => f π π' + g π π') = Av f + Av g := by unfold Av; simp only [avg_add]
theorem Av_nonneg {f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ} (h : ∀ π π', 0 ≤ f π π') : 0 ≤ Av f := avg_nonneg fun _ _ => avg_nonneg fun _ _ => h _ _
theorem Av_mono {f g : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ} (h : ∀ π π', f π π' ≤ g π π') : Av f ≤ Av g := avg_mono fun _ _ => avg_mono fun _ _ => h _ _
theorem Av_mul (c : ℝ) (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : Av (fun π π' => c * f π π') = c * Av f := by unfold Av; simp only [avg_mul]
theorem Av_abs (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : |Av f| ≤ Av fun π π' => |f π π'| := (abs_avg_le _).trans (avg_mono fun _ _ => abs_avg_le _)
theorem Av_comm (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : Av f = Av fun π' π => f π π' := avg_comm' _
theorem m4_nonneg (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : 0 ≤ m4 f := Real.sqrt_nonneg _
theorem m4_comm (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : m4 f = m4 fun π' π => f π π' := by unfold m4; rw [Av_comm]

theorem avg_n4 (f : Equiv.Perm (Fin N) → ℝ) (hf : ∀ π, 0 ≤ f π) : avg N 0 (fun π => √√(f π)) ≤ √√(avg N 0 f) := by
  have := avg_two (fun _ => (1 : ℝ)) f (fun _ => zero_le_one) hf
  simpa using this

theorem Av_sq (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : √(Av fun π π' => f π π' ^ 2) ≤ m4 f := by
  refine Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ?_)
  unfold Av
  refine (avg_sq_le _).trans (avg_mono fun π _ => (avg_sq_le _).trans_eq ?_)
  congr 1; funext π'; ring

theorem Av_one (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ℝ) : (Av fun π π' => |f π π'|) ≤ m4 f := by
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (Av_sq f)
  unfold Av
  refine (avg_sq_le _).trans (avg_mono fun π _ => (avg_sq_le _).trans_eq ?_)
  simp only [sq_abs]

/-- the labels of both sides, for sizes, moments and bounds -/
structure Lab (d : Fin N → ℝ) (d' : Fin N' → ℝ) (A s Q R : ℝ) : Prop where
  R0 : 0 < R
  hN : R ^ 2 ≤ N
  hN' : R ^ 2 ≤ N'
  A0 : 0 ≤ A
  s0 : 0 ≤ s
  c : ∑ x, d x = 0
  c' : ∑ x, d' x = 0
  b : ∀ x, |d x| ≤ A / R
  b' : ∀ x, |d' x| ≤ A / R
  m : Mom d s
  m' : Mom d' s
  q : ∑ x, d x ^ 2 + ∑ x, d' x ^ 2 = Q
  q1 : Q ≤ A ^ 2

variable {d : Fin N → ℝ} {d' : Fin N' → ℝ} {A s Q R : ℝ}

theorem Lab.Q0 (L : Lab d d' A s Q R) : 0 ≤ Q := by rw [← L.q]; exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- a bound `A / R` as a bound with `√N` -/
theorem resc {n : ℕ} {R A x : ℝ} (R0 : 0 < R) (hn : R ^ 2 ≤ n) (h : |x| ≤ A / R) : |x| ≤ (A * √n / R) / √n := by
  have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  refine h.trans_eq ?_; field_simp

theorem resc_sq {n : ℕ} {R A : ℝ} (R0 : 0 < R) (hn : R ^ 2 ≤ n) (A0 : 0 ≤ A) : (1 + A * √n / R) ^ 2 * (1 / n) ≤ (1 + A) ^ 2 * (1 / R ^ 2) := by
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h1 : 1 ≤ √(n : ℝ) / R := by rw [one_le_div R0]; exact Real.le_sqrt_of_sq_le hn
  have h2 : 1 + A * √n / R ≤ (1 + A) * (√n / R) := by rw [mul_div_assoc]; linarith
  calc _ ≤ ((1 + A) * (√n / R)) ^ 2 * (1 / n) := by gcongr
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt n0.le]; field_simp

section
variable {ι : Type*} [Fintype ι] {κ κ₁ : Fin N → ι → ℝ} {κ' κ₁' : Fin N' → ι → ℝ} {H : (ι → ℝ) → ℝ} {C p : ℝ} {D : Finset (Fin N)} {D' : Finset (Fin N')}

/-- positions of both sides are given to other rows -/
theorem reas2 (L : Lab d d' A s Q R) (hp : 0 < p) (hp1 : p ≤ 1) (hκ : ∀ q, ‖κ q‖ ≤ 1) (hκ₁ : ∀ q, ‖κ₁ q‖ ≤ 1) (hκ' : ∀ q, ‖κ' q‖ ≤ 1) (hκ₁' : ∀ q, ‖κ₁' q‖ ≤ 1)
    (hH : Bw 3 H C) (h1 : p * N ≤ D.card) (h2 : p * N ≤ Dᶜ.card) (h1' : p * N' ≤ D'.card) (h2' : p * N' ≤ D'ᶜ.card) {W : Finset (Fin N)} {W' : Finset (Fin N')}
    (hW : ∀ q ∉ W, κ q = κ₁ q) (hW' : ∀ q ∉ W', κ' q = κ₁' q) {n : ℝ} (cW : (W.card : ℝ) ≤ n) (cW' : (W'.card : ℝ) ≤ n) (V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    |Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ₁ κ₁' π π') - H (x2 d d' κ κ' π π'))| ≤
      n * (60 * (1 + A) ^ 2 * (1 + s) * C * (2 / (p * R ^ 2))) * m4 fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') := by
  have C0 := hH.C0
  have A0 := L.A0; have s0 := L.s0
  set k := 60 * (1 + A) ^ 2 * (1 + s) * C with hk
  have k0 : 0 ≤ k := by positivity
  have R0 := L.R0
  have N0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) L.hN
  have N0' : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) L.hN'
  have big : ∀ {q : ℕ}, R ^ 2 ≤ q → 60 * (1 + A * √q / R) ^ 2 * (1 + s) * C * (1 / (p * q)) ≤ k * (1 / (p * R ^ 2)) := fun {q} hq => by
    calc _ = 60 * (1 + s) * C / p * ((1 + A * √q / R) ^ 2 * (1 / q)) := by field_simp
      _ ≤ 60 * (1 + s) * C / p * ((1 + A) ^ 2 * (1 / R ^ 2)) := mul_le_mul_of_nonneg_left (resc_sq R0 hq A0) (by positivity)
      _ = _ := by rw [hk]; field_simp
  have s1 : |Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ₁ κ₁' π π') - H (x2 d d' κ κ₁' π π'))| ≤ n * (k * (1 / (p * R ^ 2))) * m4 fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') := by
    rw [Av_comm, m4_comm]
    refine (abs_avg_le _).trans ((avg_mono (g := fun π' => n * (k * (1 / (p * R ^ 2))) * n4 fun π : Equiv.Perm (Fin N) => V (π • D) (π' • D')) fun π' _ => ?_).trans ?_)
    · refine (reas s0 (by positivity) L.m (fun x => resc R0 L.hN (L.b x)) (by exact_mod_cast N0) hp hp1 hκ₁ hH h1 h2 (xs 0 d' κ₁' π') W κ hκ hW (ψ := fun Z => V Z (π' • D'))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul cW (big L.hN) (by positivity) (le_trans (by positivity) cW)) (n4_nonneg _)
    · rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (avg_n4 _ fun _ => avg_nonneg fun _ _ => by positivity) (mul_nonneg (le_trans (by positivity) cW) (by positivity))
  have s2 : |Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ κ₁' π π') - H (x2 d d' κ κ' π π'))| ≤ n * (k * (1 / (p * R ^ 2))) * m4 fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') := by
    simp only [x2_comm]
    refine (abs_avg_le _).trans ((avg_mono (g := fun π => n * (k * (1 / (p * R ^ 2))) * n4 fun π' : Equiv.Perm (Fin N') => V (π • D) (π' • D')) fun π _ => ?_).trans ?_)
    · refine (reas s0 (by positivity) L.m' (fun x => resc R0 L.hN' (L.b' x)) (by exact_mod_cast N0') hp hp1 hκ₁' hH h1' h2' (xs 0 d κ π) W' κ' hκ' hW' (ψ := fun Z => V (π • D) Z)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul cW' (big L.hN') (by positivity) (le_trans (by positivity) cW)) (n4_nonneg _)
    · rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (avg_n4 _ fun _ => avg_nonneg fun _ _ => by positivity) (mul_nonneg (le_trans (by positivity) cW) (by positivity))
  have e : (Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ₁ κ₁' π π') - H (x2 d d' κ κ' π π'))) =
      (Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ₁ κ₁' π π') - H (x2 d d' κ κ₁' π π'))) +
        Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' κ κ₁' π π') - H (x2 d d' κ κ' π π')) := by
    rw [← Av_add]; congr 1; funext π π'; ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add s1 s2).trans_eq (by ring))
end

/-! ## The order of the rows -/

/-- the row `i` first -/
def wo (i : Fin r) (hr : 0 < r) (j : ℕ) : Fin r → ℝ := if h : j < r then ev (Equiv.swap i ⟨0, hr⟩ ⟨j, h⟩) else 0

theorem wo_dir (_ : 3 ≤ r) (i : Fin r) (hr : 0 < r) {k : ℕ} (hk : k + 1 < r) : ‖dirr (wo i hr) r k‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  set y := Equiv.swap i ⟨0, hr⟩ x with hy
  have e : ∀ j, wo i hr j x = if j = y.val then 1 else 0 := fun j => by
    unfold wo; split
    · rename_i h
      unfold ev; rw [Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [hy, ← Equiv.swap_apply_eq_iff, eq_comm, Fin.ext_iff]
    · rename_i h
      rw [ite_eq_right (by have := y.2; omega)]; rfl
  have t1 : (1 : ℝ) ≤ (r : ℝ) - k - 1 := by have : (k : ℝ) + 2 ≤ r := by exact_mod_cast hk
                                            linarith
  have t2 : 1 / ((r : ℝ) - k - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact t1
  have t0 : 0 ≤ 1 / ((r : ℝ) - k - 1) := by positivity
  unfold dirr
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [e]
  rw [sum_ite_eq' (Ico (k + 1) r) y.val fun _ => (1 : ℝ)]
  by_cases h : k = y.val
  · rw [ite_eq_left h, ite_eq_right (by rw [mem_Ico]; omega)]; simp
  · rw [ite_eq_right h]; split
    · rw [mul_one, zero_sub, norm_neg, Real.norm_of_nonneg t0]; exact t2
    · simp

/-- the place of each position when `D` is the first row -/
def lb (i : Fin r) (hr : 0 < r) (ρ : Fin N → Fin r) (D : Finset (Fin N)) (q : Fin N) : ℕ :=
  if q ∈ D then 0 else if ρ q = i then 1 else (Equiv.swap i ⟨0, hr⟩ (ρ q)).val

theorem lb_lt (_ : 3 ≤ r) (i : Fin r) (hr : 0 < r) (ρ : Fin N → Fin r) (D : Finset (Fin N)) (q : Fin N) : lb i hr ρ D q < r := by
  unfold lb; split; · omega
  split; · omega
  exact Fin.is_lt _

theorem sw_zero (i : Fin r) (hr : 0 < r) (j : Fin r) : (Equiv.swap i ⟨0, hr⟩ j).val = 0 ↔ j = i := by
  constructor
  · intro h
    have : Equiv.swap i ⟨0, hr⟩ j = ⟨0, hr⟩ := Fin.ext h
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at this; exact this
  · rintro rfl; rw [Equiv.swap_apply_left]

theorem Ak_zero (i : Fin r) (hr : 0 < r) (ρ : Fin N → Fin r) (D : Finset (Fin N)) : Ak (lb i hr ρ D) 0 = D := by
  ext q; unfold Ak lb; rw [mem_filter]
  constructor
  · rintro ⟨_, h⟩
    by_contra h1
    rw [ite_eq_right h1] at h
    split at h
    · omega
    · rename_i h2; exact h2 ((sw_zero i hr _).mp h)
  · intro h; rw [ite_eq_left h]; exact ⟨mem_univ _, rfl⟩

theorem lb_dir (i : Fin r) (hr : 0 < r) (ρ : Fin N → Fin r) (D : Finset (Fin N)) {q : Fin N} (hq : q ∈ D ↔ ρ q = i) :
    wo i hr (lb i hr ρ D q) = ev (ρ q) := by
  unfold lb
  by_cases h : q ∈ D
  · rw [ite_eq_left h]; unfold wo; rw [dite_eq_left hr, Equiv.swap_apply_right, hq.mp h]
  · rw [ite_eq_right h, ite_eq_right (mt hq.mpr h)]; unfold wo
    rw [dite_eq_left (Fin.is_lt _), Fin.eta, Equiv.swap_apply_self]

/-- the sizes -/
theorem lb_card (i : Fin r) (hr : 0 < r) (ρ : Fin N → Fin r) (D : Finset (Fin N)) {W : Finset (Fin N)} (hW : ∀ q ∉ W, (q ∈ D ↔ ρ q = i))
    {e₀ : ℝ} (hρ : ∀ j, |((univ.filter fun q => ρ q = j).card : ℝ) - N / r| ≤ e₀) {k : ℕ} (hk : k < r) :
    |((Ak (lb i hr ρ D) k).card : ℝ) - N / r| ≤ e₀ + W.card := by
  classical
  set F := univ.filter fun q => ρ q = Equiv.swap i ⟨0, hr⟩ ⟨k, hk⟩ with hF
  have hd : ∀ q ∉ W, (q ∈ Ak (lb i hr ρ D) k ↔ q ∈ F) := fun q hq => by
    have h1 := hW q hq
    rw [hF, mem_filter]; unfold Ak; rw [mem_filter]
    simp only [mem_univ, true_and]
    rw [eq_comm (a := ρ q), Equiv.swap_apply_eq_iff, Fin.ext_iff]
    unfold lb
    by_cases h : q ∈ D
    · rw [ite_eq_left h, h1.mp h, Equiv.swap_apply_left]; exact eq_comm
    · rw [ite_eq_right h, ite_eq_right (mt h1.mpr h)]; exact eq_comm
  have c1 : (Ak (lb i hr ρ D) k).card ≤ F.card + W.card := by
    refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
    rw [mem_union]; by_cases h : q ∈ W
    · exact Or.inr h
    · exact Or.inl ((hd q h).mp hq)
  have c2 : F.card ≤ (Ak (lb i hr ρ D) k).card + W.card := by
    refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
    rw [mem_union]; by_cases h : q ∈ W
    · exact Or.inr h
    · exact Or.inl ((hd q h).mpr hq)
  have c1' : ((Ak (lb i hr ρ D) k).card : ℝ) ≤ F.card + W.card := by exact_mod_cast c1
  have c2' : (F.card : ℝ) ≤ (Ak (lb i hr ρ D) k).card + W.card := by exact_mod_cast c2
  have := abs_le.mp (hρ (Equiv.swap i ⟨0, hr⟩ ⟨k, hk⟩))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem Uk_card {lab : Fin N → ℕ} (hr : 0 < r) {e₀ : ℝ} (h : ∀ k, k < r → |((Ak lab k).card : ℝ) - N / r| ≤ e₀) {k : ℕ} (hk : k < r) :
    |((N : ℝ) - (Uk lab k).card) - ((r : ℝ) - k) * N / r| ≤ r * e₀ := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have e0 : 0 ≤ e₀ := (abs_nonneg _).trans (h k hk)
  have e : ∀ n, ((Uk lab n).card : ℝ) = ∑ j ∈ range n, ((Ak lab j).card : ℝ) := fun n => by
    unfold Uk Ak
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := lab) (t := range n) fun q hq => by simpa using hq]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [filter_filter]; congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.mp hj, h⟩⟩
  have e2 : ((N : ℝ) - (Uk lab k).card) - ((r : ℝ) - k) * N / r = -∑ j ∈ range k, (((Ak lab j).card : ℝ) - N / r) := by
    rw [sum_sub_distrib, ← e, sum_const, card_range, nsmul_eq_mul]; field_simp; ring
  rw [e2, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => h j ((mem_range.mp hj).trans hk)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) e0

/-- the scores from the places -/
theorem x2_lab {ι : Type*} (d : Fin N → ℝ) (d' : Fin N' → ℝ) (w : ℕ → ι → ℝ) {lab : Fin N → ℕ} {lab' : Fin N' → ℕ} (hl : ∀ q, lab q < r) (hl' : ∀ q, lab' q < r)
    (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) :
    x2 d d' (fun q => w (lab q)) (fun q => w (lab' q)) π π' = ∑ j ∈ range r, yk d d' lab lab' π π' j • w j := by
  have e : ∀ {n : ℕ} (c : Fin n → ℝ) {l : Fin n → ℕ}, (∀ q, l q < r) → ∀ σ : Equiv.Perm (Fin n), ∑ q, c (σ q) • w (l q) = ∑ j ∈ range r, sc c (σ • Ak l j) • w j := fun c l hl σ => by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range r) (g := l) fun q _ => mem_range.mpr (hl q)]
    refine sum_congr rfl fun j _ => ?_
    rw [sc_smul, sum_smul]; unfold Ak
    exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
  unfold x2 xs yk
  rw [e d hl π, e d' hl' π', zero_add, add_comm, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => (add_smul _ _ _).symm

end Last.Comp
