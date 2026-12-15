module

public import Mathlib
public import ErdosRothschild.HostCount

@[expose] public section

/-!
# One-star count, the bounds `h* ≤ N ≤ h`, and validity of good labellings

`A + Π (2^mᵢ − 1) = 2^M` exactly; with `aᵢ = 2^(−mᵢ)`, `A = 2^M (1 − Π(1 − aᵢ))`, and
`Σa − Σ_{i<t} aᵢaₜ ≤ 1 − Π(1 − aᵢ) ≤ Σa` (induction on `r`). The lower factor `2^M (S − P)` is powered only
under `0 ≤ S − P` (it is `−2` at `r = 4`, `m = 0`).
-/

namespace ErdosRothschild.HostCount

open SimpleGraph Finset Filter

variable {r : ℕ}

/-! ## Exact one-star count -/

theorem card_ne_zero (k : ℕ) : Nat.card {g : Fin k → Fin 2 // g ≠ 0} = 2 ^ k - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem card_bad (m : Fin r → ℕ) :
    Nat.card {f : Star m → Fin 2 // ¬ StarGood f} = ∏ i, (2 ^ m i - 1) := by
  have e : {f : Star m → Fin 2 // ¬ StarGood f} ≃ ∀ i, {g : Fin (m i) → Fin 2 // g ≠ 0} :=
    ((Equiv.piCurry fun _ _ => Fin 2).subtypeEquiv (p := fun f => ¬ StarGood f)
      (q := fun F => ∀ i, F i ≠ 0) fun f => by
        constructor
        · intro h i hi
          exact h ⟨i, fun y => congrFun hi y⟩
        · rintro h ⟨i, hi⟩
          exact h i (funext fun y => hi y)).trans (Equiv.subtypePiEquivPi (p := fun i (g : Fin (m i) → Fin 2) => g ≠ 0))
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_ne_zero (m i)

/-- **Exact one-star count.** `A + Π (2^mᵢ − 1) = 2^M`. -/
theorem A_add_prod (m : Fin r → ℕ) : A m + ∏ i, (2 ^ m i - 1) = 2 ^ Normalisation.M m := by
  classical
  rw [A, ← card_bad, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin]
  simp [Normalisation.M]

/-! ## Rational form -/

/-- `aᵢ = 2^(−mᵢ)`. -/
def a (m : Fin r → ℕ) (i : Fin r) : ℚ := (1 / 2 : ℚ) ^ m i

theorem two_zpow_neg (k : ℕ) : (2 : ℚ) ^ (-(k : ℤ)) = (1 / 2) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

theorem a_nonneg (m : Fin r → ℕ) (i : Fin r) : 0 ≤ a m i := by unfold a; positivity

theorem a_le_one (m : Fin r → ℕ) (i : Fin r) : a m i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem S_eq (m : Fin r → ℕ) : Normalisation.S m = ∑ i, a m i := by
  unfold Normalisation.S a; exact Finset.sum_congr rfl fun i _ => two_zpow_neg _

/-- Pair sum `Σ_{i<t} aᵢ aₜ`. -/
def e2 {n : ℕ} (b : Fin n → ℚ) : ℚ := ∑ i, ∑ t, if i < t then b i * b t else 0

theorem Pp_eq (m : Fin r → ℕ) : Normalisation.Pp m = e2 (a m) := by
  unfold Normalisation.Pp e2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, two_zpow_neg, two_zpow_neg]; rfl
  · rfl

theorem A_cast (m : Fin r → ℕ) : (A m : ℚ) = 2 ^ Normalisation.M m * (1 - ∏ i, (1 - a m i)) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (A_add_prod m)
  push_cast [Nat.cast_prod, Nat.cast_sub (Nat.one_le_two_pow)] at h
  have hf : ∀ i, (2 : ℚ) ^ m i - 1 = 2 ^ m i * (1 - a m i) := fun i => by
    unfold a; rw [mul_sub, ← mul_pow]; norm_num
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h
  simp only [Normalisation.M] at h ⊢
  linear_combination h

/-! ## Product inequalities (induction on the number of blocks) -/

theorem e2_succ {n : ℕ} (b : Fin (n + 1) → ℚ) :
    e2 b = b 0 * ∑ t : Fin n, b t.succ + e2 (fun i => b i.succ) := by
  unfold e2
  simp only [Fin.sum_univ_succ, if_false, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff,
    Fin.not_lt_zero, zero_add, Finset.mul_sum]

theorem e2_nonneg {n : ℕ} (b : Fin n → ℚ) (h0 : ∀ i, 0 ≤ b i) : 0 ≤ e2 b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact mul_nonneg (h0 i) (h0 t)
    · exact le_refl _

theorem two_e2_le {n : ℕ} (b : Fin n → ℚ) : 2 * e2 b ≤ (∑ i, b i) ^ 2 := by
  induction n with
  | zero => simp [e2]
  | succ n ih =>
    rw [e2_succ, Fin.sum_univ_succ]
    nlinarith [ih (fun i => b i.succ), sq_nonneg (b 0)]

theorem one_sub_sum_le_prod {n : ℕ} (b : Fin n → ℚ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    1 - ∑ i, b i ≤ ∏ i, (1 - b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih' := ih (fun i => b i.succ) (fun i => h0 _) (fun i => h1 _)
    have hs : 0 ≤ ∑ i : Fin n, b i.succ := Finset.sum_nonneg fun i _ => h0 _
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 (h1 0)), mul_nonneg (h0 0) hs]

theorem prod_le_bonferroni {n : ℕ} (b : Fin n → ℚ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    ∏ i, (1 - b i) ≤ 1 - ∑ i, b i + e2 b := by
  induction n with
  | zero => simp [e2]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, e2_succ]
    have ih' := ih (fun i => b i.succ) (fun i => h0 _) (fun i => h1 _)
    have he : 0 ≤ e2 (fun i => b i.succ) := e2_nonneg _ fun i => h0 _
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 (h1 0)), mul_nonneg (h0 0) he]

/-! ## One-star bounds -/

/-- Union bound: `A ≤ 2^M S`. -/
theorem A_le (m : Fin r → ℕ) : (A m : ℚ) ≤ 2 ^ Normalisation.M m * Normalisation.S m := by
  rw [A_cast, S_eq]
  have := one_sub_sum_le_prod (a m) (a_nonneg m) (a_le_one m)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Two-term Bonferroni: `2^M (S − P) ≤ A`. -/
theorem le_A (m : Fin r → ℕ) : 2 ^ Normalisation.M m * (Normalisation.S m - Normalisation.Pp m) ≤ (A m : ℚ) := by
  rw [A_cast, S_eq, Pp_eq]
  have := prod_le_bonferroni (a m) (a_nonneg m) (a_le_one m)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## The host bounds -/

theorem N_cast (L : ℕ) (m : Fin r → ℕ) : (N L m : ℚ) = 2 ^ Normalisation.E m * (A m : ℚ) ^ L := by
  rw [N_eq]; push_cast; ring

theorem pow_split (L : ℕ) (m : Fin r → ℕ) (x : ℚ) :
    (2 : ℚ) ^ (Normalisation.E m + L * Normalisation.M m) * x ^ L = 2 ^ Normalisation.E m * (2 ^ Normalisation.M m * x) ^ L := by
  rw [mul_comm L, pow_add, pow_mul, mul_pow]; ring

/-- **Upper count.** `N ≤ h(m; L)`. -/
theorem N_le_h (L : ℕ) (m : Fin r → ℕ) : (N L m : ℚ) ≤ Normalisation.h L m := by
  rw [N_cast, Normalisation.h, pow_split]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (A_le m) L) (by positivity)

/-- **Lower count.** `h*(m; L) ≤ N` when `0 ≤ S − P`. -/
theorem hStar_le_N (L : ℕ) (m : Fin r → ℕ) (hs : 0 ≤ Normalisation.S m - Normalisation.Pp m) :
    Normalisation.hStar L m ≤ (N L m : ℚ) := by
  rw [N_cast, Normalisation.hStar, pow_split]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hs) (le_A m) L)
    (by positivity)

/-- The sign holds once every block has size `k` with `r ≤ 2^k`. -/
theorem sign_of_large {k : ℕ} (m : Fin r → ℕ) (hk : r ≤ 2 ^ k) (hm : ∀ i, k ≤ m i) :
    0 ≤ Normalisation.S m - Normalisation.Pp m := by
  rw [S_eq, Pp_eq]
  have h2 := two_e2_le (a m)
  have hs0 : 0 ≤ ∑ i, a m i := Finset.sum_nonneg fun i _ => a_nonneg m i
  have hs1 : ∑ i, a m i ≤ 1 := by
    calc ∑ i, a m i ≤ ∑ _i : Fin r, (1 / 2 : ℚ) ^ k :=
          Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm i)
      _ = (r : ℚ) / 2 ^ k := by simp [div_eq_mul_inv]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hk
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]

/-- The sign holds eventually along the balanced family. -/
theorem sign_mbal (j L : ℕ) :
    ∀ᶠ d in atTop, 0 ≤ Normalisation.S (Normalisation.mbal r j L d) - Normalisation.Pp (Normalisation.mbal r j L d) := by
  filter_upwards [eventually_ge_atTop (r + 1)] with d hd
  refine sign_of_large (k := d - 1) _ ?_ ?_
  · exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i
    have h1 := Normalisation.mbal_cast (r := r) (j := j) (L := L) (by omega : 1 ≤ d) i
    have h2 := Normalisation.bal_ge r j L i
    omega

/-- Eventually along `Normalisation.mbal`, `h* ≤ N`. -/
theorem hStar_le_N_mbal (j L : ℕ) :
    ∀ᶠ d in atTop, Normalisation.hStar L (Normalisation.mbal r j L d) ≤ (N L (Normalisation.mbal r j L d) : ℚ) :=
  (sign_mbal j L).mono fun _ hs => hStar_le_N L _ hs

/-! ## Good labellings are valid -/

/-- A clique of the host meets each part at most once, so the host has no `K_(r+2)`. -/
theorem host_cliqueFree (L : ℕ) (m : Fin r → ℕ) : (ErdosRothschild.host L m).CliqueFree (r + 2) := by
  intro t ht
  have hinj : Set.InjOn (fun x : Vx L m => x.1) t := by
    intro x hx y hy hxy
    by_contra hne
    exact (ht.isClique hx hy hne) (by simpa using hxy)
  have hc := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Option (Fin r))))
    (fun x : Vx L m => x.1) (by intro x _; simp) hinj
  rw [ht.card_eq, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hc
  omega

/-- **Good ⇒ valid.** An `(r+1)`-clique visits every part, so a blue one meets a small vertex `x` and its
all-red part. -/
theorem good_valid {L : ℕ} {m : Fin r → ℕ} {χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2)} (hχ : Good χ) :
    ErdosRothschild.Valid (r + 1) χ := by
  classical
  refine ⟨(host_cliqueFree L m).anti (EdgeLabeling.labelGraph_le χ), ?_⟩
  intro t ht
  have hinj : Set.InjOn (fun x : Vx L m => x.1) t := by
    intro x hx y hy hxy
    by_contra hne
    have hadj := ht.isClique hx hy hne
    rw [EdgeLabeling.labelGraph_adj] at hadj
    obtain ⟨H, -⟩ := hadj
    exact H (by simpa using hxy)
  have himg : t.image (fun x : Vx L m => x.1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, ht.card_eq, Fintype.card_option, Fintype.card_fin]
  have hn : (none : Option (Fin r)) ∈ t.image (fun x : Vx L m => x.1) := by
    rw [himg]; exact Finset.mem_univ _
  obtain ⟨x, hx, hx1⟩ := Finset.mem_image.1 hn
  obtain ⟨i, hi⟩ := hχ x hx1
  have hs : (some i : Option (Fin r)) ∈ t.image (fun x : Vx L m => x.1) := by
    rw [himg]; exact Finset.mem_univ _
  obtain ⟨y, hy, hy1⟩ := Finset.mem_image.1 hs
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx1] at hy1
    exact nomatch hy1
  have hadj := ht.isClique (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy
  rw [EdgeLabeling.labelGraph_adj] at hadj
  obtain ⟨H, hH⟩ := hadj
  rw [hi y hy1 H] at hH
  exact absurd hH (by decide)

/-- **`N ≤ F (r+1) (host L m)`** (good labellings only; no claim `F ≤ h`). -/
theorem N_le_F (L : ℕ) (m : Fin r → ℕ) : N L m ≤ ErdosRothschild.F (r + 1) (ErdosRothschild.host L m) := by
  classical
  exact Nat.card_le_card_of_injective (fun χ => ⟨χ.1, good_valid χ.2⟩)
    (by intro a b h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)

end ErdosRothschild.HostCount
