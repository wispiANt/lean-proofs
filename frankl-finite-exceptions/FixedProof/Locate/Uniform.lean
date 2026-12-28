module

public import FixedProof.Locate.Averages
public import FixedProof.Locate.Perms
public import FixedProof.Locate.Regress

@[expose] public section

/-!
# The uniform design

The master inequality for `ρ = 1`. `q` bounds the share of the labels outside the packets, `q³ ≤ θ⁴`.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ}

lemma ex_shift_one {c : Fin n → ℝ} (h2 : 2 ≤ n) (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 = 1) (a : Fin n → ℝ) (T : Finset (Fin n)) :
    𝔼 σ : Equiv.Perm (Fin n), (∑ x ∈ T, a x * c (σ x)) ^ 2 ≤ (∑ x ∈ T, a x ^ 2) / (n - 1) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have key : ∀ x y : Fin n, 𝔼 σ : Equiv.Perm (Fin n), c (σ x) * c (σ y) = (if x = y then 1 / (n - 1 : ℝ) else 0) - 1 / (n * (n - 1)) := fun x y => by
    by_cases e : x = y
    · subst e
      rw [if_pos rfl]
      have : ∀ σ : Equiv.Perm (Fin n), c (σ x) * c (σ x) = (fun z => c z ^ 2) (σ x) := fun σ => by simp only; ring
      rw [expect_congr rfl fun σ _ => this σ, ex_one_label x (fun z => c z ^ 2), expect_eq_sum_div_card, h1, card_univ, Fintype.card_fin]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · rw [if_neg e]
      have h := ex_two (A := Fin n) (by simpa using h2) e (fun u v => if u = v then 0 else c u * c v) (fun u => if_pos rfl)
      have e1 : ∀ σ : Equiv.Perm (Fin n), (if σ x = σ y then 0 else c (σ x) * c (σ y)) = c (σ x) * c (σ y) := fun σ =>
        if_neg fun h => e (σ.injective h)
      simp only [e1] at h
      rw [h, Fintype.card_fin]
      have e2 : ∀ u, ∑ v, (if u = v then 0 else c u * c v) = -(c u ^ 2) := fun u => by
        have : ∀ v, (if u = v then 0 else c u * c v) = c u * c v - if u = v then c u * c v else 0 := fun v => by split <;> ring
        rw [sum_congr rfl fun v _ => this v, sum_sub_distrib, ← mul_sum, h0, sum_ite_eq univ u]; simp; ring
      rw [sum_congr rfl fun u _ => e2 u, sum_neg_distrib, h1]; ring
  have e1 : ∀ σ : Equiv.Perm (Fin n), (∑ x ∈ T, a x * c (σ x)) ^ 2 = ∑ x ∈ T, ∑ y ∈ T, a x * a y * (c (σ x) * c (σ y)) := fun σ => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : 𝔼 σ : Equiv.Perm (Fin n), (∑ x ∈ T, a x * c (σ x)) ^ 2 = ∑ x ∈ T, ∑ y ∈ T, a x * a y * ((if x = y then 1 / (n - 1 : ℝ) else 0) - 1 / (n * (n - 1))) := by
    rw [expect_congr rfl fun σ _ => e1 σ, expect_sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [expect_sum_comm]
    exact sum_congr rfl fun y _ => by rw [ex_mul, key]
  rw [e2]
  have e3 : ∑ x ∈ T, ∑ y ∈ T, a x * a y * ((if x = y then 1 / (n - 1 : ℝ) else 0) - 1 / (n * (n - 1))) =
      (∑ x ∈ T, a x ^ 2) / (n - 1) - (∑ x ∈ T, a x) ^ 2 / (n * (n - 1)) := by
    have : ∀ x ∈ T, ∑ y ∈ T, a x * a y * ((if x = y then 1 / (n - 1 : ℝ) else 0) - 1 / (n * (n - 1))) =
        a x ^ 2 / (n - 1) - a x * (∑ y ∈ T, a y) / (n * (n - 1)) := fun x hx => by
      simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq T x, if_pos hx, ← sum_mul, ← mul_sum]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_mul]; ring
  rw [e3]
  have : 0 ≤ (∑ x ∈ T, a x) ^ 2 / ((n : ℝ) * (n - 1)) := div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- the coefficients of the shift -/
noncomputable def coef (L : Layout r n d h g) (i : Fin r) (x : Fin n) : ℝ := (if x ∈ L.S i then 1 else 0) - 1 / r

lemma S_subset_np (L : Layout r n d h g) (i : Fin r) : L.S i ⊆ np L := fun x hx => (mem_np L x).2 fun z e => L.pk_S z i (e ▸ hx)

lemma shiftR_coef [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) (i : Fin r) (σ : Equiv.Perm (Fin n)) :
    shiftR L c i σ = ∑ x ∈ np L, coef L i x * c (σ x) := by
  rw [shiftR_eq L hc]
  unfold coef
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, inter_eq_right.2 (S_subset_np L i), ← mul_sum]; ring

lemma coef_sq [NeZero r] (L : Layout r n d h g) (i : Fin r) (x : Fin n) : coef L i x ^ 2 ≤ 1 := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : 0 ≤ 1 / (r : ℝ) := by positivity
  have h2 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact r1
  unfold coef; split <;> nlinarith

lemma ex_shift_sq [NeZero r] (L : Layout r n d h g) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (h2 : 2 ≤ n) (i : Fin r) :
    𝔼 σ, shiftR L c i σ ^ 2 ≤ 2 * ((np L).card / n) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  simp only [shiftR_coef L hc.sum]
  refine (ex_shift_one h2 hc.sum hc.norm _ _).trans ?_
  have h1 : ∑ x ∈ np L, coef L i x ^ 2 ≤ (np L).card := (sum_le_sum fun x _ => coef_sq L i x).trans_eq (by simp)
  have : ((np L).card : ℝ) / (n - 1) ≤ 2 * ((np L).card / n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    have : (0 : ℝ) ≤ (np L).card := Nat.cast_nonneg _
    nlinarith
  exact (div_le_div_of_nonneg_right h1 (by linarith)).trans this

lemma ex_npSq (L : Layout r n d h g) {c : Fin n → ℝ} (hc : ∑ x, c x ^ 2 = 1) : 𝔼 σ, npSq L c σ = (np L).card / n := by
  unfold npSq; rw [expect_sum_comm, sum_congr rfl fun x _ => ex_one_label x fun y => c y ^ 2]
  rw [sum_const, expect_eq_sum_div_card, hc, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma ex_rmean [NeZero r] (L : Layout r n d h g) (G : Finset (Fin n) → ℝ) : 𝔼 σ, rmean L G σ = E d G := by
  unfold rmean
  rw [expect_comm]
  have : ∀ i : Fin r, 𝔼 σ, 𝔼 ω, G (lab L i σ ω) = E d G := fun i => by
    rw [expect_comm]
    have : ∀ ω, 𝔼 σ, G (lab L i σ ω) = E d G := fun ω => ex_image (card_row L i ω) G
    simp only [this, Fintype.expect_const]
  simp only [this, Fintype.expect_const]

lemma pw_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : pw (x + y) ≤ 3 * pw x + 3 * pw y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]; linarith [this hy hx (le_of_not_ge hxy)]
  have h1 : pw (x + y) ≤ pw (2 * y) := pw_mono (by linarith) (by linarith)
  rw [pw_mul (by norm_num)] at h1
  have h2 : pw 2 ≤ 3 := by
    unfold pw
    have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  nlinarith [pw_nonneg hx, pw_nonneg hy]

lemma pw_le_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : pw x ≤ x := mul_le_of_le_one_right h0 (Real.sqrt_le_one.2 h1)

/-- `q^{3/4} ≤ θ` -/
lemma pw_sqrt_le {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 ≤ θ) (h : q ^ 3 ≤ θ ^ 4) : pw √q ≤ θ := by
  have h1 : pw √q ^ 4 = q ^ 3 := by
    rw [show pw √q ^ 4 = (pw √q ^ 2) ^ 2 by ring, pw_sq (Real.sqrt_nonneg _), ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hq]
  exact le_of_pow_le_pow_left₀ (by norm_num) hθ (h1.trans_le h)

lemma q_le {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (h : q ^ 3 ≤ θ ^ 4) : q ≤ θ :=
  le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hθ (h.trans (by nlinarith [pow_nonneg hθ 3]))

/-- the errors of a design in terms of its second moments -/
lemma errs_le [NeZero r] {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ ρ ω) (h1 : 𝔼 ω, ρ ω = 1)
    {W' X' Y' : Fin r → Ω → ℝ} {W B Q γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : 2 * γ ≤ 1) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hY : ∀ i ω, 0 ≤ Y' i ω)
    (a1 : ∀ i, 𝔼 ω, ρ ω * W' i ω ≤ W) (a2 : ∀ i, 𝔼 ω, ρ ω * X' i ω ^ 2 ≤ B ^ 2) (a3 : ∀ i, 𝔼 ω, ρ ω * Y' i ω ^ 2 ≤ Q ^ 2) :
    𝔼 ω, ρ ω * 𝔼 i, (W' i ω + pw (|X' i ω| + 2 * γ) + pw (Y' i ω)) ≤ W + 3 * pw B + 6 * γ + pw Q := by
  have e : ∀ ω, ρ ω * 𝔼 i, (W' i ω + pw (|X' i ω| + 2 * γ) + pw (Y' i ω)) = 𝔼 i, ρ ω * (W' i ω + pw (|X' i ω| + 2 * γ) + pw (Y' i ω)) :=
    fun ω => (ex_mul _ _).symm
  rw [expect_congr rfl fun ω _ => e ω, expect_comm]
  refine ex_le fun i => ?_
  have p1 := ex_pw_le h0 h1 (q := fun ω => |X' i ω|) (fun ω => abs_nonneg _) hB (by simpa only [sq_abs] using a2 i)
  have p2 := ex_pw_le h0 h1 (q := Y' i) (hY i) hQ (a3 i)
  calc _ ≤ 𝔼 ω, (ρ ω * W' i ω + 3 * (ρ ω * pw |X' i ω|) + 6 * γ * ρ ω + ρ ω * pw (Y' i ω)) := ex_mono fun ω => by
        have h2 := pw_add_le (abs_nonneg (X' i ω)) (by linarith : 0 ≤ 2 * γ)
        have h3 := pw_le_self (by linarith : 0 ≤ 2 * γ) hγ1
        have := mul_le_mul_of_nonneg_left (show W' i ω + pw (|X' i ω| + 2 * γ) + pw (Y' i ω) ≤ W' i ω + 3 * pw |X' i ω| + 6 * γ + pw (Y' i ω) by linarith) (h0 ω)
        linarith
    _ = 𝔼 ω, ρ ω * W' i ω + 3 * (𝔼 ω, ρ ω * pw |X' i ω|) + 6 * γ * 𝔼 ω, ρ ω + 𝔼 ω, ρ ω * pw (Y' i ω) := by
        rw [ex_add, ex_add, ex_add, ex_mul, ex_mul]
    _ ≤ _ := by rw [h1]; linarith [a1 i]

/-- numbers of a design: `h` holes, `g` repeats, small share `q`, `q³ ≤ θ⁴` -/
structure Num (r n d h g : ℕ) (p₀ q θ : ℝ) : Prop where
  hn : r * d + h = n + g
  room : 2 * g + r ≤ r * d
  lo : p₀ ≤ (d : ℝ) / n
  hi : (d : ℝ) / n ≤ 1 - p₀
  big : 16 ≤ n
  share : ((h + g + r : ℕ) : ℝ) ≤ q * n
  q1 : q ≤ 1 / 2
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  qθ : q ^ 3 ≤ θ ^ 4

namespace Num
variable {p₀ q θ : ℝ}

lemma n0 (N : Num r n d h g p₀ q θ) : (0 : ℝ) < n := by have := N.big; exact_mod_cast (by omega : 0 < n)
lemma q0 (N : Num r n d h g p₀ q θ) : 0 ≤ q := by
  by_contra hc
  have := N.share; have h2 := N.n0
  have : (0 : ℝ) ≤ ((h + g + r : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc) h2]
lemma npc (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) : ((np L).card : ℝ) + 1 ≤ q * n := by
  have h1 := (card_np L).2
  have : ((np L).card : ℝ) + 1 ≤ ((h + g + r : ℕ) : ℝ) := by exact_mod_cast h1
  linarith [N.share]
lemma npq (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) : ((np L).card : ℝ) / n ≤ q := by
  rw [div_le_iff₀ N.n0]; linarith [N.npc L]
lemma half (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) : (np L).card ≤ r * L.k ∧ 8 ≤ r * L.k := by
  have h1 := (card_np L).1
  have h2 := N.npc L
  have h3 : ((np L).card : ℝ) ≤ n / 2 := by nlinarith [N.q1, N.n0]
  have h4 : 2 * (np L).card ≤ n := by
    have : (2 * (np L).card : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have := N.big
  omega
lemma d0 (N : Num r n d h g p₀ q θ) (hp : 0 < p₀) : 0 < d ∧ d < n := by
  have h1 := N.lo; have h2 := N.hi; have n0 := N.n0
  rw [le_div_iff₀ n0] at h1; rw [div_le_iff₀ n0] at h2
  constructor
  · have : (0 : ℝ) < d := by nlinarith
    exact_mod_cast this
  · have : (d : ℝ) < n := by nlinarith
    exact_mod_cast this
end Num

/-- arithmetic for `master_uniform` -/
lemma mu_er {Cd γ θ LS w P1 P2 q R : ℝ} (Cd0 : 0 ≤ Cd) (γ0 : 0 ≤ γ) (θ0 : 0 ≤ θ) (LS0 : 0 ≤ LS) (w0 : 0 ≤ w)
    (q1 : q ≤ θ) (er : R ≤ LS + Cd * q + 3 * P1 + 6 * γ + P2) (t1 : P1 ≤ 3 * θ) (t2 : P2 ≤ 9 * w + 3 * (1 + Cd) ^ 2 * θ) :
    R ≤ 50 * (1 + Cd) ^ 2 * (γ + θ + LS + w) := by
  have v1 : Cd * q ≤ Cd * θ := by gcongr
  have v2 : (1 : ℝ) ≤ (1 + Cd) ^ 2 := by nlinarith
  have v3 : Cd ≤ (1 + Cd) ^ 2 := by nlinarith
  have w1 := mul_le_mul_of_nonneg_right v2 γ0
  have w2 := mul_le_mul_of_nonneg_right v2 θ0
  have w3 := mul_le_mul_of_nonneg_right v3 θ0
  have w4 := mul_le_mul_of_nonneg_right v2 LS0
  have w5 := mul_le_mul_of_nonneg_right v2 w0
  generalize (1 + Cd) ^ 2 = M at *
  rw [show 50 * M * (γ + θ + LS + w) = 50 * (M * γ) + 50 * (M * θ) + 50 * (M * LS) + 50 * (M * w) by ring]
  linarith

lemma mu_final {C Cd r Z γ θ LS w P1 P2 q R b e X : ℝ} (C1 : 1 ≤ C) (Cd0 : 0 ≤ Cd) (r3 : 3 ≤ r) (Z0 : 0 ≤ Z) (γ0 : 0 ≤ γ) (θ0 : 0 ≤ θ)
    (LS0 : 0 ≤ LS) (w0 : 0 ≤ w) (q1 : q ≤ θ) (er : R ≤ LS + Cd * q + 3 * P1 + 6 * γ + P2) (t1 : P1 ≤ 3 * θ)
    (t2 : P2 ≤ 9 * w + 3 * (1 + Cd) ^ 2 * θ) (b2 : b ≤ (16 * r + 64) * γ + 4 * θ + 2 * Z * θ)
    (mm : X ≤ 1 / 2 + C * γ + C * R + 2 * e + 2 * b) :
    X ≤ 1 / 2 + (C * (100 * (1 + Cd) ^ 2) + 8 * Z + 100 * r) * (γ + θ + LS + w) + 2 * e := by
  have er2 := mul_le_mul_of_nonneg_left (mu_er Cd0 γ0 θ0 LS0 w0 q1 er t1 t2) (by linarith : 0 ≤ C)
  have M1 : 1 ≤ (1 + Cd) ^ 2 := by nlinarith
  generalize (1 + Cd) ^ 2 = M at *
  have C2 : C ≤ C * M := le_mul_of_one_le_right (by linarith) M1
  have y1 := mul_le_mul_of_nonneg_right C2 γ0
  have M0 : 0 ≤ C * M := by positivity
  have r0 : (0 : ℝ) ≤ r := by linarith
  have x5 : 3 * γ ≤ r * γ := by gcongr
  have x6 : 3 * θ ≤ r * θ := by gcongr
  have s0 : 0 ≤ γ + θ + LS + w := by positivity
  have y2 : C * M * γ ≤ C * M * (γ + θ + LS + w) := by gcongr; linarith
  have y3 : Z * θ ≤ Z * (γ + θ + LS + w) := by gcongr; linarith
  have y4 : 0 ≤ Z * (γ + θ + LS + w) := by positivity
  have y5 : r * (γ + θ) ≤ r * (γ + θ + LS + w) := mul_le_mul_of_nonneg_left (by linarith) r0
  have e1 : C * (50 * M * (γ + θ + LS + w)) = 50 * (C * M * (γ + θ + LS + w)) := by ring
  rw [show (C * (100 * M) + 8 * Z + 100 * r) * (γ + θ + LS + w) = 100 * (C * M * (γ + θ + LS + w)) + 8 * (Z * (γ + θ + LS + w)) + 100 * (r * (γ + θ + LS + w)) by ring]
  have y6 : 0 ≤ C * M * (γ + θ + LS + w) := by positivity
  have y7 : 0 ≤ r * (γ + θ + LS + w) := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
theorem master_uniform {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ 1 ∧ ∀ κ₁ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ → ∃ c0 C : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (_ : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ),
      Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → 2 * γ ≤ 1 →
      E d (Last.ind F) + c0 * (E d (famB F c κ₁) + E d (famD F c)) ≤
        1 / 2 + C * (γ + θ + layerSq d (fun X => Last.ind F X - half c X) + pw (E d (famA F c κ₂) + E d (famB F c κ₂))) + 2 * E d (famA F c κ₂) := by
  haveI : NeZero r := ⟨by omega⟩
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ₂, k0, k1, H⟩ := master hr (c₁ := 1 / (4 * r ^ 2)) (by positivity) (by rw [div_le_one (by positivity)]; nlinarith)
  obtain ⟨Cd, Cd0, HD⟩ := designAveraging hr p₀ hp
  refine ⟨κ₂, k0, k1, fun κ₁ h0 h1 => ?_⟩
  obtain ⟨c0, C, c00, c01, C1, H⟩ := H κ₁ h0 h1
  refine ⟨c0, C * (100 * (1 + Cd) ^ 2) + 8 * (r / (κ₁ / 2) ^ 2) + 100 * r, c00, c01, ?_, fun {n d h g s q θ} N F c γ hs hf hhs hc γ0 γ1 => ?_⟩
  · have : 0 ≤ C * (100 * (1 + Cd) ^ 2) + 8 * (r / (κ₁ / 2) ^ 2) := by positivity
    linarith
  obtain ⟨L⟩ := exists_layout (by omega : 2 ≤ r) N.hn N.room
  have h2 : 2 ≤ n := by have := N.big; omega
  obtain ⟨d0, dn⟩ := N.d0 hp
  have q0 := N.q0
  have q1 := q_le q0 N.θ0 N.θ1 N.qθ
  have mm := H L F c γ (fun _ => 1) hs hf hhs hc γ0 (fun _ => zero_le_one) (Fintype.expect_const 1)
  have hb := bad_le hr L hc (N.half L).1 (N.half L).2 (ρ := fun _ => 1) (fun _ => zero_le_one) (Fintype.expect_const 1) (fun _ _ _ => rfl) (half_pos h0)
  simp only [one_mul] at mm hb
  rw [ex_rmean, ex_rmean] at mm
  rw [ex_npSq L hc.norm] at hb
  set P := E d (famA F c κ₂) + E d (famB F c κ₂) with hP
  set e𝓔 : Finset (Fin n) → ℝ := fun X => famA F c κ₂ X + famB F c κ₂ X with he
  have e01 : ∀ X, 0 ≤ e𝓔 X ∧ e𝓔 X ≤ 1 := fun X => ⟨add_nonneg (evA_mem _ _ _).1 (evB_mem _ _ _).1, evAB _ _ _⟩
  have eP : E d e𝓔 = P := E_add _ _
  have P0 : 0 ≤ P := eP ▸ E_nonneg fun X _ => (e01 X).1
  have cnp : (n : ℝ) - r * Fintype.card (Fin L.k) + 1 = (np L).card + 1 := by
    rw [Fintype.card_fin]
    have : ((np L).card : ℝ) + r * L.k = n := by exact_mod_cast (card_np L).1
    linarith
  have avg := fun (G : Finset (Fin n) → ℝ) (i : Fin r) => HD n d (Fin L.k) (L.S i) L.pk (fun z => L.pk_S z i) (by rw [Fintype.card_fin]; exact L.card i) N.lo N.hi G
  simp only [cnp] at avg
  have sh : (((np L).card : ℝ) + 1) / n ≤ q := by rw [div_le_iff₀ N.n0]; exact N.npc L
  have a1 : ∀ i, 𝔼 σ, (1 : ℝ) * wordSq (fun ω => Last.ind F (lab L i σ ω) - Locate.half c (lab L i σ ω)) ≤ layerSq d (fun X => Last.ind F X - Locate.half c X) + Cd * q := fun i => by
    simp only [one_mul]
    refine ((avg (fun X => Last.ind F X - Locate.half c X) i).1).trans ?_
    have : E d (fun X => (Last.ind F X - Locate.half c X) ^ 2) ≤ 1 := E_le dn.le fun X _ => by
      have h1 := Last.ind_nonneg F X; have h2 := Last.ind_le_one F X; have h3 := half_mem c X; nlinarith
    have h0 : 0 ≤ E d (fun X => (Last.ind F X - Locate.half c X) ^ 2) := E_nonneg fun X _ => sq_nonneg _
    have : Cd * ((((np L).card : ℝ) + 1) / n) * E d (fun X => (Last.ind F X - Locate.half c X) ^ 2) ≤ Cd * q * 1 := by gcongr
    linarith
  have a2 : ∀ i, 𝔼 σ, (1 : ℝ) * shiftR L c i σ ^ 2 ≤ (2 * √q) ^ 2 := fun i => by
    simp only [one_mul]
    refine (ex_shift_sq L hc h2 i).trans ?_
    rw [mul_pow, Real.sq_sqrt q0]; linarith [N.npq L]
  have a3 : ∀ i, 𝔼 σ, (1 : ℝ) * (𝔼 ω, e𝓔 (lab L i σ ω)) ^ 2 ≤ (2 * P + (1 + Cd) * q) ^ 2 := fun i => by
    simp only [one_mul]
    refine ((avg e𝓔 i).2).trans ?_
    have h1 : E d (fun X => e𝓔 X ^ 2) ≤ P := eP ▸ E_mono fun X _ => by nlinarith [e01 X]
    have h0 : 0 ≤ E d (fun X => e𝓔 X ^ 2) := E_nonneg fun X _ => sq_nonneg _
    have : Cd * ((((np L).card : ℝ) + 1) / n) * E d (fun X => e𝓔 X ^ 2) ≤ Cd * q * P := by gcongr
    rw [eP]
    have h2 : 0 ≤ Cd * q := by positivity
    nlinarith [mul_nonneg q0 P0, sq_nonneg P, mul_nonneg h2 P0, sq_nonneg ((1 + Cd) * q)]
  have er := errs_le (r := r) (ρ := fun _ : Equiv.Perm (Fin n) => (1 : ℝ)) (fun _ => zero_le_one) (Fintype.expect_const 1)
    (W' := fun i σ => wordSq fun ω => Last.ind F (lab L i σ ω) - Locate.half c (lab L i σ ω)) (X' := fun i σ => shiftR L c i σ)
    (Y' := fun i σ => 𝔼 ω, e𝓔 (lab L i σ ω)) γ0 γ1 (by positivity) (by positivity) (fun i σ => ex_nonneg fun ω => (e01 _).1) a1 a2 a3
  simp only [one_mul] at er
  -- numbers
  have pq : pw √q ≤ θ := pw_sqrt_le q0 N.θ0 N.qθ
  have p2 : pw 2 ≤ 3 := by
    unfold pw
    have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have t1 : pw (2 * √q) ≤ 3 * θ := by rw [pw_mul (by norm_num)]; nlinarith [pw_nonneg (Real.sqrt_nonneg q)]
  have t2 : pw (2 * P + (1 + Cd) * q) ≤ 9 * pw P + 3 * (1 + Cd) ^ 2 * θ := by
    refine (pw_add_le (by positivity) (by positivity)).trans ?_
    rw [pw_mul (by norm_num), pw_mul (by positivity : 0 ≤ 1 + Cd)]
    have u1 : pw (1 + Cd) ≤ (1 + Cd) ^ 2 := by
      unfold pw; rw [sq]; gcongr
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have u2 : pw q ≤ θ := (pw_le_self q0 (q1.trans N.θ1)).trans q1
    have u3 := mul_le_mul u1 u2 (pw_nonneg q0) (by positivity)
    nlinarith [pw_nonneg P0]
  have b1 : ∑ i, 𝔼 σ, shiftR L c i σ ^ 2 ≤ r * (2 * q) := by
    refine (sum_le_sum fun i _ => (ex_shift_sq L hc h2 i).trans (by linarith [N.npq L] : _ ≤ 2 * q)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b2 : 𝔼 σ, bad L c (1 / (4 * r ^ 2)) (κ₁ / 2) σ ≤ (16 * r + 64) * γ + 4 * θ + 2 * (r / (κ₁ / 2) ^ 2) * θ := by
    have g2 : γ ^ 2 ≤ γ := by nlinarith
    have : (∑ i, 𝔼 σ, shiftR L c i σ ^ 2) / (κ₁ / 2) ^ 2 ≤ 2 * (r / (κ₁ / 2) ^ 2) * θ := by
      rw [← mul_div_assoc, div_mul_eq_mul_div]; gcongr
      refine b1.trans ?_; nlinarith
    have g3 : (16 * (r : ℝ) + 64) * γ ^ 2 ≤ (16 * r + 64) * γ := by gcongr
    linarith [N.npq L]
  have eD : E d (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) = E d (Last.ind F) + c0 * (E d (famB F c κ₁) + E d (famD F c)) := by
    rw [E_add, E_mul, E_add]
  rw [eD] at mm
  have LS0 : 0 ≤ layerSq d (fun X => Last.ind F X - Locate.half c X) := layerSq_nonneg d0 dn _
  set LS := layerSq d (fun X => Last.ind F X - Locate.half c X)
  exact mu_final (r := r) C1 Cd0.le r3 (by positivity) γ0 N.θ0 LS0 (pw_nonneg P0) q1 er t1 t2 b2 mm

end Locate
