module

public import Inducibility.PairDef

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ}

def delta (v a : α) := ∑ b, M.w b * |M.A v b - M.A a b|

private lemma A_nonneg_pair (a b : α) : 0 ≤ M.A a b := by unfold A; split <;> norm_num
private lemma Am_nonneg_pair (a b : α) : 0 ≤ 1 - M.A a b := by unfold A; split <;> norm_num
private lemma A_symm_pair (a b : α) : M.A a b = M.A b a := by
  unfold A
  rw [show M.rel a b ↔ M.rel b a from ⟨M.symm,M.symm⟩]

theorem delta_nonneg (v a : α) : 0 ≤ M.delta v a :=
  sum_nonneg fun _ _ => mul_nonneg (M.pos _) (abs_nonneg _)

theorem delta_avg : (∑ v, M.w v * ∑ a, M.w a * M.A v a * M.delta v a) = 2 * M.D := by
  have eq (v a b : α) : |M.A v b - M.A a b| =
      M.A v b * (1 - M.A a b) + M.A a b * (1 - M.A v b) := by
    unfold A
    split_ifs <;> norm_num
  simp only [delta, eq, mul_add, sum_add_distrib, two_mul, D, Dv]
  congr 1
  · simp only [mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [M.A_symm_pair a v]
    ring

private def gap (v a : α) (x : Fin n → α) := ∑ i, |M.A v (x i) - M.A a (x i)|

private lemma gap_nonneg (v a : α) (x : Fin n → α) : 0 ≤ M.gap v a x :=
  sum_nonneg fun _ _ => abs_nonneg _

private lemma gap_one (v a : α) (x : Fin n → α)
    (h : (M.hits v x).card ≠ (M.hits a x).card) : 1 ≤ M.gap v a x := by
  have : ∃ i, ¬ (M.rel v (x i) ↔ M.rel a (x i)) := by
    by_contra! he
    exact h (congrArg Finset.card (by ext; simp [hits, he]))
  obtain ⟨i, hi⟩ := this
  refine le_trans ?_ (single_le_sum (f := fun j => |M.A v (x j) - M.A a (x j)|)
    (fun j _ => abs_nonneg _) (mem_univ i))
  unfold A
  split_ifs <;> simp_all

private lemma hits_cons_pair (a b : α) (x : Fin n → α) :
    (M.hits a (Fin.cons b x : Fin (n+1) → α)).card =
      (if M.rel a b then 1 else 0) + (M.hits a x).card := by
  simpa [hits, sum_boole] using Fin.sum_univ_succ (fun i : Fin (n+1) =>
    if M.rel a ((Fin.cons b x : Fin (n+1) → α) i) then (1 : ℕ) else 0)

private lemma hits_avg_pair (n : ℕ) (v : α) :
    (∑ x : Fin n → α, M.mass x * ((M.hits v x).card : ℝ)) = n * M.d v := by
  have eq (x : Fin n → α) : ((M.hits v x).card : ℝ) = ∑ i, M.A v (x i) := by
    simp [hits, A, sum_boole]
  simp_rw [eq, mul_sum]
  rw [sum_comm]
  simp only [marginal_one M _ (M.A v), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, d]

private lemma gap_avg_pair (n : ℕ) (v a : α) :
    (∑ x : Fin n → α, M.mass x * M.gap v a x) = n * M.delta v a := by
  simp only [gap, mul_sum]
  rw [sum_comm]
  simp only [marginal_one M _ (fun b => |M.A v b - M.A a b|), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, delta]

private def tt (p : ℕ) := timesW (timesW (Z p))
private def zz (p : ℕ) := timesZ (Z p)
private def ww (p : ℕ) : Coeff := ((Z p).1, (Z p).2 - 3*(Z p).1)

private lemma tt_size (p : ℕ) : size (tt p) ≤ 3 := by
  match p with
  | 0 | 1 | _ + 2 => norm_num [tt, Z, timesW, size]

private lemma zz_sub (p q : ℕ) : size (zz p - zz q) ≤ 1 := by
  have hz (a : ℕ) : zz a = if a = 0 then (0,1) else (0,0) := by
    match a with
    | 0 | 1 | _ + 2 => simp [zz, Z, timesZ]
  rw [hz, hz]
  split_ifs <;> norm_num [size]

private lemma tt_zz (p : ℕ) : tt (p+1) = zz p := by
  match p with
  | 0 | 1 | _ + 2 => norm_num [tt, zz, timesW, timesZ, Z]

private lemma tt_ww (p : ℕ) : tt p = zz p + ww p := by
  ext <;> simp [tt, zz, ww, timesW, timesZ] ; ring

private lemma pair_good (p : ℕ) (v a b : α) (x : Fin n → α) :
    size (zz (p + (M.hits b x).card + (M.hits a x).card) - zz (p + (M.hits v x).card)) ≤
      M.gap v a x + M.gap v b x := by
  by_cases ha : (M.hits v x).card = (M.hits a x).card
  · by_cases hb : (M.hits v x).card = (M.hits b x).card
    · rw [← ha, ← hb]
      have h : zz (p + (M.hits v x).card + (M.hits v x).card) = zz (p + (M.hits v x).card) := by
        generalize (M.hits v x).card = k
        cases k with
        | zero => rfl
        | succ k =>
          have h (m : ℕ) : zz (m+1) = 0 := by cases m <;> rfl
          rw [Nat.add_succ, Nat.add_succ, h, h]
      rw [h, sub_self, show size 0 = 0 by simp [size]]
      exact add_nonneg (M.gap_nonneg _ _ _) (M.gap_nonneg _ _ _)
    exact (zz_sub _ _).trans (le_add_of_nonneg_of_le (M.gap_nonneg _ _ _) (M.gap_one _ _ _ hb))
  exact (zz_sub _ _).trans (le_add_of_le_of_nonneg (M.gap_one _ _ _ ha) (M.gap_nonneg _ _ _))

private lemma pair_bad (p a b v : ℕ) :
    size (tt (p + b + a) - (zz (p + v) + ww p)) ≤
      6 * ((a : ℝ) + b) + 2 * (v : ℝ) := by
  rw [show tt (p + b + a) - (zz (p + v) + ww p) =
      (tt (p + b + a) - tt p) + (zz p - zz (p+v)) by rw [tt_ww p]; abel]
  refine (rec_add _ _).trans (add_le_add ?_ ?_)
  · by_cases h : 1 ≤ a + b
    · have hh : (1:ℝ) ≤ (a : ℝ) + b := by exact_mod_cast h
      exact (rec_sub _ _).trans (by linarith [tt_size (p+b+a), tt_size p])
    · simp [show a = 0 by omega, show b = 0 by omega, size]
  · by_cases h : v = 0
    · simp [h, size]
    · have hh : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
      linarith [zz_sub p (p+v)]

private lemma pair_point (v a b : α) (x : Fin n → α) :
    size (tt (M.pairs (Fin.cons a (Fin.cons b x) : Fin (n+2) → α)).card -
      (zz ((M.pairs x).card + (M.hits v x).card) + (1 - M.A a b) • ww (M.pairs x).card)) ≤
      (M.gap v a x + M.gap v b x) + (1 - M.A a b) *
        (6 * (((M.hits a x).card : ℝ) + (M.hits b x).card) + 2 * ((M.hits v x).card : ℝ)) := by
  rw [pairs_cons, pairs_cons, hits_cons_pair]
  unfold A
  by_cases h : M.rel a b
  · simp only [ite_eq_left h, sub_self, zero_smul, add_zero, zero_mul]
    rw [Nat.add_comm 1, ← Nat.add_assoc, tt_zz]
    exact M.pair_good _ _ _ _ _
  · simp only [ite_eq_right h, sub_zero, one_smul, Nat.zero_add, one_mul]
    exact le_add_of_nonneg_of_le (add_nonneg (M.gap_nonneg _ _ _) (M.gap_nonneg _ _ _))
      (pair_bad _ _ _ _)

theorem size_sum_pair {ι : Type} [Fintype ι] (f : ι → Coeff) :
    size (∑ x, f x) ≤ ∑ x, size (f x) := by
  simp only [size, Prod.fst_sum, Prod.snd_sum, sum_add_distrib]
  exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)

private lemma target_avg (n : ℕ) (v a b : α) :
    (∑ x : Fin n → α, M.mass x •
      (zz ((M.pairs x).card + (M.hits v x).card) + (1 - M.A a b) • ww (M.pairs x).card)) =
    timesZ (M.h (n+1) v) + (1 - M.A a b) • (M.B n, M.S n - 3 * M.B n) := by
  rw [h, Nat.add_sub_cancel]
  ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, zz, ww, timesZ, B, S, H, zero_add,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro x _ <;> ring

private def localTerm (n : ℕ) (a b : α) : Coeff :=
  ∑ x : Fin n → α, M.mass x • tt (M.pairs (Fin.cons a (Fin.cons b x) : Fin (n+2) → α)).card

private lemma pair_local (n : ℕ) {Δ : ℝ} (hd : ∀ v, M.d v ≤ Δ) (v a b : α) :
    size (M.localTerm n a b - (timesZ (M.h (n+1) v) + (1 - M.A a b) • (M.B n, M.S n - 3 * M.B n))) ≤
      (n : ℝ) * (M.delta v a + M.delta v b) + (1 - M.A a b) * (14 * n * Δ) := by
  rw [← target_avg, localTerm, ← sum_sub_distrib]
  have hp (x : Fin n → α) : 0 ≤ M.mass x := prod_nonneg fun _ _ => M.pos _
  refine (size_sum_pair _).trans ?_
  simp only [← smul_sub, rec_smul (hp _)]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (M.pair_point v a b x) (hp x)).trans ?_
  · simp only [mul_add, mul_left_comm (M.mass _) (1 - M.A a b),
      mul_left_comm (M.mass _) (6:ℝ), mul_left_comm (M.mass _) (2:ℝ),
      sum_add_distrib, ← mul_sum, gap_avg_pair, hits_avg_pair]
    have hh : 0 ≤ 1 - M.A a b := M.Am_nonneg_pair _ _
    have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have h₁ := mul_le_mul_of_nonneg_left (hd a) (mul_nonneg nn hh)
    have h₂ := mul_le_mul_of_nonneg_left (hd b) (mul_nonneg nn hh)
    have h₃ := mul_le_mul_of_nonneg_left (hd v) (mul_nonneg nn hh)
    linarith only [h₁,h₂,h₃]

private def pairWeight (v a b : α) := M.w a * M.w b * M.A v a * M.A v b

private lemma pairWeight_nonneg (v a b : α) : 0 ≤ M.pairWeight v a b :=
  mul_nonneg (mul_nonneg (mul_nonneg (M.pos _) (M.pos _))
    (M.A_nonneg_pair _ _)) (M.A_nonneg_pair _ _)

private lemma target_pair_sum (v : α) (c z : Coeff) :
    (M.d v)^2 • c + M.Dv v • z =
      ∑ a, ∑ b, M.pairWeight v a b • (c + (1 - M.A a b) • z) := by
  have hw : (M.d v)^2 = ∑ a, ∑ b, M.pairWeight v a b := by
    simp only [d, sq, sum_mul, mul_sum, pairWeight]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [hw, Dv, sum_smul, ← sum_add_distrib, pairWeight, smul_add, mul_smul]

private lemma pair_scalar (n : ℕ) (Δ : ℝ) (v : α) :
    (∑ a, ∑ b, M.pairWeight v a b * ((n : ℝ) * (M.delta v a + M.delta v b) +
        (1 - M.A a b) * (14 * n * Δ))) =
      2 * n * M.d v * (∑ a, M.w a * M.A v a * M.delta v a) + 14 * n * Δ * M.Dv v := by
  have h₁ : (∑ a, ∑ b, M.pairWeight v a b * (n * M.delta v a)) =
      n * M.d v * (∑ a, M.w a * M.A v a * M.delta v a) := by
    simp only [d, mul_sum, sum_mul, pairWeight]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h₂ : (∑ a, ∑ b, M.pairWeight v a b * (n * M.delta v b)) =
      n * M.d v * (∑ a, M.w a * M.A v a * M.delta v a) := by
    simp only [d, mul_sum, sum_mul, pairWeight]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h₃ : (∑ a, ∑ b, M.pairWeight v a b * ((1 - M.A a b) * (14 * n * Δ))) =
      14 * n * Δ * M.Dv v := by
    simp only [Dv, mul_sum, pairWeight]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [mul_add, sum_add_distrib, h₁, h₂, h₃]
  ring

private lemma pair_vertex (n : ℕ) {Δ : ℝ} (hd : ∀ v, M.d v ≤ Δ) (v : α) :
    size (M.pairTerm n v - ((M.d v)^2 • timesZ (M.h (n+1) v) +
      M.Dv v • (M.B n, M.S n - 3 * M.B n))) ≤
      2 * n * Δ * (∑ a, M.w a * M.A v a * M.delta v a) + 14 * n * Δ * M.Dv v := by
  have hp : 0 ≤ ∑ a, M.w a * M.A v a * M.delta v a :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (M.pos _) (M.A_nonneg_pair _ _))
      (M.delta_nonneg _ _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd v) (show 0 ≤ 2 * (n:ℝ) by positivity)) hp) le_rfl)
  rw [← pair_scalar, target_pair_sum]
  change size ((∑ a, ∑ b, M.pairWeight v a b • M.localTerm n a b) - _) ≤ _
  rw [← sum_sub_distrib]
  refine (size_sum_pair _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine (size_sum_pair _).trans (sum_le_sum fun b _ => ?_)
  rw [← smul_sub, rec_smul (M.pairWeight_nonneg v a b)]
  exact mul_le_mul_of_nonneg_left (M.pair_local n hd v a b) (M.pairWeight_nonneg v a b)

theorem pair_bound (n : ℕ) {Δ : ℝ} (hd : ∀ v, M.d v ≤ Δ) :
    (∑ v, M.w v * size (M.pairTerm n v - ((M.d v)^2 • timesZ (M.h (n+1) v) +
      M.Dv v • (M.B n, M.S n - 3 * M.B n)))) ≤ 18 * (n:ℝ) * Δ * M.D := by
  refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (M.pair_vertex n hd v) (M.pos v)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (M.w _) (2 * (n:ℝ) * Δ),
    mul_left_comm (M.w _) (14 * (n:ℝ) * Δ), ← mul_sum, delta_avg]
  unfold D
  exact le_of_eq (by ring)

theorem size_Z_pair (p : ℕ) : size (Z p) ≤ 1 := by
  match p with
  | 0 | 1 | _ + 2 => norm_num [Z, size]

private theorem size_Z_diff_pair (p q : ℕ) : size (Z p - Z q) ≤ 2 :=
  (rec_sub _ _).trans (by linarith only [size_Z_pair p, size_Z_pair q])

theorem h_coupling (n : ℕ) (v a : α) :
    size (M.h n v - M.h n a) ≤ 2 * ((n-1:ℕ) : ℝ) * M.delta v a := by
  rw [mul_assoc, ← gap_avg_pair, mul_sum, h, h, ← sum_sub_distrib]
  refine (size_sum_pair _).trans (sum_le_sum fun x _ => ?_)
  have hp : 0 ≤ M.mass x := prod_nonneg fun _ _ => M.pos _
  rw [← smul_sub, rec_smul hp, mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hp
  by_cases hh : (M.hits v x).card = (M.hits a x).card
  · rw [hh, sub_self, show size 0 = 0 by simp [size]]
    exact mul_nonneg (by norm_num) (M.gap_nonneg _ _ _)
  exact (size_Z_diff_pair _ _).trans (le_mul_of_one_le_right (by norm_num) (M.gap_one _ _ _ hh))

theorem h_coupling_rev (n : ℕ) (v a : α) :
    size (M.h n a - M.h n v) ≤ 2 * (n:ℝ) * M.delta v a := by
  have hs (x y : Coeff) : size (x - y) = size (y - x) := by
    simp only [size, Prod.fst_sub, Prod.snd_sub]
    exact congrArg₂ (· + ·) (abs_sub_comm _ _) (abs_sub_comm _ _)
  rw [hs]
  refine (M.h_coupling n v a).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le n 1)) (by norm_num)) (M.delta_nonneg _ _)

theorem h_deletion (n : ℕ) (v : α) :
    size (M.h (n+1) v - M.H n) ≤ 2 * (n:ℝ) * M.d v := by
  rw [mul_assoc, ← hits_avg_pair, mul_sum, h, Nat.add_sub_cancel, H, ← sum_sub_distrib]
  refine (size_sum_pair _).trans (sum_le_sum fun x _ => ?_)
  have hp : 0 ≤ M.mass x := prod_nonneg fun _ _ => M.pos _
  rw [← smul_sub, rec_smul hp, mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hp
  by_cases hh : (M.hits v x).card = 0
  · simp [hh, size]
  exact (size_Z_diff_pair _ _).trans (le_mul_of_one_le_right (by norm_num)
    (by exact_mod_cast (show 1 ≤ (M.hits v x).card by omega)))

end Inducibility.Model
