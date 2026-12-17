module

public import Inducibility.Model
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Inducibility
open Finset
open scoped Classical

theorem rec_pos (x : Coeff) : 0 ≤ size x := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem rec_add (x y : Coeff) : size (x+y) ≤ size x + size y := by
  simp only [size, Prod.fst_add, Prod.snd_add]
  linarith [abs_add_le x.1 y.1, abs_add_le x.2 y.2]
theorem rec_sub (x y : Coeff) : size (x-y) ≤ size x + size y := by
  simpa [sub_eq_add_neg, size] using rec_add x (-y)
theorem rec_smul {r : ℝ} (hr : 0 ≤ r) (x : Coeff) : size (r • x) = r * size x := by
  simp [size, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_add]
theorem rec_Z (x : Coeff) : size (timesZ x) ≤ size x := by
  simp [size, timesZ]
theorem rec_W (x : Coeff) : size (timesW x) ≤ 2 * size x := by
  simp only [size, timesW, abs_neg]
  linarith [abs_sub x.1 x.2, abs_nonneg x.2]

def G (n : ℕ) (p : ℝ) := ∏ i ∈ range n, (1 - (i : ℝ)*p)
def baseline (n : ℕ) (p : ℝ) : Coeff := (G n p, F n p)
def flow (n : ℕ) (p : ℝ) (x y : Coeff) :=
  x + ((n : ℝ)*p) • timesW x + ((n.choose 2 : ℝ)*p^2) • timesZ y

theorem baseline_succ (n : ℕ) (p : ℝ) :
    baseline (n+1) p = flow n p (baseline n p) (baseline (n-1) p) := by
  have h : G n p = G (n-1) p * (1 - ((n-1 : ℕ) : ℝ)*p) := by
    cases n <;> simp [G, prod_range_succ]
  have k : G (n+1) p = G n p * (1 - (n : ℝ)*p) := prod_range_succ _ _
  have hf (m : ℕ) : F m p = (m.choose 2 : ℝ)*p*G (m-1) p := rfl
  ext <;> simp only [baseline, flow, timesW, timesZ, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hf, Nat.add_sub_cancel, k,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
  · ring
  · cases n with
    | zero => simp [Nat.choose]
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ] at h ⊢
      rw [h]
      ring

theorem rec_flow {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hn : (n : ℝ)*p ≤ 1)
    (x y : Coeff) : size (flow n p x y) ≤ size x + (n.choose 2 : ℝ)*p^2 * size y := by
  refine (rec_add _ _).trans (add_le_add ?_ ?_)
  · simp only [size, timesW, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    rw [show x.1 + (n : ℝ)*p * -x.1 = (1-n*p)*x.1 by ring,
      show x.2 + (n : ℝ)*p * (x.1-x.2) = (1-n*p)*x.2 + n*p*x.1 by ring]
    apply (add_le_add le_rfl (abs_add_le _ _)).trans
    simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn), abs_of_nonneg hp,
      Nat.abs_cast]
    nlinarith [show 0 ≤ (n:ℝ)*p*|x.2| by positivity]
  · rw [rec_smul (by positivity)]
    gcongr
    exact rec_Z _

namespace Model
variable {α : Type} [Fintype α] (M : Model α)

def Q (x : Coeff) : Coeff :=
  M.V • (2*x.1,2*x.2 - 3*x.1) + M.D • (x.1,x.2 - 3*x.1)
def residual (n : ℕ) :=
  M.H (n+1) - flow n M.p (M.H n) (M.H (n-1)) - (n.choose 2 : ℝ) • M.Q (M.H n)
def Recurrence (n : ℕ) (Δ K : ℝ) := size (M.residual n) ≤ K * (n : ℝ)^3 * Δ * M.R
def err (n : ℕ) :=
  M.H n - baseline n M.p - (n.choose 3 : ℝ) • M.Q (M.H n)

theorem rec_Q (hv : 0 ≤ M.V) (hd : 0 ≤ M.D) (x : Coeff) :
    size (M.Q x) ≤ 5 * M.R * size x := by
  refine (rec_add _ _).trans ?_
  rw [rec_smul hv, rec_smul hd, R, mul_add, add_mul]
  apply add_le_add
  · rw [mul_comm (5:ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hv
    simp only [size]
    have h := abs_sub (2*x.2) (3*x.1)
    norm_num [abs_mul] at h ⊢
    linarith [abs_nonneg x.2]
  · rw [mul_comm (5:ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd
    simp only [size]
    have h := abs_sub x.2 (3*x.1)
    norm_num [abs_mul] at h ⊢
    linarith [abs_nonneg x.2, abs_nonneg x.1]

set_option maxHeartbeats 1000000 in
theorem err_step (n : ℕ) :
    M.err (n+1) = flow n M.p (M.err n) (M.err (n-1)) + M.residual n -
    (n.choose 2 : ℝ) • M.Q (M.H (n+1) - M.H n) -
    (n.choose 3 : ℝ) • M.Q (M.H (n+1) - flow n M.p (M.H n) (M.H (n-1))) -
    ((n-1).choose 2 : ℝ) • (((n.choose 2 : ℝ)*M.p^2) • M.Q (timesZ (M.H (n-1)))) := by
  have h : (n.choose 3 : ℝ) = ((n-1).choose 2 : ℝ) + ((n-1).choose 3 : ℝ) := by
    cases n <;> simp [Nat.choose]
  unfold err residual
  rw [baseline_succ, show (n+1).choose 3 = n.choose 2 + n.choose 3 from Nat.choose_succ_succ _ _, Nat.cast_add, h]
  ext <;> simp [flow, Q, timesW, timesZ, smul_eq_mul] <;> ring

theorem rec_choose {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    (m.choose k : ℝ) ≤ (n : ℝ)^k := by
  exact_mod_cast (Nat.choose_le_pow m k).trans (Nat.pow_le_pow_left h k)

structure Regime (t : ℕ) (Δ K : ℝ) : Prop where
  hv : 0 ≤ M.V
  hd : 0 ≤ M.D
  hp : 0 ≤ M.p
  hΔ : M.p ≤ Δ
  hk : 0 ≤ K
  hr : M.R ≤ 2 * Δ * M.p
  small : (t : ℝ)*Δ ≤ 1/16
  bounded : (t : ℝ)^2*M.p ≤ 3
  norm : ∀ n ≤ t, size (M.H n) ≤ 1
  del : ∀ n < t, size (M.H (n+1) - M.H n) ≤ 2 * (n : ℝ) * M.p
  step : ∀ n < t, 2 ≤ n → M.Recurrence n Δ K

variable {t n : ℕ} {Δ K : ℝ}
theorem local_bound (a : M.Regime t Δ K) (hn : n < t) (lo : 2 ≤ n) :
    size (M.err (n+1)) ≤ size (M.err n) + 3 * M.p * size (M.err (n-1)) +
      (40*K+200) * (t : ℝ)^3 * Δ * M.R := by
  have hp := a.hp
  have hΔ := hp.trans a.hΔ
  have hk := a.hk
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have nt : (n:ℝ) ≤ t := by exact_mod_cast hn.le
  have cp : (n.choose 2 : ℝ)*M.p^2 ≤ 3*M.p := by
    rw [sq, ← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_right (rec_choose hn.le 2) hp).trans a.bounded
  have err0 : size (M.residual n) ≤ K * (t:ℝ)^3 * Δ * M.R :=
    (a.step n hn lo).trans (by gcongr)
  have force : size (M.H (n+1) - flow n M.p (M.H n) (M.H (n-1))) ≤
      (K+5)*(t:ℝ)^2 * M.R := by
    rw [show M.H (n+1) - flow n M.p (M.H n) (M.H (n-1)) =
        M.residual n + (n.choose 2 : ℝ) • M.Q (M.H n) by unfold residual; abel]
    refine (rec_add _ _).trans ?_
    rw [rec_smul (by positivity)]
    calc
      _ ≤ K * (t:ℝ)^3 * Δ * M.R + (t:ℝ)^2 * (5 * M.R * 1) := by
        have h := rec_pos (M.Q (M.H n))
        have h' := rec_pos (M.H n)
        gcongr
        · exact rec_choose hn.le _
        · exact (M.rec_Q a.hv a.hd _).trans (by gcongr; exact a.norm n hn.le)
      _ = K * (t:ℝ)^2 * (t*Δ) * M.R + 5*t^2*M.R := by ring
      _ ≤ K * (t:ℝ)^2 * 1 * M.R + 5*t^2*M.R := by gcongr; linarith [a.small]
      _ = _ := by ring
  have q (m : ℕ) (k : ℕ) (h : m ≤ t) (x : Coeff) (b : ℝ) (hx : size x ≤ b) :
      size ((m.choose k : ℝ) • M.Q x) ≤ (t:ℝ)^k * (5 * M.R * b) := by
    rw [rec_smul (by positivity)]
    exact mul_le_mul (rec_choose h _) ((M.rec_Q a.hv a.hd x).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))) (rec_pos _) (by positivity)
  have last : size (((n-1).choose 2 : ℝ) • (((n.choose 2 : ℝ)*M.p^2) •
      M.Q (timesZ (M.H (n-1))))) ≤ (t:ℝ)^2 * (3*Δ*(5*M.R*1)) := by
    rw [rec_smul (by positivity), rec_smul (by positivity)]
    have h := rec_pos (M.Q (timesZ (M.H (n-1))))
    gcongr ?_ * (?_ * ?_)
    · exact rec_choose (by omega) _
    · exact cp.trans (by gcongr; exact a.hΔ)
    · exact (M.rec_Q a.hv a.hd _).trans (mul_le_mul_of_nonneg_left
        ((rec_Z _).trans (a.norm (n-1) (by omega))) (by positivity))
  have np : (n:ℝ)*M.p ≤ 1 := by
    calc
      _ ≤ (t:ℝ)*Δ := by gcongr; exact a.hΔ
      _ ≤ _ := by linarith [a.small]
  have fl := (rec_flow hp np (M.err n) (M.err (n-1))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right cp (rec_pos _)))
  rw [err_step]
  refine (rec_sub _ _).trans ((add_le_add ((rec_sub _ _).trans
    (add_le_add ((rec_sub _ _).trans (add_le_add ((rec_add _ _).trans
    (add_le_add fl err0)) (q n 2 hn.le _ (2*(t:ℝ)*Δ) ((a.del n hn).trans
      (by gcongr; exact a.hΔ))))) (q n 3 hn.le _ _ force))) last).trans ?_)
  have r : (t:ℝ)^2*M.R ≤ 6*Δ := calc
    _ ≤ (t:ℝ)^2 * (2*Δ*M.p) := by gcongr; exact a.hr
    _ = 2*Δ*((t:ℝ)^2*M.p) := by ring
    _ ≤ 2*Δ*3 := by gcongr; exact a.bounded
    _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_left r (show 0 ≤ (K+5)*(t:ℝ)^3*M.R by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
    (show 0 ≤ (t:ℝ)^2 * Δ * M.R by positivity)
  linarith only [h₁, h₂, show 0 ≤ (K+1)*(t:ℝ)^3*Δ*M.R by positivity,
    show 0 ≤ (t:ℝ)^3*Δ*M.R by positivity]

theorem propagation (a : M.Regime t Δ K) (ht : 2 ≤ t)
    (h₁ : M.H 1 = baseline 1 M.p) (h₂ : M.H 2 = baseline 2 M.p) :
    size (M.H t - baseline t M.p - (t.choose 3 : ℝ) • M.Q (M.H t)) ≤
      (80*K+400) * (t:ℝ)^4 * Δ * M.R := by
  have hp := a.hp
  have hΔ := hp.trans a.hΔ
  have hk := a.hk
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  let L := (40*K+200) * (t:ℝ)^3 * Δ * M.R
  have hl : 0 ≤ L := by unfold L; positivity
  have b (n : ℕ) (hn : n ≤ t) (lo : 1 ≤ n) : size (M.err n) ≤ 2*n*L := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases u : n ≤ 2
      · have e : n = 1 ∨ n = 2 := by omega
        rcases e with rfl|rfl <;> norm_num [err, h₁, h₂, Nat.choose, size] <;> positivity
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have mt : m < t := hn
      have mp : (m:ℝ)*M.p ≤ 1/16 := by
        apply LE.le.trans _ a.small
        gcongr
        · exact a.hΔ
      have e : size (M.err (m-1)) ≤ 2*m*L :=
        (ih (m-1) (by omega) (by omega) (by omega)).trans (by gcongr; omega)
      refine (M.local_bound a mt (by omega)).trans ?_
      change _ + L ≤ _
      calc
        _ ≤ 2*m*L + 3*M.p*(2*m*L) + L := by
          exact add_le_add (add_le_add (ih m (by omega) mt.le (by omega))
            (mul_le_mul_of_nonneg_left e (by positivity))) le_rfl
        _ ≤ _ := by
          push_cast
          linarith only [mul_le_mul_of_nonneg_right mp hl, hl]
  exact (b t le_rfl (by omega)).trans (le_of_eq (by unfold L; ring))

def avg (f : α → Coeff) := ∑ v, M.w v • f v
def g (v : α) := M.d v - M.p
def C (n : ℕ) := M.avg fun v => M.g v • M.h n v
def moment (n : ℕ) := M.avg fun v => M.d v ^ 2 • M.h n v
def wedge (n : ℕ) : Coeff := (M.B n, M.S n - 3*M.B n)
def Ah (n : ℕ) (v : α) := ∑ i, (M.w i * M.A v i) • M.h n i

theorem avg_sub (f j : α → Coeff) :
    M.avg (fun v => f v - j v) = M.avg f - M.avg j := by
  simp [avg, smul_sub, sum_sub_distrib]
theorem avg_add (f j : α → Coeff) :
    M.avg (fun v => f v + j v) = M.avg f + M.avg j := by
  simp [avg, smul_add, sum_add_distrib]
theorem avg_smul (r : ℝ) (f : α → Coeff) :
    M.avg (fun v => r • f v) = r • M.avg f := by
  simp only [avg, smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _
theorem avg_const (x : Coeff) : M.avg (fun _ => x) = x := by
  rw [avg, ← sum_smul, M.total, one_smul]
theorem avg_scale (r : α → ℝ) (x : Coeff) :
    M.avg (fun v => r v • x) = (∑ v, M.w v * r v) • x := by
  simp [avg, mul_smul, sum_smul]
theorem avg_W (f : α → Coeff) :
    M.avg (fun v => timesW (f v)) = timesW (M.avg f) := by
  ext <;> simp [avg, timesW, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_sub,
    sum_sub_distrib]
theorem avg_Z (f : α → Coeff) :
    M.avg (fun v => timesZ (f v)) = timesZ (M.avg f) := by
  ext <;> simp [avg, timesZ, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]

theorem avg_size (f : α → Coeff) :
    size (M.avg f) ≤ ∑ v, M.w v * size (f v) := by
  simp only [avg, size, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_add, sum_add_distrib]
  apply add_le_add <;> apply (abs_sum_le_sum_abs _ _).trans <;>
    apply sum_le_sum <;> intro i hi <;> simp [abs_mul, abs_of_nonneg (M.pos i)]

theorem avg_Ah (hn : M.avg (M.h n) = M.H n) :
    M.avg (M.Ah n) = M.C n + M.p • M.H n := by
  rw [← hn, C, ← avg_smul, ← avg_add]
  unfold avg Ah
  simp only [smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← add_smul, g, sub_add_cancel, d, sum_smul, smul_sum]
  apply sum_congr rfl
  intro v _
  have hs : M.A v i = M.A i v := by
    simp [A, show M.rel v i ↔ M.rel i v from ⟨M.symm,M.symm⟩]
  rw [hs, smul_smul, smul_smul, mul_left_comm]

theorem avg_predict (hn : M.avg (M.h n) = M.H n) :
    M.avg (M.prediction n) = M.H n + (n:ℝ) • timesW (M.C n + M.p • M.H n) +
      (n.choose 2 : ℝ) • (timesZ (M.moment (n-1)) + M.D • M.wedge (n-2)) := by
  unfold prediction
  rw [avg_add, avg_add, avg_const, avg_smul, avg_W, ← avg_Ah _ hn, avg_smul,
    avg_add, avg_scale]
  unfold moment
  rw [← avg_Z]
  simp [timesZ, D, wedge, Prod.smul_mk, smul_eq_mul]
  rfl

def cErr (n : ℕ) := M.C n - ((n-1 : ℕ):ℝ) • timesW (M.V • M.H n)
def mErr (n : ℕ) := M.moment (n-1) - M.p^2 • M.H (n-1) - M.V • M.H n

set_option maxHeartbeats 1000000 in
theorem split_residual (hn : M.avg (M.h n) = M.H n)
    (hs : M.avg (M.h (n+1)) = M.H (n+1)) :
    M.residual n = M.avg (fun v => M.h (n+1) v - M.prediction n v) +
      (n:ℝ) • timesW (M.cErr n) +
      (n.choose 2 : ℝ) • (timesZ (M.mErr n) + M.D • (M.wedge (n-2) - M.wedge n)) := by
  have h : (n:ℝ)*((n-1:ℕ):ℝ) = (n.choose 2 : ℝ)*2 := by
    exact_mod_cast (Nat.choose_succ_right_eq n 1).trans (by simp) |>.symm
  rw [avg_sub, hs, avg_predict _ hn]
  have hc : (n.choose 2 : ℝ) = n*((n-1:ℕ):ℝ)/2 := by linarith
  ext <;> simp [hc, residual, cErr, mErr, Q, wedge, B, S, flow, timesW, timesZ, smul_eq_mul] <;>
    ring

structure InsertionBounds (t : ℕ) (Δ : ℝ) : Prop where
  hv : 0 ≤ M.V
  hd : 0 ≤ M.D
  hdv : ∀ v, 0 ≤ M.Dv v
  hp : 0 ≤ M.p
  hΔ : M.p ≤ Δ
  deg : ∀ v, 0 ≤ M.d v ∧ M.d v ≤ Δ
  small : (t : ℝ)*Δ ≤ 1/16
  norm : ∀ n ≤ t, size (M.H n) ≤ 1
  normh : ∀ n ≤ t, ∀ v, size (M.h n v) ≤ 1
  mean : ∀ n ≤ t, 1 ≤ n → M.avg (M.h n) = M.H n
  del : ∀ n < t, size (M.H (n+1) - M.H n) ≤ 2 * (n : ℝ) * M.p
  fix : ∀ n < t, ∀ v, size (M.h (n+1) v - M.H n) ≤ 2 * (n:ℝ)*Δ
  couple : ∀ n ≤ t, 2 ≤ n →
    ∑ v, M.w v * size (M.Ah n v - M.d v • M.h n v) ≤ 4*(n:ℝ)*M.D
  ins : ∀ n < t, 2 ≤ n → M.Insertion n Δ
  init : M.C 1 = 0
  two :
    M.C 2 = timesW (M.V • M.H 1)

theorem rec_wedge (m k : ℕ) :
    size (M.wedge m - M.wedge k) ≤ 4 * size (M.H m - M.H k) := by
  simp only [size, wedge, S, B, Prod.fst_sub, Prod.snd_sub]
  rw [show (M.H m).2 - 3*(M.H m).1 - ((M.H k).2 - 3*(M.H k).1) =
    ((M.H m).2 - (M.H k).2) - 3*((M.H m).1 - (M.H k).1) by ring]
  have h := abs_sub ((M.H m).2 - (M.H k).2) (3*((M.H m).1 - (M.H k).1))
  norm_num [abs_mul] at h
  linarith [abs_nonneg ((M.H m).2 - (M.H k).2)]

theorem rec_flip (x y : Coeff) : size (x-y) = size (y-x) := by
  simp only [size, Prod.fst_sub, Prod.snd_sub]
  rw [abs_sub_comm, abs_sub_comm x.2]

theorem rec_triangle (x y z : Coeff) :
    size (x-z) ≤ size (x-y) + size (y-z) := by
  simpa using rec_add (x-y) (y-z)

theorem rec_two_del (a : M.InsertionBounds t Δ) (lo : 2 ≤ n) (nt : n ≤ t) :
    size (M.wedge (n-2) - M.wedge n) ≤ 16*n*Δ := by
  have hp := a.hp
  refine (M.rec_wedge _ _).trans ?_
  rw [rec_flip]
  have h (m : ℕ) (l : m < n) :
      size (M.H (m+1) - M.H m) ≤ 2*n*Δ := by
    apply (a.del m (by omega)).trans
    gcongr
    · exact a.hΔ
  have h₁ := h (n-1) (by omega)
  have h₂ := h (n-2) (by omega)
  rw [show n-1+1=n by omega] at h₁
  rw [show n-2+1=n-1 by omega] at h₂
  linarith [rec_triangle (M.H n) (M.H (n-1)) (M.H (n-2))]

theorem from_centering (a : M.InsertionBounds t Δ) (lo : 2 ≤ n) (nt : n < t)
    (c : size (M.cErr n) ≤ 120 * (n:ℝ)^2 * Δ * M.R)
    (m : size (M.mErr n) ≤ 50 * (n:ℝ) * Δ * M.R) :
    M.Recurrence n Δ 326 := by
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have hΔ := a.hp.trans a.hΔ
  have hd : M.D ≤ M.R := le_add_of_nonneg_left a.hv
  unfold Recurrence
  rw [split_residual _ (a.mean n nt.le (by omega)) (a.mean _ nt (by omega))]
  refine (rec_add _ _).trans ((add_le_add ((rec_add _ _).trans (add_le_add
    ((M.avg_size _).trans (a.ins n nt lo)) le_rfl)) le_rfl).trans ?_)
  rw [rec_smul (by positivity), rec_smul (by positivity)]
  have w := M.rec_two_del a lo nt.le
  have wd := (rec_add (timesZ (M.mErr n)) (M.D • (M.wedge (n-2) - M.wedge n)))
  rw [rec_smul a.hd] at wd
  have u := wd.trans (add_le_add ((rec_Z _).trans m)
    (mul_le_mul hd w (rec_pos _) hr))
  have v := (rec_W _).trans (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))
  have e := mul_le_mul (rec_choose (le_refl n) 2) u (rec_pos _) (by positivity)
  have i := mul_le_mul_of_nonneg_left hd (show 0 ≤ 20*(n:ℝ)^3*Δ by positivity)
  linarith only [e,i,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n)]

theorem rec_abs_smul (r : ℝ) (x : Coeff) : size (r • x) = |r| * size x := by
  simp [size, smul_eq_mul, abs_mul, mul_add]
theorem rec_g (a : M.InsertionBounds t Δ) (v : α) : |M.g v| ≤ Δ := by
  rw [abs_le, g]
  constructor <;> linarith [(a.deg v).1, (a.deg v).2, a.hp, a.hΔ]

theorem rec_expect (f : α → Coeff) (u : α → ℝ) (b : ℝ)
    (h : ∀ v, size (f v) ≤ b * u v) :
    size (M.avg f) ≤ b * ∑ v, M.w v * u v := by
  apply (M.avg_size _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h _) (M.pos _)

theorem rec_center (a : M.InsertionBounds t Δ) (f : α → Coeff) :
    size (M.avg fun v => M.g v • f v) ≤ Δ * ∑ v, M.w v * size (f v) := by
  apply M.rec_expect
  intro v
  rw [rec_abs_smul]
  exact mul_le_mul_of_nonneg_right (M.rec_g a v) (rec_pos _)

def sqErr (m k : ℕ) := M.avg fun v => M.g v ^ 2 • (M.h m v - M.H k)

theorem rec_sq (a : M.InsertionBounds t Δ) (lo : 1 ≤ n) (nt : n ≤ t)
    {m : ℕ} (l : 1 ≤ m) (u : m ≤ n) (j : n ≤ m+1) :
    size (M.sqErr m n) ≤ 6*n*Δ*M.R := by
  have hΔ := a.hp.trans a.hΔ
  have hv : M.V ≤ M.R := le_add_of_nonneg_right a.hd
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 6*n*Δ))
  unfold V
  apply M.rec_expect
  intro v
  rw [rec_smul (sq_nonneg _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hp := a.hp
  have h (i : ℕ) (hi : i < n) : size (M.H i - M.H (i+1)) ≤ 2*n*Δ := by
    rw [rec_flip]
    apply (a.del i (by omega)).trans
    gcongr
    exact a.hΔ
  have h₁ := h (m-1) (by omega)
  rw [show m-1+1=m by omega] at h₁
  have h₂ : size (M.H m - M.H n) ≤ 2*n*Δ := by
    rcases u.eq_or_lt with rfl|h'
    · simp [size]; positivity
    · convert h m h' using 2
      rw [show m+1=n by omega]
  have h₃ : size (M.h m v - M.H (m-1)) ≤ 2*n*Δ := by
    have y := a.fix (m-1) (by omega) v
    rw [show m-1+1=m by omega] at y
    exact y.trans (by gcongr; omega)
  linarith only [h₁,h₂,h₃,rec_triangle (M.h m v) (M.H (m-1)) (M.H n),
    rec_triangle (M.H (m-1)) (M.H m) (M.H n)]

theorem rec_moment (a : M.InsertionBounds t Δ) (lo : 2 ≤ n) (nt : n ≤ t)
    (c : size (M.C (n-1)) ≤ 20*n*M.R) :
    size (M.mErr n) ≤ 50*n*Δ*M.R := by
  have id : M.mErr n = (2*M.p) • M.C (n-1) + M.sqErr (n-1) n := by
    have hv : M.V • M.H n = M.avg (fun v => M.g v ^ 2 • M.H n) :=
      (M.avg_scale _ _).symm
    rw [mErr, moment, hv, ← a.mean (n-1) (by omega) (by omega), C, sqErr,
      ← avg_smul, ← avg_smul, ← avg_add, ← avg_sub, ← avg_sub]
    congr 1
    funext v
    ext <;> simp [g, smul_eq_mul] <;> ring
  have hp := a.hp
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have hd := a.hp.trans a.hΔ
  rw [id]
  refine (rec_add _ _).trans ?_
  rw [rec_smul (by positivity)]
  have r := mul_le_mul (mul_le_mul_of_nonneg_left a.hΔ (by norm_num : (0:ℝ) ≤ 2))
    c (rec_pos _) (by positivity)
  linarith only [r, M.rec_sq a (by omega : 1 ≤ n) nt (by omega : 1 ≤ n-1)
    (by omega) (by omega), show 0 ≤ (n:ℝ)*Δ*M.R by positivity]

def cross (n : ℕ) := M.avg fun v => M.g v • (M.Ah n v - M.d v • M.h n v)
def pairCov (n : ℕ) := M.avg fun v => (M.d v + M.p) • M.g v ^ 2 • M.h n v
def wedgeCov (n : ℕ) := M.avg fun v => M.g v • M.Dv v • M.wedge n
def noise (n : ℕ) := M.avg fun v => M.g v • (M.h (n+1) v - M.prediction n v)

set_option maxHeartbeats 1200000 in
theorem centered_id (n : ℕ) :
    M.cErr (n+1) = M.noise n +
      (n:ℝ) • timesW (M.cross n + M.sqErr n (n+1) + M.p • M.C n) +
      (n.choose 2 : ℝ) • (timesZ (M.p^2 • M.C (n-1) + M.pairCov (n-1)) +
        M.wedgeCov (n-2)) := by
  have hv : M.V • M.H (n+1) = M.avg (fun v => M.g v ^ 2 • M.H (n+1)) :=
    (M.avg_scale _ _).symm
  have hg : M.avg (fun v => M.g v • M.H n) = 0 := by
    rw [avg_scale]
    simp [g, mul_sub, sum_sub_distrib, ← sum_mul, M.total, p]
  rw [cErr, hv, ← avg_W, ← avg_smul, ← sub_zero (_ - _), ← hg]
  unfold noise cross sqErr pairCov wedgeCov C
  rw [← avg_sub, ← avg_sub, ← avg_smul M M.p, ← avg_add, ← avg_add, ← avg_W,
    ← avg_smul M (n:ℝ), ← avg_add, ← avg_smul M (M.p^2), ← avg_add, ← avg_Z,
    ← avg_add, ← avg_smul, ← avg_add]
  congr 1
  funext v
  ext <;> simp [prediction, g, Ah, wedge, timesZ, timesW, smul_eq_mul] <;> ring

theorem rec_wedge_norm (a : M.InsertionBounds t Δ) (nt : n ≤ t) : size (M.wedge n) ≤ 4 := by
  have h := a.norm n nt
  simp only [size, wedge, S, B] at h ⊢
  have j := abs_sub (M.H n).2 (3*(M.H n).1)
  norm_num [abs_mul] at j
  linarith [abs_nonneg (M.H n).2]

theorem cov_step (a : M.InsertionBounds t Δ) (lo : 2 ≤ n) (nt : n < t)
    (c : size (M.C n) ≤ 20*(n+1)*M.R)
    (d : size (M.C (n-1)) ≤ 20*(n+1)*M.R) :
    size (M.cErr (n+1)) ≤ 120 * ((n+1:ℕ):ℝ)^2 * Δ * M.R := by
  have hp := a.hp
  have hd := hp.trans a.hΔ
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have vr : M.V ≤ M.R := le_add_of_nonneg_right a.hd
  have dr : M.D ≤ M.R := le_add_of_nonneg_left a.hv
  have sm : ((n:ℝ)+1)*Δ ≤ 1 := by
    have h : ((n:ℝ)+1) ≤ t := by exact_mod_cast nt
    linarith [mul_le_mul_of_nonneg_right h hd,a.small]
  have h₁ : size (M.noise n) ≤ 20*((n:ℝ)+1)^2*Δ*M.R := by
    refine (M.rec_center a _).trans ((mul_le_mul_of_nonneg_left (a.ins n nt lo) hd).trans ?_)
    calc
      _ ≤ Δ * (20*((n:ℝ)+1)^3 * Δ * M.R) := by gcongr <;> linarith [a.hd]
      _ = 20*((n:ℝ)+1)^2*Δ*M.R*((n+1)*Δ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) sm
  have h₂ : size (M.cross n) ≤ 4*(n+1)*Δ*M.R := by
    refine (M.rec_center a _).trans ((mul_le_mul_of_nonneg_left (a.couple n nt.le lo) hd).trans ?_)
    rw [show 4*((n:ℝ)+1)*Δ*M.R = Δ*(4*(n+1)*M.R) by ring]
    gcongr <;> linarith [a.hd]
  have h₃ := M.rec_sq a (by omega) (show n+1 ≤ t from nt) (by omega : 1 ≤ n)
    (by omega) (by omega)
  push_cast at h₃
  have h₄ : size (M.p • M.C n) ≤ Δ*(20*(n+1)*M.R) := by
    rw [rec_smul hp]
    exact mul_le_mul a.hΔ c (rec_pos _) hd
  have h₅ : size (M.p^2 • M.C (n-1)) ≤ 20*Δ*M.R := by
    rw [rec_smul (by positivity)]
    refine (mul_le_mul (pow_le_pow_left₀ hp a.hΔ 2) d (rec_pos _) (by positivity)).trans ?_
    rw [show Δ^2 * (20*((n:ℝ)+1)*M.R) = 20*Δ*M.R*((n+1)*Δ) by ring]
    exact mul_le_of_le_one_right (by positivity) sm
  have h₆ : size (M.pairCov (n-1)) ≤ 2*Δ*M.R := by
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left vr (by positivity : 0 ≤ 2*Δ))
    unfold V
    apply M.rec_expect
    intro v
    rw [rec_smul (add_nonneg (a.deg v).1 hp), rec_smul (sq_nonneg _)]
    exact mul_le_mul (by linarith [(a.deg v).2,a.hΔ])
      (mul_le_of_le_one_right (sq_nonneg _) (a.normh _ (by omega) v))
      (mul_nonneg (sq_nonneg _) (rec_pos _)) (by positivity)
  have h₇ : size (M.wedgeCov (n-2)) ≤ Δ*(4*M.R) := by
    apply (M.rec_center a _).trans
    refine mul_le_mul_of_nonneg_left (LE.le.trans ?_
      (mul_le_mul_of_nonneg_left dr (by norm_num : (0:ℝ) ≤ 4))) hd
    unfold D
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    rw [rec_smul (a.hdv _), mul_left_comm (4:ℝ), mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (M.rec_wedge_norm (n := n-2) a (by omega)) (a.hdv _)) (M.pos _)
  have mid := (rec_W _).trans (mul_le_mul_of_nonneg_left
    ((rec_add _ _).trans (add_le_add ((rec_add _ _).trans (add_le_add h₂ h₃)) h₄))
    (by norm_num : (0:ℝ) ≤ 2))
  have last := (rec_add _ _).trans (add_le_add ((rec_Z _).trans
    ((rec_add _ _).trans (add_le_add h₅ h₆))) h₇)
  rw [centered_id]
  refine (rec_add _ _).trans ((add_le_add ((rec_add _ _).trans
    (add_le_add h₁ le_rfl)) le_rfl).trans ?_)
  rw [rec_smul (by positivity), rec_smul (by positivity)]
  have r := mul_le_mul (rec_choose (Nat.le_succ n) 2) last (rec_pos _) (by positivity)
  have s := mul_le_mul (show (n:ℝ) ≤ n+1 by linarith) mid (rec_pos _) (by positivity)
  push_cast at r ⊢
  linarith only [r,s,show 0 ≤ ((n:ℝ)+1)^2 * Δ * M.R by positivity]

theorem cov_coarse (a : M.InsertionBounds t Δ) (nt : n ≤ t)
    (fine : size (M.cErr n) ≤ 120 * (n:ℝ)^2 * Δ * M.R) :
    size (M.C n) ≤ 20*n*M.R := by
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have hd := a.hp.trans a.hΔ
  have sm : (n:ℝ)*Δ ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast nt : (n:ℝ) ≤ t) hd).trans a.small
  have h : size (M.V • M.H n) ≤ M.R := by
    rw [rec_smul a.hv]
    exact (mul_le_of_le_one_right a.hv (a.norm _ nt)).trans (le_add_of_nonneg_right a.hd)
  have w := (rec_W _).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  have e := mul_le_mul (by exact_mod_cast Nat.sub_le n 1 : ((n-1:ℕ):ℝ) ≤ n)
    w (rec_pos _) (by positivity)
  have b := rec_add (M.cErr n) (((n-1:ℕ):ℝ) • timesW (M.V • M.H n))
  rw [show M.cErr n + _ = M.C n from sub_add_cancel _ _, rec_smul (by positivity)] at b
  linarith only [b,e,fine,mul_le_mul_of_nonneg_right sm (show 0 ≤ (n:ℝ)*M.R by positivity),
    show 0 ≤ (n:ℝ)*M.R by positivity]

theorem cov_fine (a : M.InsertionBounds t Δ) (nt : n ≤ t) (lo : 1 ≤ n) :
    size (M.cErr n) ≤ 120 * (n:ℝ)^2 * Δ * M.R := by
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have hd := a.hp.trans a.hΔ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n ≤ 2
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
      · norm_num [cErr,a.init,size]
        positivity
      · have h : M.cErr 2 = timesW (M.V • (M.H 1 - M.H 2)) := by
          norm_num [cErr, a.two, timesW, smul_eq_mul]
          constructor <;> ring
        have d := a.del 1 (by omega)
        norm_num at d
        rw [h]
        apply (rec_W _).trans
        rw [rec_smul a.hv,rec_flip]
        have u := mul_le_mul (show M.V ≤ M.R from le_add_of_nonneg_right a.hd)
          (d.trans (mul_le_mul_of_nonneg_left a.hΔ (by norm_num : (0:ℝ) ≤ 2)))
          (rec_pos _) hr
        push_cast
        linarith only [u,show 0 ≤ Δ*M.R by positivity]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have b (i : ℕ) (l : 1 ≤ i) (u : i ≤ m) : size (M.C i) ≤ 20*(m+1)*M.R := by
      refine (M.cov_coarse a (by omega : i ≤ t) (ih i (by omega) (by omega) l)).trans ?_
      have h : (i:ℝ) ≤ m+1 := by exact_mod_cast (show i ≤ m+1 by omega)
      gcongr
    exact M.cov_step a (by omega) nt (b _ (by omega) le_rfl) (b _ (by omega) (by omega))

theorem recurrence_of_insertion_bounds (a : M.InsertionBounds t Δ) (nt : n < t) (lo : 2 ≤ n) :
    M.Recurrence n Δ 326 := by
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  apply M.from_centering a lo nt (M.cov_fine a nt.le (by omega))
  apply M.rec_moment a lo nt.le
  exact (M.cov_coarse a (by omega : n-1 ≤ t)
    (M.cov_fine a (by omega) (by omega))).trans (by gcongr; omega)

theorem expansion (a : M.InsertionBounds t Δ) (ht : 2 ≤ t)
    (hr : M.R ≤ 2 * Δ * M.p) (hp : (t:ℝ)^2 * M.p ≤ 3)
    (h₁ : M.H 1 = baseline 1 M.p) (h₂ : M.H 2 = baseline 2 M.p) :
    size (M.H t - baseline t M.p - (t.choose 3 : ℝ) • M.Q (M.H t)) ≤
      26480 * (t:ℝ)^4 * Δ * M.R := by
  have r : M.Regime t Δ 326 := ⟨a.hv,a.hd,a.hp,a.hΔ,by norm_num,hr,a.small,hp,
    a.norm,a.del,fun _ => M.recurrence_of_insertion_bounds a⟩
  convert M.propagation r ht h₁ h₂ using 1
  ring

end Model
end Inducibility
