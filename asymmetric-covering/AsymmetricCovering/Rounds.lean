module
public import AsymmetricCovering.Drift
public import AsymmetricCovering.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace AsymmetricCovering.Board
open Finset
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V] {G : Board E V}
variable {k : ℕ} {B : ℝ}


def after (G : Board E V) : List E → Board E V
  | [] => G
  | e :: es => (after G es).nextBoard e

def mean (P : Finset E) : ℕ → (List E → ℝ) → ℝ
  | 0, f => f []
  | i+1, f => mean P i fun es => (∑ e ∈ P, f (e::es)) / P.card

omit [DecidableEq E] [DecidableEq V] in
theorem mean_linear {P : Finset E} (i : ℕ)
    (f g : List E → ℝ) (a b : ℝ) :
    mean P i (fun es => a * f es + b * g es) =
      a * mean P i f + b * mean P i g := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    rw [mean, mean, mean, ← ih]
    congr 1
    funext es
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    ring

omit [DecidableEq E] [DecidableEq V] in
theorem mean_constant {P : Finset E} (hp : 0 < (P.card : ℝ)) (i : ℕ) (a : ℝ) :
    mean P i (fun _ => a) = a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne',ih]

omit [DecidableEq E] [DecidableEq V] in
theorem mean_le {P : Finset E} (i : ℕ) (f g : List E → ℝ)
    (hle : ∀ es, f es ≤ g es) : mean P i f ≤ mean P i g := by
  induction i generalizing f g with
  | zero => exact hle []
  | succ i ih =>
    rw [mean,mean]
    exact ih _ _ fun es => div_le_div_of_nonneg_right
      (sum_le_sum fun e _ => hle (e::es)) (Nat.cast_nonneg _)

theorem Good.after_good (h : G.Good k B) (es : List E) :
    (G.after es).Good k B ∧ (G.after es).pool = G.pool ∧ (G.after es).live ⊆ G.live := by
  induction es with
  | nil => exact ⟨h,rfl,Subset.rfl⟩
  | cons e es ih => exact ⟨ih.1.next e,ih.2.1,sdiff_subset.trans ih.2.2⟩

structure Scale (G : Board E V) (k : ℕ) (B N H : ℝ) : Prop extends G.Good k B where
  posB : 0 < B
  posN : 0 < N
  poolSize : (G.pool.card : ℝ) = N*B
  cap : B ≤ H*N
  count : (G.live.card : ℝ) ≤ H*N
  large : 2*(k:ℝ) ≤ N

variable {N H : ℝ}

theorem Scale.advance (h : G.Scale k B N H) (es : List E) :
    (G.after es).Scale k B N H := by
  obtain ⟨hg,hp,hl⟩ := h.toGood.after_good es
  exact ⟨hg,h.posB,h.posN,hp ▸ h.poolSize,h.cap,
    (Nat.cast_le.mpr (card_le_card hl)).trans h.count,h.large⟩

omit [DecidableEq E] in
theorem Scale.posH (h : G.Scale k B N H) : 0 < H :=
  pos_of_mul_pos_left (h.posB.trans_le h.cap) h.posN.le

omit [DecidableEq E] in
theorem Scale.posP (h : G.Scale k B N H) : 0 < (G.pool.card : ℝ) :=
  h.poolSize.symm ▸ mul_pos h.posN h.posB

def cost (K H : ℝ) := 2 * (K^2 * H + (K+1)*K)

theorem Scale.local_energy (h : G.Scale k B N H) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (∑ e ∈ G.pool, (G.nextBoard e).energy ((d - k*d^2/N)*B)) / G.pool.card ≤
      (1 + 2*k/N) * G.energy (d*B) + H * B * cost k H := by
  have hb := h.posB
  have hn := h.posN
  have hh := h.posH
  let u := (k:ℝ)*d^2/N*B
  have ht : (G.pool.card : ℝ)*u = k*(d*B)^2 := by
    unfold u
    rw [h.poolSize]
    field_simp
  have h2 : (G.pool.card : ℝ)*u^2 ≤ (k:ℝ)^2*H*B^2 := by
    calc
      _ = (k:ℝ)^2 * (B/N) * B^2 * d^4 := by
        unfold u
        rw [h.poolSize]
        field_simp
      _ ≤ (k:ℝ)^2*H*B^2 * 1 := by
        have hm : B/N ≤ H := (div_le_iff₀ hn).mpr h.cap
        gcongr
        exact pow_le_one₀ hd.le hu
      _ = _ := mul_one _
  simp only [sub_mul d]
  rw [div_le_iff₀ h.posP]
  refine (h.toGood.energy_step (d*B) u (by positivity) ht).trans ?_
  calc
    _ ≤ (G.pool.card + 2*(k:ℝ)*B) * G.energy (d*B) +
        H*N * (2 * ((k:ℝ)^2*H*B^2 + (k+1:ℝ)*(k*B*B))) := by gcongr; exact h.count
    _ = _ := by
      rw [h.poolSize]
      unfold cost
      field_simp

def Z (G : Board E V) (K N c : ℝ) (B : ℝ) (j : ℕ) :=
  mean G.pool j fun es => (G.after es).energy (trajectory K N c j * B)

def population (G : Board E V) (j : ℕ) :=
  mean G.pool j fun es => ((G.after es).live.card : ℝ)

theorem Scale.Zstep (h : G.Scale k B N H) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (j : ℕ) :
    G.Z k N c B (j+1) ≤ (1+2*k/N) * G.Z k N c B j + H*B*cost k H := by
  have ht := trajectory_bounds (Nat.cast_nonneg _) h.posN h.large hc hc' j
  unfold Z
  rw [mean]
  let f := fun es => (G.after es).energy (trajectory k N c j * B)
  let C := H*B*cost k H
  apply le_trans (b := mean G.pool j (fun es => (1+2*k/N)*f es + 1*C))
  · apply mean_le
    intro es
    rw [one_mul, trajectory]
    have hl := (h.advance es).local_energy ht.1 ht.2.1
    rw [(h.toGood.after_good es).2.1] at hl
    exact hl
  · rw [mean_linear, mean_constant h.posP,one_mul]
end
end AsymmetricCovering.Board
