module

public import FixedProof.Exchange.Model

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Exchange

variable {G H Ω Ψ : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [Fintype Ω] [Fintype Ψ] [Nonempty Ω] [Nonempty Ψ] [MulAction G Ω] [MulAction H Ψ]

open Last.Sc

private theorem runningMax_eq (f : ℕ → ℝ) (n : ℕ) : runningMax f n = rmax f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runningMax, rmax_succ, ih]

private theorem rmax_mono {f g : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, f i ≤ g i) : rmax f n ≤ rmax g n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [rmax_succ, rmax_succ]
    exact max_le_max (ih fun i hi => h i (hi.trans (Nat.le_succ _))) (h _ le_rfl)

/-- R18 on an independent product. Condition in each coordinate and apply
the one-parameter Doob inequality in that coordinate. -/
theorem r18 {A : ℕ → Subgroup G} {B : ℕ → Subgroup H}
    (hA : ∀ i, A (i + 1) ≤ A i) (hB : ∀ j, B (j + 1) ≤ B j)
    (g : Ω → Ψ → ℝ) (n k : ℕ) :
    (𝔼 x, 𝔼 y, (runningMax (fun i =>
      runningMax (fun j => |rectangle (A i) (B j) g x y|) k) n) ^ 2) ≤
      16 * (𝔼 x, 𝔼 y, (g x y) ^ 2) := by
  simp only [runningMax_eq]
  let Q := fun x y => rmax (fun j => |ce (B j) (g x) y|) k
  have pointwise (x : Ω) (y : Ψ) :
      rmax (fun i =>
        rmax (fun j => |rectangle (A i) (B j) g x y|) k) n ^ 2 ≤
      rmax (fun i => |ce (A i) (fun x' => Q x' y) x|) n ^ 2 := by
    change (rmax _ n) ^ 2 ≤ (rmax _ n) ^ 2
    apply pow_le_pow_left₀ (rmax_nonneg (fun _ => rmax_nonneg (fun _ => abs_nonneg _) _) _)
    apply rmax_mono
    intro i _
    have max_bound (j : ℕ) (hj : j ≤ k) :
        |rectangle (A i) (B j) g x y| ≤ ce (A i) (fun x' => Q x' y) x := by
      exact (abs_ce (H := A i) (f := fun x' => ce (B j) (g x') y) x).trans
        (ce_mono (H := A i) (fun x' => le_rmax (fun l => |ce (B l) (g x') y|) hj) x)
    refine (rmax_mono (g := fun _ => ce (A i) (fun x' => Q x' y) x) max_bound).trans ?_
    have constant (l : ℕ) :
        rmax (fun _ => ce (A i) (fun x' => Q x' y) x) l =
          ce (A i) (fun x' => Q x' y) x := by
      induction l with
      | zero => rfl
      | succ l ih => rw [rmax_succ, ih, max_self]
    rw [constant]
    exact le_abs_self _
  calc
    _ ≤ 𝔼 x, 𝔼 y, rmax (fun i => |ce (A i) (fun x' => Q x' y) x|) n ^ 2 :=
      expect_le_expect fun x _ => expect_le_expect fun y _ => pointwise x y
    _ = 𝔼 y, 𝔼 x, rmax (fun i => |ce (A i) (fun x' => Q x' y) x|) n ^ 2 :=
      expect_comm _ _ _
    _ ≤ 𝔼 y, 4 * (𝔼 x, (Q x y) ^ 2) := expect_le_expect fun y _ => doob hA _ n
    _ = 4 * (𝔼 x, 𝔼 y, (Q x y) ^ 2) := by
      rw [← mul_expect, expect_comm]
    _ ≤ 4 * (𝔼 x, 4 * (𝔼 y, (g x y) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => doob hB (g x) k) (by norm_num)
    _ = _ := by rw [← mul_expect, ← mul_assoc]; norm_num

/-- A field on a single sequence of ranks may follow any path through the
two prefix lengths, so the rectangular bound applies even if one length
increases and the other decreases along that path. -/
theorem path_max_sq {A : ℕ → Subgroup G} {B : ℕ → Subgroup H}
    (hA : ∀ i, A (i + 1) ≤ A i) (hB : ∀ j, B (j + 1) ≤ B j)
    (g : Ω → Ψ → ℝ) (u : ℕ → Ω → Ψ → ℝ) (a b : ℕ → ℕ)
    {n na nb : ℕ} (ha : ∀ i ≤ n, a i ≤ na) (hb : ∀ i ≤ n, b i ≤ nb)
    {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i ≤ n, ∀ x y, |u i x y| ≤ C * |rectangle (A (a i)) (B (b i)) g x y|) :
    (𝔼 x, 𝔼 y, (rmax (fun i => |u i x y|) n) ^ 2) ≤
      16 * C ^ 2 * (𝔼 x, 𝔼 y, (g x y) ^ 2) := by
  let P := fun x y => rmax (fun i =>
    rmax (fun j => |rectangle (A i) (B j) g x y|) nb) na
  have pointwise (x : Ω) (y : Ψ) : rmax (fun i => |u i x y|) n ≤ C * P x y := by
    have h (i : ℕ) (hi : i ≤ n) : |u i x y| ≤ C * P x y := by
      refine (hu i hi x y).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact (le_rmax (fun j => |rectangle (A (a i)) (B j) g x y|) (hb i hi)).trans
        (le_rmax (fun l => rmax (fun j => |rectangle (A l) (B j) g x y|) nb) (ha i hi))
    have k (l : ℕ) : rmax (fun _ => C * P x y) l = C * P x y := by
      induction l with
      | zero => rfl
      | succ l ih => rw [rmax_succ, ih, max_self]
    exact (rmax_mono h).trans_eq (k n)
  calc
    _ ≤ 𝔼 x, 𝔼 y, (C * P x y) ^ 2 := by
      apply expect_le_expect
      intro x _
      exact expect_le_expect fun y _ =>
        pow_le_pow_left₀ (rmax_nonneg (fun _ => abs_nonneg _) _) (pointwise x y) 2
    _ = C ^ 2 * (𝔼 x, 𝔼 y, P x y ^ 2) := by simp only [mul_pow, ← mul_expect]
    _ ≤ C ^ 2 * (16 * (𝔼 x, 𝔼 y, (g x y) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [runningMax_eq, P] using r18 hA hB g na nb) (sq_nonneg C)
    _ = _ := by ring

end Exchange
