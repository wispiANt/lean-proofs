module

public import FT.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Module Finset Real FT
open scoped Classical
namespace Width

def bracket (q x : ℝ) := (q ^ x - 1) / (q - 1)

def B (q : ℝ) (d : ℕ) (x : ℝ) :=
  ∏ i ∈ range d, bracket q (x-i) / qnum q (i+1)

variable {q x y : ℝ} {d m : ℕ}

lemma br_nat (q : ℝ) (m : ℕ) : bracket q m = qnum q m := by
  simp [bracket,qnum]

lemma br_mono (hq : 1 < q) : StrictMono (bracket q) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right (rpow_lt_rpow_of_exponent_lt hq h) _)
    (by linarith)

lemma br_pos (hq : 1 < q) (hx : 0 < x) : 0 < bracket q x := by
  simpa [bracket] using br_mono hq hx

lemma step (q : ℝ) (d : ℕ) (x : ℝ) :
    B q (d+1) x = B q d x * (bracket q (x-d) / qnum q (d+1)) :=
  prod_range_succ _ _

lemma shift (_hq : 1 < q) (d : ℕ) (x : ℝ) :
    B q (d+1) (x+1) = B q d x * (bracket q (x+1) / qnum q (d+1)) := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [step, ih, step q d x, Nat.cast_succ, add_sub_add_right_eq_sub]
    ring

lemma pascal (hq : 1 < q) (d : ℕ) (x : ℝ) :
    B q (d+1) (x+1) = q^(d+1)*B q (d+1) x + B q d x := by
  have e : bracket q (x+1) = q^(d+1)*bracket q (x-d) + qnum q (d+1) := by
    have e : q ^ (x+1) = q ^ (x-d) * q^(d+1) := by
      rw [← rpow_natCast, ← rpow_add (by linarith : 0 < q), Nat.cast_succ]
      congr 1
      ring
    unfold bracket qnum
    rw [e]
    ring
  rw [shift hq, e, step]
  have := qnum_pos hq (Nat.succ_pos d)
  field_simp

lemma pos (hq : 1 < q) (hx : (d : ℝ) ≤ x) : 0 < B q d x := by
  apply prod_pos
  intro i hi
  have : (i : ℝ) < d := by exact_mod_cast mem_range.mp hi
  exact div_pos (br_pos hq (by linarith)) (qnum_pos hq (by omega))

lemma mono (hq : 1 < q) (hd : 0 < d) (hx : (d : ℝ) ≤ x) (h : x < y) :
    B q d x < B q d y := by
  refine prod_lt_prod_of_nonempty₀ ?_ ?_ (nonempty_range_iff.mpr hd.ne')
  · intro i hi
    have : (i : ℝ) < d := by exact_mod_cast mem_range.mp hi
    exact div_pos (br_pos hq (by linarith)) (qnum_pos hq (by omega))
  · intro i _
    exact div_lt_div_of_pos_right (br_mono hq (by linarith)) (qnum_pos hq (by omega))

lemma reflect (hq : 1 < q) (hd : 0 < d) (hy : (d : ℝ) ≤ y)
    (h : B q d x ≤ B q d y) : x ≤ y :=
  le_of_not_gt fun he => (mono hq hd hy he).not_ge h

lemma diag (hq : 1 < q) (d : ℕ) : B q d d = 1 := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [Nat.cast_succ, shift hq, ih, ← Nat.cast_succ, br_nat,
      div_self (qnum_pos hq (Nat.succ_pos d)).ne', one_mul]

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
local notation "Q" => (Fintype.card K : ℝ)
local notation "N" => finrank K V

lemma count (K : Type) [Field K] [Fintype K] (h : d ≤ m) :
    B (Fintype.card K) d m = (gaussian K m d : ℝ) := by
  have hq : (1:ℝ) < Fintype.card K := by linarith [card_ge_two K]
  induction d generalizing m with
  | zero => simp [B]
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.cast_succ, shift hq, ih (by omega), ← Nat.cast_succ, br_nat, qnum, qnum,
        div_div_div_cancel_right₀ (by linarith), ← mul_div_assoc,
        div_eq_iff (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero d))).ne']
      have e := gaussian_step K (Nat.succ_pos d) h
      simp only [Nat.succ_sub_one] at e
      have hp (i : ℕ) : 1 ≤ Fintype.card K ^ i := Nat.one_le_pow i _ Fintype.card_pos
      simpa only [Nat.cast_mul,Nat.cast_sub (hp _),Nat.cast_pow,Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ℝ) e.symm

lemma total (h : d ≤ N) : B Q d N = (Fintype.card (Gr K V d) : ℝ) := by
  rw [count K h, card_gr_gaussian]

lemma inverse (hq : 1 < q) (_hd : 0 < d) (hm : d ≤ m) (hx : 1 ≤ x)
    (hy : x ≤ B q d m) : ∃ w : ℝ, ↑d ≤ w ∧ w ≤ ↑m ∧ B q d w = x := by
  have hc : Continuous (B q d) := by
    unfold B bracket
    simp_rw [rpow_def_of_pos (by linarith : 0 < q)]
    apply continuous_finsetProd
    intro i _
    exact (continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).sub continuous_const |>.div_const _ |>.div_const _
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (show (d:ℝ) ≤ m by exact_mod_cast hm)
    hc.continuousOn (show x ∈ Set.Icc (B q d d) (B q d m) by rw [diag hq]; exact ⟨hx,hy⟩)
  exact ⟨w,hw.1,hw.2,he⟩

end Width
