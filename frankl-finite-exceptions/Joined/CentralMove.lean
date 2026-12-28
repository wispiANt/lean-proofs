module

public import Joined.Last.Avg
public import Joined.MovedLabels

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem central_card {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) :
    (b.rank 0).card = b.m.choose b.K * b.N.choose b.g := by
  have heq : b.rank 0 = Last.slice a.n b.m a.d b.K := by
    ext X
    rw [Split.rank, mem_filter, Window.mem_slice, Last.mem_slice]
    change X.card = a.d ∧ (prefixCount b.m X : ℤ) - b.K = 0 ↔
      X.card = a.d ∧ prefixCount b.m X = b.K
    omega
  rw [heq, Last.card_slice hm hK]
  rfl

/-- Moving the cut one label to the right changes the central atom by
a factor at most exp(2/r). This one-sided bound also covers empty atoms. -/
theorem central_atom_move_step (a : Parameters) (m K : ℕ) (hr : 2 ≤ a.r)
    (hK : K ≤ a.d) (hsize : a.r * K ≤ m) (hm : m + 1 ≤ a.n) :
    (⟨m + 1, K⟩ : Split a).W 0 ≤
      Real.exp (2 / (a.r : ℝ)) * (⟨m, K⟩ : Split a).W 0 := by
  let b : Split a := ⟨m, K⟩
  let b' : Split a := ⟨m + 1, K⟩
  let R : ℝ := a.r
  have hR : 0 < R := by unfold R; exact_mod_cast (show 0 < a.r by omega)
  have h2K : 2 * K ≤ m := (Nat.mul_le_mul_right K hr).trans hsize
  have hk_m : K ≤ m + 1 := by omega
  have hden : 0 < (m : ℝ) + 1 - K := by
    exact sub_pos.mpr (by exact_mod_cast (show K < m + 1 by omega))
  have hrk : R * (K : ℝ) ≤ m := by unfold R; exact_mod_cast hsize
  have hKreal : 2 * (K : ℝ) ≤ m := by exact_mod_cast h2K
  have hfactor : (m : ℝ) + 1 ≤ (1 + 2 / R) * ((m : ℝ) + 1 - K) := by
    have hh : (K : ℝ) ≤ 2 / R * ((m : ℝ) + 1 - K) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hR).mpr
      linarith only [hrk, hKreal]
    linarith only [hh]
  have hchoose : ((m + 1).choose K : ℝ) ≤ Real.exp (2 / R) * (m.choose K : ℝ) := by
    apply le_of_mul_le_mul_right _ hden
    have he := Nat.choose_mul_succ_eq m K
    have he' : ((m + 1).choose K : ℝ) * ((m : ℝ) + 1 - K) =
        (m.choose K : ℝ) * ((m : ℝ) + 1) := by
      have hCast := congrArg (fun x : ℕ => (x : ℝ)) he.symm
      simpa only [Nat.cast_mul, Nat.cast_sub hk_m, Nat.cast_add, Nat.cast_one] using hCast
    rw [he']
    calc
      _ ≤ (m.choose K : ℝ) * ((1 + 2 / R) * ((m : ℝ) + 1 - K)) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ ≤ (m.choose K : ℝ) * (Real.exp (2 / R) * ((m : ℝ) + 1 - K)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (2 / R)) hden.le)
          (by positivity)
      _ = _ := by ring
  have hN : b'.N ≤ b.N := by unfold b b' Split.N; dsimp; omega
  change b'.W 0 ≤ Real.exp (2 / R) * b.W 0
  rw [Split.W, Split.W, central_card b' hm hK, central_card b (show m ≤ a.n by omega) hK, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  change ((m + 1).choose K : ℝ) * (b'.N.choose b.g : ℝ) ≤
    Real.exp (2 / R) * ((m.choose K : ℝ) * b.N.choose b.g)
  calc
    _ ≤ (Real.exp (2 / R) * (m.choose K : ℝ)) * (b.N.choose b.g : ℝ) :=
      mul_le_mul hchoose (by exact_mod_cast Nat.choose_le_choose b.g hN) (by positivity) (by positivity)
    _ = _ := by ring

/-- The step bound iterates from any earlier split in the moved interval. -/
theorem central_atom_move_many (a : Parameters) (m K d : ℕ) (hr : 2 ≤ a.r)
    (hK : K ≤ a.d) (hsize : a.r * K ≤ m) (hm : m + d ≤ a.n) :
    (⟨m + d, K⟩ : Split a).W 0 ≤
      Real.exp ((d : ℝ) * (2 / a.r)) * (⟨m, K⟩ : Split a).W 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := central_atom_move_step a (m + d) K hr hK (by omega)
      (by omega : m + d + 1 ≤ a.n)
    have hold := ih (by omega)
    rw [Nat.add_succ]
    calc
      _ ≤ _ := hstep
      _ ≤ Real.exp (2 / (a.r : ℝ)) *
          (Real.exp ((d : ℝ) * (2 / a.r)) * (⟨m, K⟩ : Split a).W 0) :=
        mul_le_mul_of_nonneg_left hold (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        push_cast
        ring_nf

/-- The quantitative gain in (23.1), with an explicit universal factor
when at most r/2 labels are moved. -/
theorem dense_boundary_shift_gain (a : Parameters) (K moved : ℕ) (D : Family a.n)
    (hD : D ⊆ Window.slice a.n a.d) (hsize : (block a K).card ≤ D.card)
    (hr : 2 ≤ a.r) (hu : 0 ≤ a.u) (hK : K ≤ a.d)
    (hwidth : width a K + moved ≤ a.n) (hmoved : 2 * moved ≤ a.r) :
    let b : Split a := ⟨width a K + moved, K⟩
    b.lowerMissing D 0 + (moved : ℝ) * (b.W 0 / (Real.exp 1 * a.r)) ≤ b.upper D 0 := by
  let b : Split a := ⟨width a K + moved, K⟩
  let R : ℝ := a.r
  have hR : 0 < R := by unfold R; exact_mod_cast (show 0 < a.r by omega)
  apply moved_boundary_gain a K moved D hD hsize hwidth (b.W 0 / (Real.exp 1 * R))
  intro i
  let v : Split a := ⟨width a K + i, K⟩
  let d := moved - i.val
  have hi := i.isLt
  have hd : v.m + d = b.m := by dsimp [v, d, b]; omega
  have hs : a.r * K ≤ v.m := by unfold v width; dsimp; omega
  have ha := central_atom_move_many a v.m K d hr hK hs (by rw [hd]; exact hwidth)
  have heq : (⟨v.m + d, K⟩ : Split a) = b := by
    change (⟨v.m + d, K⟩ : Split a) = ⟨b.m, K⟩
    rw [hd]
  rw [heq] at ha
  have hdR : (d : ℝ) * (2 / R) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hR]
    unfold R
    exact_mod_cast (show d * 2 ≤ a.r by dsimp [d]; omega)
  have hvW : 0 ≤ v.W 0 := by unfold Split.W; positivity
  have hW : b.W 0 ≤ Real.exp 1 * v.W 0 :=
    ha.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdR) hvW)
  have hN : 0 < (v.N : ℝ) := by
    have hv : v.m < a.n := by dsimp [v]; omega
    exact_mod_cast Nat.sub_pos_of_lt hv
  have hpop : v.N ≤ a.r * v.g := by
    have hrd : a.n ≤ a.r * a.d := by
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    have hsum : a.r * K + a.r * v.g = a.r * a.d := by
      rw [← Nat.mul_add]
      congr 1
      exact Nat.add_sub_of_le hK
    unfold Split.N
    omega
  have hrate : 1 / R ≤ (v.g : ℝ) / v.N := by
    apply (div_le_div_iff₀ hR hN).mpr
    rw [one_mul, mul_comm]
    unfold R
    exact_mod_cast hpop
  change b.W 0 / (Real.exp 1 * R) ≤ (v.g : ℝ) / v.N * v.W 0
  rw [← div_div]
  have hW' : b.W 0 / Real.exp 1 ≤ v.W 0 :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hW)
  calc
    _ ≤ v.W 0 / R := div_le_div_of_nonneg_right hW' hR.le
    _ = (1 / R) * v.W 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate hvW

end WindowRanks
