module

public import Fusible.TallestResidual

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open Theorem6.GridCredit
noncomputable section

/-- Inside the open grid interval immediately to the right of an occupied
grid point, each set bit of the offset buys a height unit. Each partial
sum is occupied by rounding the endpoint. -/
theorem right_grid_bits {P x : ℚ} (ih : IH P) (x1 : 1 ≤ x)
    {k : ℕ} (gx : EnxLimit.Grid x k) (d a : ℕ) (size : a < 2^d) {y : ℚ}
    (loc : y=x+(a:ℚ)/2^(k+d)) (fy : IsFusible y) (yp : y < P) :
    hmax x + pc a ≤ hmax y := by
  induction d generalizing a y with
  | zero =>
    have az : a=0 := by simpa using size
    simp [az,pc_zero,loc]
  | succ d rec =>
    let b := a/2
    let j := k+d
    let z := x+(b:ℚ)/2^j
    have bs : b < 2^d := by dsimp [b]; rw [pow_succ] at size; omega
    have gz : EnxLimit.Grid z j := gAdd (gUp gx (by dsimp [j]; omega)) ⟨(b:ℤ),by simp⟩
    have zx : x ≤ z := le_add_of_nonneg_right (by positivity)
    have bin : a = 2*b ∨ a = 2*b+1 := by dsimp [b]; omega
    have sub (e : ℕ) (ae : a=2*b+e) : y = z+(e:ℚ)*bit (j+1) := by
      rw [loc,ae]; dsimp [z,j,bit]; push_cast; ring
    rcases bin with ae | ae
    · have yz : y = z := by simpa using sub 0 (by omega)
      have pop : pc a = pc b := by simpa [ae,pc_zero] using pc_split 1 b 0 (by decide)
      rw [pop]
      exact rec b bs yz fy yp
    · have yz : y = z+bit (j+1) := by simpa using sub 1 ae
      have pop : pc a = pc b+1 := by simpa [ae,pc_one] using pc_split 1 b 1 (by decide)
      have step := Theorem6.bit_succ j
      have lo : z-bit j < y := by linarith [bit_pos j,bit_pos (j+1)]
      have hi : y < z+bit j := by linarith [bit_pos j]
      have fz := Shape.rounded fy gz (by linarith) lo hi
      have first := rec b bs (y := z) rfl fz (by linarith [bit_pos (j+1)])
      have last := aligned_height_gain ih fz (x1.trans zx) j gz (yz ▸ fy) (yz ▸ yp)
      rw [← yz] at last
      omega

/-- Every occupied point strictly inside the next grid interval is taller. -/
theorem right_grid_gain {P x y : ℚ} (ih : IH P) (x1 : 1 ≤ x)
    {k : ℕ} (gx : EnxLimit.Grid x k) (fy : IsFusible y) (xy : x < y)
    (hi : y < x+bit k) (yp : y < P) : hmax x < hmax y := by
  let d := hmax y
  have gd := gSub (Splits.gridF fy (m := k+d) (by dsimp [d]; omega))
    (gUp gx (show k ≤ k+d by omega))
  obtain ⟨z,hz⟩ := gd
  have den : (0:ℚ) < 2^(k+d) := by positivity
  have za : (z:ℚ) = (y-x)*2^(k+d) := ((eq_div_iff den.ne').mp hz).symm
  have zp : 0 < z := by exact_mod_cast (show (0:ℚ)<z by rw [za]; exact mul_pos (by linarith) den)
  have bound : (z:ℚ) < 2^d := by
    calc
      (z:ℚ) = (y-x)*2^(k+d) := za
      _ < bit k*2^(k+d) := mul_lt_mul_of_pos_right (by linarith) den
      _ = 2^d := by unfold bit; rw [pow_add]; field_simp
  have bnd : z.toNat < 2^d := by
    have hb : z < (2:ℤ)^d := by exact_mod_cast bound
    exact_mod_cast (show (z.toNat:ℤ) < (2:ℤ)^d by simpa [Int.toNat_of_nonneg zp.le] using hb)
  have h := right_grid_bits ih x1 gx d z.toNat bnd
    (y := y) (by rw [show (z.toNat:ℚ) = z by exact_mod_cast Int.toNat_of_nonneg zp.le]; linarith [hz]) fy yp
  have p := FusibleNumber.pc_pos z.toNat (by omega)
  omega

/-- If the operand lies on a grid coarser than the mate's exact denominator,
an attaining row has a strict reference price. Rolling the mate back raises
the operand by one aligned bit whenever there is room below the reference. -/
theorem price_of_coarser_operand {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (att : hmax F+1 = hmax P) (grid : EnxLimit.Grid F (hmax g-1)) :
    hmax F < hmax (ref P v n) := by
  obtain ⟨p,fp,pred⟩ := row.sg
  have pred' : g = S p := pred
  have H : hmax g = hmax p+1 := by rw [pred']; exact hmax_succ fp
  have kg : hmax g-1 = hmax p := by omega
  rw [kg] at grid
  let u := bit (hmax p+1)
  have uval : g=p+u := pred
  have up : 0 < u := bit_pos _
  have small : u < bit (hmax p) := Theorem6.bit_lt (Nat.lt_succ_self _)
  have f1 : 1 ≤ F := by linarith [row.high.1,row.band,gapOf_pos v]
  have fr := membership row.lim.1 row.iv ih
  have far := (reference_bracket row ih).1
  have rp := (descent_value row.iv).2.2.2.2
  by_cases near : ref P v n ≤ F+u
  · exact right_grid_gain ih f1 grid fr far (by linarith) rp
  have gf : gapOf F ≤ u := by
    have bound := row.coarse
    have e : hmax (S F)=hmax F+1 := hmax_succ row.split.left
    apply Theorem6.bit_le (i := hmax p+1) (j := hmax F+1)
    omega
  have raised : IsFusible (F+u) := by
    apply Shape.rounded (s := hmax p+1) (g := S F) (succ_eq row.split.left).1
      (gAdd (gUp grid (Nat.le_succ _)) (gPow _ _ le_rfl)) (by linarith)
    · change F+u-u < F+gapOf F; linarith [gapOf_pos F]
    · change F+gapOf F < F+u+u; linarith
  have gain := aligned_height_gain ih row.split.left f1 (hmax p) grid raised
    (show F+u < P by linarith)
  have original := row.split.value
  have valid := abs_lt.mp row.split.valid
  have legal : |F+u-p| < 1 := by rw [abs_lt]; constructor <;> linarith
  have value : P = (F+u+p+1)/2 := by linarith
  have cap := (Splits.fuse_lb raised fp legal value).2.1
  change hmax (F+u)+1 ≤ hmax P at cap
  change hmax F+1 ≤ hmax (F+u) at gain
  omega

/-- All grid intervals rooted at the operand end at or before the reference.
Checking the least dyadic exponent suffices. -/
def OutsideRightCell (x r : ℚ) : Prop :=
  ∀ k, EnxLimit.Grid x k → x+bit k ≤ r

private theorem price_inside_operand_cell {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (inside : ¬ OutsideRightCell F (ref P v n)) :
    hmax F < hmax (ref P v n) := by
  unfold OutsideRightCell at inside
  push Not at inside
  obtain ⟨k,grid,lt⟩ := inside
  exact right_grid_gain ih (by linarith [row.high.1,row.band,gapOf_pos v]) grid
    (membership row.lim.1 row.iv ih) (reference_bracket row ih).1 lt (descent_value row.iv).2.2.2.2

/-- The remaining height bounds after the coarser-operand and right-grid tests. -/
def PrecisionResidual : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P →
  hmax F+1 = hmax P → ¬ PriceCertificate C (ref P v n) F →
  ¬ EnxLimit.Grid F (hmax g-1) → OutsideRightCell F (ref P v n) →
  (Limit F ∧ hmax g < hmax F ∨ IsSucc F ∧ hmax g = hmax F ∧ F ≤ g ∧
    ¬ PriceCertificate C (ref P v n) g ∧ OutsideRightCell g (ref P v n)) →
  hmax F ≤ hmax (ref P v n)

theorem tallest_of_precision (rest : PrecisionResidual) : TallestResidual := by
  intro C P v F g n row ih att unc cases
  by_cases grid : EnxLimit.Grid F (hmax g-1)
  · exact (price_of_coarser_operand row ih att grid).le
  by_cases out : OutsideRightCell F (ref P v n)
  · have applyRest := rest _ _ _ _ _ _ row ih att unc grid out
    rcases cases with lim | ⟨succ,eq,fg,nc⟩
    · exact applyRest (.inl lim)
    · by_cases og : OutsideRightCell g (ref P v n)
      · exact applyRest (.inr ⟨succ,eq,fg,nc,og⟩)
      · rw [← eq]
        exact (price_inside_operand_cell (attaining_swap row att succ) ih og).le
  · exact (price_inside_operand_cell row ih out).le

theorem conj_7_1_of_precision (rest : PrecisionResidual) (x y q : ℚ) (n : ℕ)
    (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y-x
    let ℓ (n : ℕ) := y+1-m/2^n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n+1)) → IsFusible (2*q-1-x-(2-1/2^n)*m) :=
  conj_7_1_of_tallest_residual (tallest_of_precision rest) x y q n fus_x fus_y lt nmem_Ioo

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.right_grid_bits
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.right_grid_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.price_of_coarser_operand
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_of_precision
