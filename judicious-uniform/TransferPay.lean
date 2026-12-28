module

public import TransferGrid

@[expose] public section

open Set
noncomputable section
namespace TwoColours.Cells.Quad
open Reduced

def unit (r j : ℕ) (h : ℝ) :=
  transferFactor r j * ((1-h)/(↑(r-1-j:ℕ):ℝ) * weight (r-1-1) (r-1-j-1) h)

variable {r j n scale : ℕ} {t b : Fr} {xs : List (Fr × Fr)}

/-- A checked grid supplies the transfer integral uniformly in r and h. -/
theorem integral (hj : 1 ≤ j) (hn : 1 ≤ n) (hne : n ≤ r-1-j)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (ht : (1-h)/h ≤ t.val)
    (hy : 0 ≤ move (r-1-j) h b.val)
    (ok : check n (j-1) scale t b (Fr.nat 0) xs = true) :
    unit r j h * (amount (Fr.nat 0) xs).val ≤
      transferPrimitive r j h - transferPrimitive r j (move (r-1-j) h b.val) := by
  have hc := sound hn hne hh hh' ht hy ok
  rw [show r-1-j+(j-1) = r-1-1 by omega,Fr.vnat,Nat.cast_zero,
    show move (r-1-j) h 0 = h by simp [move]] at hc
  rw [unit,mul_assoc,transferPrimitive,transferPrimitive,← mul_sub]
  exact mul_le_mul_of_nonneg_left hc (by unfold transferFactor; positivity)

/-- Discharge the payment condition of early_scan, including the case
where the transfer has already reached the atom. -/
theorem paid {C : Clock r} {Z : ℝ} {u : Prices} {p g : ℝ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (hne : n ≤ r-1-j)
    (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ Z) (ht : (1-C.h p)/C.h p ≤ t.val)
    (hu : u j p = b.val)
    (ok : check n (j-1) scale t b (Fr.nat 0) xs = true)
    (cost : g ≤ Z * (unit r j (C.h p) * (amount (Fr.nat 0) xs).val)) :
    let y := 1-(1-C.h p)*stretch r u j p
    C.h 0 < y → g ≤ Z *
      (transferPrimitive r j (C.h p) - transferPrimitive r j y) := by
  dsimp only
  rw [stretch,hu,show 1-(1-C.h p)*(1+b.val/(↑(r-1-j:ℕ):ℝ)) =
    move (r-1-j) (C.h p) b.val by unfold move; ring]
  intro hy
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hh' := sub_nonneg.mp (survival_nn C (Ioo_subset_Icc_self hp))
  have h0 := C.hpos (show (0:ℝ) ∈ Icc 0 1 by simp)
  refine cost.trans (mul_le_mul_of_nonneg_left
    (integral hj hn hne hh hh' ht (h0.trans hy).le ok) ?_)
  exact hr

end TwoColours.Cells.Quad
