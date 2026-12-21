module

public import DebSokal.Reversed.Quadratic.Residual
public import DebSokal.Reversed.Checks.Mixed
public import DebSokal.Reversed.Checks.Quadratic

/-!
# Combining the quadratic and mixed terms

Use the cubic mark estimate to cancel the marked contribution in the verified residual. If
the sum of reciprocal root magnitudes is at most the list length `n`, the evaluation of
`(n + 1) D20 + D11` is nonnegative on ordered columns.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
namespace Charge
set_option maxHeartbeats 2500000

lemma combine {R B X M : Quad} {n t : ℝ} (hn : 0 ≤ n) (ht : t+2 ≤ 3*(n+1))
    (hr : Positive R) (hb : Positive B)
    (hp : Positive ((3:ℝ) • X + (2:ℝ) • B + M))
    (hm : Positive (t • B - M)) :
    Positive ((n+1) • (R+B) + X) := by
  have h := (((hp.add hm).add (hb.mul (sub_nonneg.mpr ht))).add
    (hr.mul (by positivity : 0 ≤ 3*(n+1))))
  have e : (3:ℝ) • X + (2:ℝ) • B + M + (t • B - M) +
      (3*(n+1)-(t+2)) • B + (3*(n+1)) • R =
      (3:ℝ) • ((n+1) • (R+B) + X) := by
    funext i j k l
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [e] at h
  have g := h.mul (by norm_num : (0:ℝ) ≤ 3⁻¹)
  rwa [← mul_smul,inv_mul_cancel₀ (by norm_num : (3:ℝ) ≠ 0),one_smul] at g

lemma weighted (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) {n : ℝ}
    (hn : 0 ≤ n) (ht : cost l + 2 ≤ 3*(n+1)) :
    Positive ((n+1) • iter l (run tab20 []) 0 0 0 0 +
      iter l (run tab11 []) 0 0 0 0) := by
  obtain ⟨hr,hf⟩ := certify short20 tiny2 pass20
  have hc : Cone (Q (run pay2 [])) := .square hf
  have h := delta_pos.iterating l hl 0 0 0 0
  rw [value_delta,iter_add,iter_add,iter_mul,iter_mul] at h
  rw [decompose tab20 pay2,iter_add]
  exact combine hn ht (hr.iterating l hl 0 0 0 0) (hc.iter_pos l hl) h (hc.mark l hl)

end Charge

/-- The part multiplying t²(n+1) is nonnegative under a bound on the
sum of reciprocal root magnitudes. This uses no restriction on gaps. -/
theorem paid20 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    (hs : (l.map (fun a => a⁻¹)).sum ≤ (l.length : ℝ)) :
    Positive ((((l.length:ℝ)+1) • eval (frame l) D20) + eval (frame l) D11) := by
  change Positive (((l.length:ℝ)+1) • run tab20 l 0 0 0 0 + run tab11 l 0 0 0 0)
  rw [follow short20 go20 l,follow short11 go11 l]
  apply Charge.weighted l.reverse (by simpa only [List.mem_reverse] using hl) (Nat.cast_nonneg _)
  rw [Charge.cost,List.length_reverse,List.map_reverse,List.sum_reverse]
  linarith [Nat.cast_nonneg (α:=ℝ) l.length]

end DebSokal.Four
