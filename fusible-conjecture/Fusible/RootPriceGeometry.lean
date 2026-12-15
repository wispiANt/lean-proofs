module

public import Fusible.CellGrade
public import Fusible.RoofWordPrice

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit

private theorem cellR_spec {y : ℚ} (fy : IsFusible y) (n : ℕ) :
    base (cellR y n) = y ∧ idx (cellR y n) = n := by
  apply Barrier.spec (y := S y)
  apply iv_of fy n le_rfl
  have hp : 0 < gapOf y / 2 ^ n := div_pos (gapOf_pos _) (by positivity)
  rw [show gapOf y / 2 ^ (n+1) = gapOf y / 2 ^ n / 2 by ring]
  linarith

/-- At the bottom reference r the canonical cell is explicit for both
successor and limit bases. Its precision resolves the entire q-grid. -/
theorem bottom_ref_head {v : ℚ} (hv : IsFusible v) (v0 : 0 < v) (n : ℕ) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-1/2^q
    r = cellR (base r) (idx r) ∧ v-1/2^i ≤ base r ∧ q ≤ hmax (base r) + idx r + 1 := by
  intro i q r
  by_cases hs : IsSucc v
  · obtain ⟨b, fb, hvb⟩ := hs
    have hb : i = hmax b+1 := by change hmax v = _; rw [hvb]; exact hmax_succ fb
    have er : r = cellR b (n+1) := by
      dsimp only [r, q]; rw [hvb, hb]; unfold cellR gapOf; ring
    have ⟨baseEq, idxEq⟩ := cellR_spec fb (n+1)
    rw [← er] at baseEq idxEq
    rw [baseEq, idxEq]
    exact ⟨er, by rw [hvb, hb]; unfold gapOf; linarith, by dsimp [q]; omega⟩
  · let b := v-1/2^q
    have fb : IsFusible b := limit_sub_grid hv v0 hs (Splits.gridF hv (by dsimp [q,i]; omega))
    have hh : q ≤ hmax b := sub_grid_unit_height hv n fb
    have er : r = cellR b 0 := by dsimp [r,cellR,b]; ring
    have ⟨baseEq, idxEq⟩ := cellR_spec fb 0
    rw [← er] at baseEq idxEq
    have hu : (1 : ℚ)/2^q ≤ 1/2^i := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show i ≤ q by dsimp [q]; omega))
    rw [baseEq, idxEq]
    exact ⟨er, by dsimp [b]; linarith, by omega⟩

/-- At a guarded bottom reference, any candidate comparison center of the
form W = P₀ - 2^-k above 3 has either the scalar word inequality or the
initial pure reference head and grid needed for the earlier-fusion test. -/
theorem bottom_center_geometry {v : ℚ} (hv : IsFusible v) (v0 : 0 < v) (v3 : v ≤ 3)
    (n k : ℕ) (hk : k ≤ hmax v + 1) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-1/2^q
    let W := r+1/2^(i+1)-1/2^k
    3 ≤ W →
    (∀ t : ℤ, cnt (4-r) t ≤ cnt (4-W) t) ∨
      (r = cellR (base r) (idx r) ∧ 2 ≤ base W ∧ base W < base r ∧
       EnxLimit.Grid W (hmax (base r) + idx r + 1)) := by
  intro i q r W w₃
  have qi : i+1 ≤ q := by dsimp [q]; omega
  by_cases high : i ≤ k
  · left
    have g3 : EnxLimit.Grid 3 k := ⟨3 * 2^k, by push_cast; field_simp⟩
    obtain ⟨z, hz⟩ := gSub g3 (Splits.gridF hv high)
    have hzpos : 0 ≤ (z : ℚ) := by
      have h : (0 : ℚ) ≤ z / 2^k := hz ▸ sub_nonneg.mpr v3
      have h' := mul_nonneg h (by positivity : (0 : ℚ) ≤ 2^k)
      simpa using h'
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hzpos
    have hc : (z.toNat : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
    apply RoofPrice.aligned_center_price (N := z.toNat) (k := k) (i := i+1) (q := q) hk qi
    · rw [hc]; dsimp only [r]; linarith
    · dsimp [W]; ring
  · right
    obtain ⟨er, lo, prec⟩ := bottom_ref_head hv v0 n
    change r = cellR (base r) (idx r) at er
    change v-1/2^i ≤ base r at lo
    change q ≤ hmax (base r) + idx r + 1 at prec
    have hpow : (1 : ℚ)/2^(k+1) ≥ 1/2^i := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hs : (1 : ℚ)/2^(k+1) = (1/2^k)/2 := by ring
    have hs' : (1 : ℚ)/2^(i+1) = (1/2^i)/2 := by ring
    have uk : (0 : ℚ) < 1/2^q := by positivity
    have ui : (0 : ℚ) < 1/2^i := by positivity
    have bw := base_spec (by linarith : 1 ≤ W)
    have b2 := bw.2.2 2 (by simpa using natCast_fusible 2) (by linarith)
    have wlt : W-1 < v-1/2^i := by dsimp only [W,r]; linarith
    have gW : EnxLimit.Grid W q := by
      have gv := Splits.gridF hv (show i ≤ q by omega)
      exact gSub (gAdd (gSub (gAdd gv (gOne q)) (gPow q q le_rfl)) (gPow (i+1) q qi))
        (gPow k q (hk.trans qi))
    exact ⟨er, b2, bw.2.1.trans_lt (wlt.trans_le lo), gUp gW prec⟩

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.bottom_center_geometry
