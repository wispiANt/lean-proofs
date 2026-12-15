module

public import Fusible.SaturatedGrid

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- One unit of the coarse grid buys a further binary digit of precision.
The anchor is the first coarse grid point strictly above z-1. -/
theorem refine_occupied_tail {A R : ℚ} {t d : ℕ} (tp : 1 ≤ t) (td : t ≤ d)
    (overlap : A ≤ R-1+bit t)
    (coarse : ∀ a, A ≤ a → EnxLimit.Grid a t → IsFusible a)
    (fine : ∀ b, R ≤ b → EnxLimit.Grid b d → IsFusible b)
    {z : ℚ} (lo : R+bit t ≤ z) (gz : EnxLimit.Grid z (d+1)) : IsFusible z := by
  let D : ℚ := 2^t
  let I : ℤ := ⌊(z-1)*D⌋+1
  let a : ℚ := I/D
  let b : ℚ := 2*z-1-a
  have dp : 0 < D := by dsimp [D]; positivity
  have al : z-1 < a := (lt_div_iff₀ dp).mpr (by simp [I])
  have au : a ≤ z-1+bit t := by
    apply (div_le_iff₀ dp).mpr
    dsimp only [I]; push_cast
    change (⌊(z-1)*D⌋:ℚ)+1 ≤ (z-1+1/D)*D
    rw [add_mul,one_div_mul_cancel dp.ne']
    linarith [Int.floor_le ((z-1)*D)]
  have ga : EnxLimit.Grid a t := ⟨I,rfl⟩
  have fa := coarse a (by linarith) ga
  have double : EnxLimit.Grid (2*z) d := by
    obtain ⟨J,hJ⟩ := gz
    exact ⟨J,by rw [hJ,pow_succ]; ring⟩
  have fb := fine b (by dsimp [b]; linarith) (gSub (gSub double (gOne d)) (gUp ga td))
  have small : bit t ≤ 1/2 := Theorem6.bit_le tp
  have leg : |a-b| < 1 := by rw [abs_lt]; dsimp [b]; constructor <;> linarith
  convert IsFusible.fuse _ _ fa fb leg using 1; dsimp [b]; ring

/-- Each shift by 1/2048 above the first reference guarantees an additional
digit of precision, with no outer bound on the shift. -/
theorem saturated_growing_grid (m : ℕ) {z : ℚ} (lo : 6145/2048+(m:ℚ)/2048 ≤ z)
    (gz : EnxLimit.Grid z (hmax (6145/2048)+1+m)) : IsFusible z := by
  induction m generalizing z with
  | zero => exact saturated_above_first_reference (by simpa using lo) (by simpa using gz)
  | succ m rec =>
    apply refine_occupied_tail (t := 11) (d := hmax (6145/2048)+1+m) (by decide)
      (by have := first_ref_height_lower; omega)
      (R := 6145/2048+(m:ℚ)/2048) (A := 2049/1024)
      (by have hm := Nat.cast_nonneg (α := ℚ) m; norm_num [bit]; linarith)
      (fun _ hl g => coarse_above_two_succ hl g) (fun _ hb g => rec hb g) _ gz
    push_cast at lo; norm_num [bit]; linarith

theorem reference_within_coarse_tick {v q : ℚ} {n : ℕ} (iv : InIv v (S v) q n) (hi : 3073/1024 ≤ q) :
    q-1/2048 ≤ ref q v n := by
  have two := Band.base_ge_two iv (by linarith)
  have vb := Band.base_add_one_le iv
  have s2 : S 2 = (2049/1024:ℚ) := Theorem6.LemmaT.S_two
  have eq : S v-v = gapOf v := by dsimp only [S]; ring
  obtain ⟨lo,hu⟩ := iv.2.2.2.2
  rw [eq] at lo hu
  have div := div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)
  have vt : 2 < v := by
    rcases two.eq_or_lt with e | e
    · subst v; rw [s2] at hu; linarith
    · exact e
  have base : 2049/1024 ≤ v := by
    rw [← s2]; by_contra! bad; exact (succ_eq Band.two_limit'.1).2 _ iv.1 ⟨vt,bad⟩
  let D : ℚ := 2048
  let i : ℤ := ⌊v*D⌋+1
  let a : ℚ := i/D
  have al : v < a := (lt_div_iff₀ (by norm_num [D] : 0<D)).mpr (by simp [i])
  have au : a ≤ v+1/2048 := by
    apply (div_le_iff₀ (by norm_num [D] : 0<D)).mpr
    dsimp only [i,D]; push_cast
    linarith [Int.floor_le (v*2048)]
  have fa := coarse_above_two_succ (base.trans al.le) (show EnxLimit.Grid a 11 from ⟨i,by norm_num [a,D]⟩)
  have sa : S v ≤ a := by by_contra! bad; exact (succ_eq iv.1).2 _ fa ⟨al,bad⟩
  have val : ref q v n = 2*q-1-v-2*gapOf v+gapOf v/2^n := by
    unfold ref partner; rw [eq]; ring
  dsimp only [S] at sa lo
  linarith

theorem conj_7_1_growing_grid {x y q : ℚ} {n d : ℕ} (iv : InIv x y q n)
    (m : ℕ) (lo : 6146/2048+(m:ℚ)/2048 ≤ q)
    (grid : EnxLimit.Grid q d) (precision : d ≤ hmax (6145/2048)+2+m) :
    IsFusible (partner x y q n) := by
  have sy : y = S x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst y
  rcases partner_grid_or_fusible (d := hmax (6145/2048)+1+m) iv (gUp grid (by omega)) with gr | f
  · have dist := reference_within_coarse_tick iv (by have := Nat.cast_nonneg (α := ℚ) m; linarith)
    exact saturated_growing_grid m (by linarith) gr
  · exact f

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.refine_occupied_tail
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.saturated_growing_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_growing_grid
