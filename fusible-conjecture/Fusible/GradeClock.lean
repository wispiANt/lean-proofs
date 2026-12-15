module

public import Fusible.CellSync

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

private def triangular : ℕ → ℕ
  | 0 => 0
  | n+1 => triangular n + (n+1)

private theorem triangular_mono : Monotone triangular := by
  apply monotone_nat_of_le_succ
  intro n
  simp [triangular]

private theorem triangular_twice (n : ℕ) : 2*triangular n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangular,Nat.mul_add,ih]; ring

/-- Precision is fixed and the index rises at a successor. Precision rises
strictly at a limit. The triangular count bounds the full itinerary. -/
private theorem itinerary_triangle {C : ℕ} (hC : 1 ≤ C) {y : ℚ} {n d j l : ℕ} (w : CellItinerary C y n d j l) :
    triangular (hmax y+n)+n+d ≤ triangular j := by
  induction w with
  | gate n =>
    rw [show hmax ((C:ℚ)-1)+1+n = hmax ((C:ℚ)-1)+n+1 by omega,triangular]
    omega
  | @succ b n d j l fb lo tail ih =>
    have h : hmax (S b) = hmax b+1 := hmax_succ fb
    rw [h,show hmax b+1+n = hmax b+(n+1) by omega]
    omega
  | @lim y n d j l fy ns lo tail ih =>
    let M := hmax y+n+1
    have c1 : (1:ℚ) ≤ C := by exact_mod_cast hC
    have pos : 0 < y := by change (C:ℚ)-1 ≤ y-bit M at lo; linarith [Theorem6.bit_pos M]
    have gz := limit_sub_grid fy pos ns (Splits.gridF fy (show hmax y ≤ M by dsimp [M]; omega))
    have hb := sub_grid_unit_height fy n gz
    change M ≤ hmax (y-bit M) at hb
    have score := triangular_mono hb
    rw [show triangular M = triangular (hmax y+n)+M by rfl] at score
    change triangular (hmax (y-bit M)+0)+0+d ≤ triangular j at ih
    simp only [Nat.add_zero] at ih
    dsimp [M] at *
    omega

theorem grade_unique {C i j : ℕ} (h : Dp C i = Dp C j) : i = j := by
  have e : bit i = bit j := by unfold Dp at h; unfold bit; linarith
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (ne_of_gt (Theorem6.bit_lt lt) e).elim
  · exact eq
  · exact (ne_of_lt (Theorem6.bit_lt gt) e).elim

/-- An arbitrary first drop to a pure grade has duration at most its initial
grid exponent plus the triangular number of its landing grade. No induction
hypothesis on heights or conjectural price enters the bound. -/
theorem pure_drop_duration {C : ℕ} (hC : 2 ≤ C) {x : ℚ} {d j k : ℕ}
    (drop : DropC C x d (Dp C j)) (grid : EnxLimit.Grid x k) :
    2*d ≤ 2*k + j*(j+1) := by
  suffices bound : ∀ {x z : ℚ} {d}, DropC (C:ℚ) x d z → ∀ k, EnxLimit.Grid x k →
      z = Dp C j → d ≤ k+triangular j by
    have h := bound drop k grid rfl
    have := triangular_twice j
    omega
  intro x z d path
  induction path with
  | here => intros; omega
  | @step x d z above rest rec =>
    intro k grid zgrade
    by_cases edge : Bottom x
    · obtain ⟨a,b,n,iv,xe⟩ := edge
      have c1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
      have ba := Barrier.spec iv
      have ga := (base_spec (c1.trans above)).2.2 _ (predC_fusible (show 1 ≤ C by omega)) (by linarith)
      rw [ba.1] at ga
      have xy : x = cellR a n := by
        have e := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
        rw [xe,e]; unfold edge cellR gapOf; ring
      obtain ⟨D,J,l,walk⟩ := counted_itinerary (show 1 ≤ C by omega) iv.1 ga n
      have same := dropC_unique (.step above rest) (xy.symm ▸ walk.to_drop (by omega))
      have jEq := grade_unique (same.2.symm.trans zgrade)
      have bound := itinerary_triangle (by omega) walk
      rw [jEq] at bound
      have duration := same.1
      omega
    · have x2 : 2 ≤ x := (show (2:ℚ) ≤ C by exact_mod_cast hC).trans above
      obtain ⟨smaller,_,next,_⟩ := StrictProof.stripTick x2 edge grid
      have := rec (k-1) next zgrade
      omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_drop_duration
