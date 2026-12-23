module
public import FourHoles.Sharp.Profile
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} (d : Drawing n)

theorem betweenPacket {a b c z} (ab : a < b) (bc : b < c) (cz : c < z) (zn : z < n) :
    BetweenSigns (d.up a b c) (d.up a b z) (d.up a c z) ∧
    BetweenSigns (d.up a b c) (d.up a c z) (d.up b c z) :=
  packet _ _ _ _ (d.sorted ab (by omega)) (d.sorted bc (by omega)) (d.sorted cz zn)

theorem smallMark {a b c} (ab : a < b) (bc : b < c) (cn : c < n) (h : c ≤ 6)
    (p : d.red a ↔ d.red b) (q : d.red b ↔ d.red c) :
    d.marked a b c ∨ ∃ i ∈ [1,2,3,4,5], a < i ∧ i < c ∧ i ≠ b ∧ d.block a b c i := by
  rcases d.markOrBlock ab bc cn p q with m|⟨i,u,v,w,g⟩
  · exact .inl m
  exact .inr ⟨i,by simp; omega,u,v,w,g⟩

set_option maxHeartbeats 3000000
theorem noFlatColor (h : 5 ≤ n) :
    ¬ (∀ i < 5, d.red i ↔ d.red 0) := by
  intro mono
  have r1 := mono 1 (by decide)
  have r2 := mono 2 (by decide)
  have r3 := mono 3 (by decide)
  have r4 := mono 4 (by decide)
  clear mono
  have betweenPacket0123 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have noDiagonal0123 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have changes0123 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have betweenPacket0124 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have noDiagonal0124 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have changes0124 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have betweenPacket0134 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal0134 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes0134 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have betweenPacket0234 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal0234 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes0234 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have betweenPacket1234 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal1234 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes1234 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have m012 := smallMark d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < n) (by decide)
    (by grind only) (by grind only)
  have m013 := smallMark d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < n) (by decide)
    (by grind only) (by grind only)
  have m014 := smallMark d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m023 := smallMark d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < n) (by decide)
    (by grind only) (by grind only)
  have m024 := smallMark d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m034 := smallMark d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m123 := smallMark d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n) (by decide)
    (by grind only) (by grind only)
  have m124 := smallMark d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m134 := smallMark d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m234 := smallMark d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  simp [BetweenSigns,or_and_right,exists_or] at *
  grind (splits := 40) only

theorem hasPair (h : 7 ≤ n) :
    ∃ i j, i < j ∧ j < n ∧ (d.red i ↔ d.red j) ∧ ¬hidden d i j := by
  by_contra bad
  have adj : ∀ i, i+1 < n → ¬(d.red i ↔ d.red (i+1)) := by
    intro i hi col
    apply bad
    refine ⟨i,i+1,by omega,hi,col,?_⟩
    rintro ⟨k,a,b,_⟩
    omega
  have skip : ∀ i, i+2 < n → d.up i (i+1) (i+2) := by
    intro i hi
    have p := adj i (by omega)
    have q := adj (i+1) hi
    by_contra miss
    apply bad
    refine ⟨i,i+2,by omega,hi,by grind only,?_⟩
    rintro ⟨k,a,b,u⟩
    rw [show k = i+1 by omega] at u
    exact miss u

  have r0 := adj 0 (by omega)
  have r1 := adj 1 (by omega)
  have r2 := adj 2 (by omega)
  have r3 := adj 3 (by omega)
  have r4 := adj 4 (by omega)
  have r5 := adj 5 (by omega)
  have u0 := skip 0 (by omega)
  have u1 := skip 1 (by omega)
  have u2 := skip 2 (by omega)
  have u3 := skip 3 (by omega)
  have u4 := skip 4 (by omega)
  clear adj skip bad
  have betweenPacket0123 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have noDiagonal0123 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have changes0123 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < n)
  have betweenPacket0124 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have noDiagonal0124 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have changes0124 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < n)
  have betweenPacket0125 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < n)
  have noDiagonal0125 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < n)
  have changes0125 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < n)
  have betweenPacket0126 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 6) (by omega : 6 < n)
  have noDiagonal0126 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 6) (by omega : 6 < n)
  have changes0126 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 2) (by omega : 2 < 6) (by omega : 6 < n)
  have betweenPacket0134 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal0134 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes0134 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have betweenPacket0135 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have noDiagonal0135 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have changes0135 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have betweenPacket0136 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have noDiagonal0136 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have changes0136 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have betweenPacket0145 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal0145 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes0145 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket0146 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal0146 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes0146 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket0156 := betweenPacket d (by omega : 0 < 1) (by omega : 1 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal0156 := Drawing.noDiagonal d (by omega : 0 < 1) (by omega : 1 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes0156 := Drawing.changes d (by omega : 0 < 1) (by omega : 1 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket0234 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal0234 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes0234 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have betweenPacket0235 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have noDiagonal0235 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have changes0235 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have betweenPacket0236 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have noDiagonal0236 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have changes0236 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have betweenPacket0245 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal0245 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes0245 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket0246 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal0246 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes0246 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket0256 := betweenPacket d (by omega : 0 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal0256 := Drawing.noDiagonal d (by omega : 0 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes0256 := Drawing.changes d (by omega : 0 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket0345 := betweenPacket d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal0345 := Drawing.noDiagonal d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes0345 := Drawing.changes d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket0346 := betweenPacket d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal0346 := Drawing.noDiagonal d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes0346 := Drawing.changes d (by omega : 0 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket0356 := betweenPacket d (by omega : 0 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal0356 := Drawing.noDiagonal d (by omega : 0 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes0356 := Drawing.changes d (by omega : 0 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket0456 := betweenPacket d (by omega : 0 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal0456 := Drawing.noDiagonal d (by omega : 0 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes0456 := Drawing.changes d (by omega : 0 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket1234 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have noDiagonal1234 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have changes1234 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < n)
  have betweenPacket1235 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have noDiagonal1235 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have changes1235 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < n)
  have betweenPacket1236 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have noDiagonal1236 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have changes1236 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 3) (by omega : 3 < 6) (by omega : 6 < n)
  have betweenPacket1245 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal1245 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes1245 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket1246 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal1246 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes1246 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket1256 := betweenPacket d (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal1256 := Drawing.noDiagonal d (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes1256 := Drawing.changes d (by omega : 1 < 2) (by omega : 2 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket1345 := betweenPacket d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal1345 := Drawing.noDiagonal d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes1345 := Drawing.changes d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket1346 := betweenPacket d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal1346 := Drawing.noDiagonal d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes1346 := Drawing.changes d (by omega : 1 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket1356 := betweenPacket d (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal1356 := Drawing.noDiagonal d (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes1356 := Drawing.changes d (by omega : 1 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket1456 := betweenPacket d (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal1456 := Drawing.noDiagonal d (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes1456 := Drawing.changes d (by omega : 1 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket2345 := betweenPacket d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have noDiagonal2345 := Drawing.noDiagonal d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have changes2345 := Drawing.changes d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < n)
  have betweenPacket2346 := betweenPacket d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have noDiagonal2346 := Drawing.noDiagonal d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have changes2346 := Drawing.changes d (by omega : 2 < 3) (by omega : 3 < 4) (by omega : 4 < 6) (by omega : 6 < n)
  have betweenPacket2356 := betweenPacket d (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal2356 := Drawing.noDiagonal d (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes2356 := Drawing.changes d (by omega : 2 < 3) (by omega : 3 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket2456 := betweenPacket d (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal2456 := Drawing.noDiagonal d (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes2456 := Drawing.changes d (by omega : 2 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have betweenPacket3456 := betweenPacket d (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have noDiagonal3456 := Drawing.noDiagonal d (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have changes3456 := Drawing.changes d (by omega : 3 < 4) (by omega : 4 < 5) (by omega : 5 < 6) (by omega : 6 < n)
  have m024 := smallMark d (by omega : 0 < 2) (by omega : 2 < 4) (by omega : 4 < n) (by decide)
    (by grind only) (by grind only)
  have m046 := smallMark d (by omega : 0 < 4) (by omega : 4 < 6) (by omega : 6 < n) (by decide)
    (by grind only) (by grind only)
  simp only [BetweenSigns,List.mem_cons,List.not_mem_nil,or_false] at *
  grind only
end FourHoles.CornerGeometry
