module

public import Chord.Cover
public import Chord.ChordNegativeECTailUse

@[expose] public section

open Set
namespace Chord.AnalyticKernel

structure TailBand where
  lo : ℚ
  hi : ℚ

namespace TailBand

def rect (b : TailBand) : Tile := ⟨0,1/16,b.lo,b.hi,0⟩

def box (b : TailBand) (high : Bool) : CompactLowerEBox :=
  ⟨0,1/16,b.lo,b.hi,high,0,0,fun _ => 0,0,0⟩

def denom (b : TailBand) (last : Bool) : ℚ :=
  (if last then 1/4 else (b.lo+73/1000)*(1-b.lo-73/1000))/(b.lo*(1-b.lo))

def scale (b : TailBand) (last : Bool) : ℚ :=
  ⌊10000*((100/101 : ℚ)^2*(1+(109/212)*b.lo^2/(1-b.lo))/b.denom last)⌋ / (10000 : ℚ)

/-- Round the reciprocal of the positive partial sum up to 10⁻⁴. -/
def q (b : TailBand) : ℚ :=
  (⌈10000 / (∑ j ∈ Finset.range 16, (16*b.lo)^j/(j.factorial : ℚ))⌉ : ℚ) / 10000

def floorRatio (b : TailBand) := 1-b.q/(1-b.hi)

def check (last : Bool) (b : TailBand) :=
  decide (0 < b.lo ∧ b.lo < b.hi ∧ b.hi ≤ 1/2 ∧ (last = false → b.lo ≤ 27/64) ∧
    1 ≤ b.denom last ∧ 0 < b.q ∧
    1/b.q ≤ ∑ j ∈ Finset.range 16, (16*b.lo)^j/(j.factorial : ℚ)) &&
  decide (0 ≤ b.scale last ∧ b.scale last*b.denom last ≤
    (100/101)^2*(1+(109/212)*b.lo^2/(1-b.lo))) &&
  [NegativeECTest.lowerE,.upperE,.curvature].all fun test =>
    Tile.both fun high => Tile.both fun coeffOnly =>
      Tile.sign ((b.box high).tailECAdjusted test (b.scale last) b.floorRatio coeffOnly)

theorem sound {bs : List TailBand} {last : Bool} (ok : bs.all (check last) = true)
    (test : NegativeECTest) {d : ℕ} {a m δ V : ℝ} (ha : 16 ≤ a)
    (hm : m ∈ Ioc 0 (1/2)) (mem : ∃ t ∈ bs.map rect, t.Inside (1/a) m)
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV : lowerEOriginVariance m δ ≤ V)
    (hcap : V/(d : ℝ) ≤ (if last then CompactMeanBand.last else .middle).cap m) :
    test.negativeTailBound d a m δ V := by
  obtain ⟨t,ht,hx,hy⟩ := mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  have h := List.all_eq_true.mp ok b hb
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,ho,hu,hmid,hF,hQ,he⟩,hs,hs'⟩,hp⟩ := h
  change m ∈ Icc (b.lo : ℝ) (b.hi : ℝ) at hy
  have low : (0 : ℝ) < b.lo := by exact_mod_cast hl
  have tests := List.all_eq_true.mp hp test (by cases test <;> simp)
  have nonneg (c : Bool) :
      0 ≤ if c then test.tailRatioCoefficient (b.scale last) m δ (1/a) else
        (b.floorRatio : ℝ)*test.tailRatioCoefficient (b.scale last) m δ (1/a) +
          m*test.tailConstant m δ (1/a) := by
    have hend (high : Bool) := CompactLowerEBox.tailEC_nonneg (b := b.box high)
      (by change (0 : ℚ) < 1/16; decide +kernel) ho
      (Tile.sign_sound (Tile.both_true (Tile.both_true tests high) c)) hx hy
    exact test.tail_nonneg_of_deficit_endpoints _ _ c hδ (hend false) (hend true)
  refine test.tail_pointwise_of_certificate (l := (b.lo : ℝ)) (u := (b.hi : ℝ))
    (F := b.denom last) (Q := b.q) (b.scale last) b.floorRatio ha hm hδ hV hcap
    (by exact_mod_cast hF) ?_ low.le hy.1 hy.2 (by simpa using (Rat.cast_le (K := ℝ)).mpr hu)
    (by exact_mod_cast hQ) ?_ hs ?_ ?_ (nonneg true) (nonneg false)
  · cases last
    · have hh : (b.lo : ℝ) ≤ 27/64 := by simpa using (Rat.cast_le (K := ℝ)).mpr (hmid rfl)
      simpa [denom] using negative_tail_middle_cap_le low hy.1 hm.2 hh
    · simpa [denom] using negative_tail_last_cap_le low hy.1 hm.2
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr he
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hs'
  · simp [floorRatio]

end TailBand
end Chord.AnalyticKernel
