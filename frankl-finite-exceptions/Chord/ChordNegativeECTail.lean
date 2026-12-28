module

public import Chord.ECTailCheck
public import Chord.ChordNegativeCTailFirstBand
public import Chord.ChordNegativeUpperETailFirstBand
public import Chord.ChordKernelRangeGeometry

@[expose] public section

open Set

namespace Chord.AnalyticKernel

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 3000000

def middleTail : List TailBand := [
  ⟨7/64, 1/8⟩,
  ⟨1/8, 5/32⟩,
  ⟨5/32, 3/16⟩,
  ⟨3/16, 15/64⟩,
  ⟨15/64, 1/4⟩,
  ⟨1/4, 9/32⟩,
  ⟨9/32, 5/16⟩,
  ⟨5/16, 11/32⟩,
  ⟨11/32, 3/8⟩,
  ⟨3/8, 13/32⟩,
  ⟨13/32, 27/64⟩]

theorem middleTail_ok : middleTail.all (TailBand.check false) = true := by
  simp only [middleTail,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

def lastTail : List TailBand := [
  ⟨27/64, 7/16⟩,
  ⟨7/16, 15/32⟩,
  ⟨15/32, 1/2⟩]

theorem lastTail_ok : lastTail.all (TailBand.check true) = true := by
  simp only [lastTail,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel

theorem negativeEC_tail_pointwise (test : NegativeECTest) {d : ℕ} {a m δ V : ℝ}
    (ha : 16 ≤ a) (hm : m ∈ Ioc (0 : ℝ) (1/2))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV : lowerEOriginVariance m δ ≤ V)
    (hcap : V/(d : ℝ) ≤ chordRangeVarianceCap m) :
    test.negativeTailBound d a m δ V := by
  by_cases hfirst : m ≤ 7/64
  · have hν : V/(d : ℝ) ≤ lowerEOriginCap m := by
      unfold chordRangeVarianceCap chordRangeWidth at hcap
      rw [ite_eq_left (hfirst.trans (by norm_num)),ite_eq_left hfirst] at hcap
      unfold lowerEOriginCap
      convert hcap using 1 <;> ring
    cases test
    · simpa only [NegativeECTest.negativeTailBound,NegativeECTest.weights,lowerEOriginA₀,lowerEOriginA₁,
        Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat] using
        negativeLowerE_tailFirstMeanBand_pointwise ha ⟨hm.1.le,hfirst⟩ hδ hV hν
    · simpa only [NegativeECTest.negativeTailBound,NegativeECTest.weights,originUpperEA₀,originUpperEA₁,
        Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,neg_div,neg_mul,sub_eq_add_neg] using
        negativeUpperE_tailFirstMeanBand_pointwise ha ⟨hm.1.le,hfirst⟩ hδ hV hν
    · simpa only [NegativeECTest.negativeTailBound,NegativeECTest.weights,originCA₀,originCA₁,
        Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat,neg_mul,sub_eq_add_neg] using
        negativeC_tailFirstMeanBand_pointwise ha ⟨hm.1.le,hfirst⟩ hδ hV hν
  have hmid : m ≤ 27/64 → V/(d : ℝ) ≤ CompactMeanBand.middle.cap m := by
    intro h
    simpa only [chordRangeVarianceCap,chordRangeWidth,ite_eq_left h,ite_eq_right hfirst,
      CompactMeanBand.cap,sub_sub] using hcap
  have hlast : ¬ m ≤ 27/64 → V/(d : ℝ) ≤ CompactMeanBand.last.cap m := by
    intro h
    simpa only [chordRangeVarianceCap,ite_eq_right h,CompactMeanBand.cap] using hcap
  have hx : 1/a ∈ Icc (0 : ℝ) (1/16) := by
    have ha' : 0 < a := by linarith only [ha]
    exact ⟨by positivity,(div_le_div_iff_of_pos_left (by norm_num) ha' (by norm_num)).mpr ha⟩
  by_cases h : m ≤ 27/64
  · have cov : Tile.covers (middleTail.map TailBand.rect) 0 (1/16) (7/64) (27/64) = true := by
      decide +kernel
    exact TailBand.sound middleTail_ok test ha hm
      (Tile.locate cov (by simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx) (by norm_num; exact ⟨le_of_not_ge hfirst,h⟩))
      hδ hV (hmid h)
  · have cov : Tile.covers (lastTail.map TailBand.rect) 0 (1/16) (27/64) (1/2) = true := by
      decide +kernel
    exact TailBand.sound lastTail_ok test ha hm
      (Tile.locate cov (by simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx) (by norm_num; exact ⟨le_of_not_ge h,hm.2⟩))
      hδ hV (hlast h)

end Chord.AnalyticKernel
