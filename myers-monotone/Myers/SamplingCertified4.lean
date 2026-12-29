module

public import Myers.SamplingCertifiedAll00
public import Myers.SamplingCertifiedAll01
public import Myers.SamplingCertifiedAll02
public import Myers.SamplingCertifiedAll03
public import Myers.SamplingCertifiedAll04
public import Myers.SamplingCertifiedAll05
public import Myers.SamplingCertifiedAll06
public import Myers.SamplingCertifiedAll07
public import Myers.SamplingCertifiedAll08
public import Myers.SamplingCertifiedAll09
public import Myers.SamplingCertifiedAll10
public import Myers.SamplingCertifiedAll11
public import Myers.SamplingCertifiedAll12
public import Myers.SamplingCertifiedAll13
public import Myers.SamplingCertifiedAll14
public import Myers.SamplingCertifiedAll15
public import Myers.SamplingCertifiedAll16
public import Myers.SamplingCertifiedAll17
public import Myers.SamplingCertifiedAll18
public import Myers.SamplingCertifiedAll19
public import Myers.SamplingCertifiedAll20
public import Myers.SamplingCertifiedAll21
public import Myers.SamplingCertifiedAll22
public import Myers.SamplingCertified4PsdA
public import Myers.SamplingCertified4PsdB
public import Myers.SamplingCertified4PsdC

@[expose] public section

namespace Myers.Sampling.Row4
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem all_checked : allSix.words.all (check row) := by
  rw [full,List.all_flatten,List.all_flatten]
  simp only [batches,List.all_cons,List.all_nil,Bool.and_true,block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22]
theorem psd_checked : row.flags.Valid := by
  constructor
  · exact Packed.ok_sound valid0
  · intro b; cases b
    · exact Packed.ok_sound valid2
    · exact Packed.ok_sound valid1
  · intro i; fin_cases i
    · exact Packed.ok_sound valid3
    · exact Packed.ok_sound valid4
    · exact Packed.ok_sound valid5
    · exact Packed.ok_sound valid6
    · exact Packed.ok_sound valid7
    · exact Packed.ok_sound valid8
    · exact Packed.ok_sound valid9
    · exact Packed.ok_sound valid10
    · exact Packed.ok_sound valid11
    · exact Packed.ok_sound valid12
    · exact Packed.ok_sound valid13
    · exact Packed.ok_sound valid14
    · exact Packed.ok_sound valid15
theorem certified {n : ℕ} (π : Equiv.Perm (Fin n)) (h : Allowed row (colour π)) :
    0 ≤ ∑ v, scalarAt row (colour π) v := compact_sound allSix row all_checked psd_checked π h
end Myers.Sampling.Row4
