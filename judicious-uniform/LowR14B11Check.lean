module

public import LowGridWalk
public import LowChunks
public import LowR14B11

@[expose] public section

namespace AllColours.Bounded.LowR14B11
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
theorem wing : B.low_wingCheck W := by decide +kernel
theorem right : R.all B.low_tileCheck (TwoColours.Reduced.Fr.nat 0) B.e := by decide +kernel
theorem first : B.low_firstCheck W G M.prec := by decide +kernel
theorem parcel0 : (List.range 63).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (0+j)) := by decide +kernel
theorem parcel63 : (List.range 64).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (63+j)) := by decide +kernel
theorem layout : B.low_layoutCheck G C.f M := by
  simp only [Block.low_layoutCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,check_all (fun i => B.low_checkAt G C.f M (i+1)) 127 (check_parts (fun i => B.low_checkAt G C.f M (i+1)) 0 63 64 parcel0 parcel63)⟩
theorem geo : C.geometry := by
  simp only [LowCertificate.geometry,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,wing⟩,right⟩,first⟩,layout⟩
theorem grid : G.check := G.sweep_ok (by decide +kernel)
theorem many : C.program.bands.lowMany B.height.lo C.δ C.E C.L := by decide +kernel
theorem positive0 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (0+j)) := by decide +kernel
theorem positive2 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (2+j)) := by decide +kernel
theorem positive4 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (4+j)) := by decide +kernel
theorem positive6 : (List.range 3).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (6+j)) := by decide +kernel
theorem rows : (List.range 9).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) := check_all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 9 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 4 5 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 2 2 positive0 positive2) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 4 2 3 positive4 positive6))
theorem common : C.common := by
  simp only [LowCertificate.common,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨geo,grid⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,many⟩
theorem accepted : C.short 10 := by
  simp only [LowCertificate.short,Bool.and_eq_true]
  exact ⟨⟨⟨⟨common,by decide +kernel⟩,rows⟩,by decide +kernel⟩,by decide +kernel⟩
theorem block_ok {a b : ℝ} (s : Large.Split a b)
    (ht : B.t.Has (a/b)) : UnequalScalar 14 a b :=
  LowCertificate.short_sound accepted (by decide) (by decide) s rfl rfl ht
end AllColours.Bounded.LowR14B11
