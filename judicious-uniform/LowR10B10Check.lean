module

public import LowGridWalk
public import LowChunks
public import LowR10B10

@[expose] public section

namespace AllColours.Bounded.LowR10B10
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
theorem wing : B.low_wingCheck W := by decide +kernel
theorem right : R.all B.low_tileCheck (TwoColours.Reduced.Fr.nat 0) B.e := by decide +kernel
theorem first : B.low_firstCheck W G M.prec := by decide +kernel
theorem parcel0 : (List.range 58).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (0+j)) := by decide +kernel
theorem parcel58 : (List.range 58).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (58+j)) := by decide +kernel
theorem layout : B.low_layoutCheck G C.f M := by
  simp only [Block.low_layoutCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,check_all (fun i => B.low_checkAt G C.f M (i+1)) 116 (check_parts (fun i => B.low_checkAt G C.f M (i+1)) 0 58 58 parcel0 parcel58)⟩
theorem geo : C.geometry := by
  simp only [LowCertificate.geometry,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,wing⟩,right⟩,first⟩,layout⟩
theorem grid : G.check := G.sweep_ok (by decide +kernel)
theorem many : C.program.bands.lowMany B.height.lo C.δ C.E C.L := by decide +kernel
theorem positive0 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (0+j)) := by decide +kernel
theorem positive2 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (2+j)) := by decide +kernel
theorem positive4 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (4+j)) := by decide +kernel
theorem positive6 : (List.range 2).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (6+j)) := by decide +kernel
theorem rows : (List.range 8).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) := check_all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 8 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 4 4 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 2 2 positive0 positive2) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 4 2 2 positive4 positive6))
theorem accepted : C.check := by
  simp only [LowCertificate.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨geo,grid⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,many⟩,rows⟩,by decide +kernel⟩
theorem block_ok {a b : ℝ} (s : Large.Split a b)
    (ht : B.t.Has (a/b)) : UnequalScalar 10 a b :=
  LowCertificate.sound accepted (by decide) s rfl rfl ht
end AllColours.Bounded.LowR10B10
