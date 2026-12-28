module

public import LowGridWalk
public import LowChunks
public import Hard8

@[expose] public section

namespace AllColours.Bounded.Hard8
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
theorem wing : B.low_wingCheck W := by decide +kernel
theorem right : R.all B.low_tileCheck (TwoColours.Reduced.Fr.nat 0) B.e := by decide +kernel
theorem first : B.low_firstCheck W G M.prec := by decide +kernel
theorem parcel0 : (List.range 108).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (0+j)) := by decide +kernel
theorem parcel108 : (List.range 109).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (108+j)) := by decide +kernel
theorem layout : B.low_layoutCheck G C.f M := by
  simp only [Block.low_layoutCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,check_all (fun i => B.low_checkAt G C.f M (i+1)) 217 (check_parts (fun i => B.low_checkAt G C.f M (i+1)) 0 108 109 parcel0 parcel108)⟩
theorem geo : C.geometry := by
  simp only [LowCertificate.geometry,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,wing⟩,right⟩,first⟩,layout⟩
theorem grid : G.check := G.sweep_ok (by decide +kernel)
theorem many : C.program.bands.lowMany B.height.lo C.δ C.E C.L := by decide +kernel
theorem positive0 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (0+j)) := by decide +kernel
theorem positive1 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (1+j)) := by decide +kernel
theorem positive2 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (2+j)) := by decide +kernel
theorem positive3 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (3+j)) := by decide +kernel
theorem positive4 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (4+j)) := by decide +kernel
theorem positive5 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (5+j)) := by decide +kernel
theorem rows : (List.range 6).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) := check_all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 6 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 3 3 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 1 2 positive0 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 1 1 1 positive1 positive2)) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 3 1 2 positive3 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 4 1 1 positive4 positive5)))
theorem accepted : C.check := by
  simp only [LowCertificate.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨geo,grid⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,many⟩,rows⟩,by decide +kernel⟩
theorem block_ok {a b : ℝ} (s : Large.Split a b)
    (ht : B.t.Has (a/b)) : UnequalScalar 8 a b :=
  LowCertificate.sound accepted (by decide) s rfl rfl ht
end AllColours.Bounded.Hard8
