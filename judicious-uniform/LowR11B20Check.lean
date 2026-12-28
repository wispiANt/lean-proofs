module

public import LowGridWalk
public import LowChunks
public import LowR11B20

@[expose] public section

namespace AllColours.Bounded.LowR11B20
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
theorem wing : B.low_wingCheck W := by decide +kernel
theorem right : R.all B.low_tileCheck (TwoColours.Reduced.Fr.nat 0) B.e := by decide +kernel
theorem first : B.low_firstCheck W G M.prec := by decide +kernel
theorem parcel0 : (List.range 80).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (0+j)) := by decide +kernel
theorem parcel80 : (List.range 81).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (80+j)) := by decide +kernel
theorem layout : B.low_layoutCheck G C.f M := by
  simp only [Block.low_layoutCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,check_all (fun i => B.low_checkAt G C.f M (i+1)) 161 (check_parts (fun i => B.low_checkAt G C.f M (i+1)) 0 80 81 parcel0 parcel80)⟩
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
theorem positive6 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (6+j)) := by decide +kernel
theorem positive7 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (7+j)) := by decide +kernel
theorem positive8 : (List.range 1).all (fun j => (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) (8+j)) := by decide +kernel
theorem rows : (List.range 9).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) := check_all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 9 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 4 5 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 2 2 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 0 1 1 positive0 positive1) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 2 1 1 positive2 positive3)) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 4 2 3 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 4 1 1 positive4 positive5) (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 6 1 2 positive6 (check_parts (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) 7 1 1 positive7 positive8))))
theorem accepted : C.check := by
  simp only [LowCertificate.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨geo,grid⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,many⟩,rows⟩,by decide +kernel⟩
theorem block_ok {a b : ℝ} (s : Large.Split a b)
    (ht : B.t.Has (a/b)) : UnequalScalar 11 a b :=
  LowCertificate.sound accepted (by decide) s rfl rfl ht
end AllColours.Bounded.LowR11B20
