module

public import LowChunks
public import Hard4

@[expose] public section

namespace AllColours.Bounded.Hard4
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
theorem wing : B.low_wingCheck W := by decide +kernel
theorem right : R.all B.low_tileCheck (TwoColours.Reduced.Fr.nat 0) B.e := by decide +kernel
theorem first : B.low_firstCheck W G M.prec := by decide +kernel
theorem parcel0 : (List.range 73).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (0+j)) := by decide +kernel
theorem parcel73 : (List.range 73).all (fun j => (fun i => B.low_checkAt G C.f M (i+1)) (73+j)) := by decide +kernel
theorem layout : B.low_layoutCheck G C.f M := by
  simp only [Block.low_layoutCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,check_all (fun i => B.low_checkAt G C.f M (i+1)) 146 (check_parts (fun i => B.low_checkAt G C.f M (i+1)) 0 73 73 parcel0 parcel73)⟩
theorem geo : C.geometry := by
  simp only [LowCertificate.geometry,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,wing⟩,right⟩,first⟩,layout⟩
theorem scan0 : (List.range 74).all (fun j => (G.row) (0+j)) := by decide +kernel
theorem scan74 : (List.range 74).all (fun j => (G.row) (74+j)) := by decide +kernel
theorem grid : G.check := check_all (G.row) 148 (check_parts (G.row) 0 74 74 scan0 scan74)
theorem many : C.program.bands.lowMany B.height.lo C.δ C.E C.L := by decide +kernel
theorem rows : (List.range 2).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) := by decide +kernel
theorem accepted : C.check := by
  simp only [LowCertificate.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨geo,grid⟩,by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩,many⟩,rows⟩,by decide +kernel⟩
theorem block_ok {a b : ℝ} (s : Large.Split a b)
    (ht : B.t.Has (a/b)) : UnequalScalar 4 a b :=
  LowCertificate.sound accepted (by decide) s rfl rfl ht
end AllColours.Bounded.Hard4
