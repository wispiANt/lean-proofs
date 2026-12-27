module
public import OneSixteenth.CertLate7
public import OneSixteenth.Uniform.Leftover2

@[expose] public section


/-! Certificates for the 71 pairs of `leftover2`. -/
namespace FangHuang

theorem leftover2_eq : leftover2 = [rowPairs lateB67, rowPairs lateB70, rowPairs lateB72, rowPairs lateB74, rowPairs lateB76, rowPairs lateB78, rowPairs lateB80, rowPairs lateB81, rowPairs lateB82, rowPairs lateB83, rowPairs lateB85, rowPairs lateB86, rowPairs lateB87, rowPairs lateB88, rowPairs lateB89, rowPairs lateB90, rowPairs lateB91, rowPairs lateB92, rowPairs lateB93, rowPairs lateB94, rowPairs lateB95, rowPairs lateB96, rowPairs lateB97, rowPairs lateB98, rowPairs lateB99, rowPairs lateB100, rowPairs lateB101, rowPairs lateB102, rowPairs lateB103, rowPairs lateB104, rowPairs lateB105, rowPairs lateB106, rowPairs lateB107, rowPairs lateB108, rowPairs lateB109, rowPairs lateB110, rowPairs lateB111, rowPairs lateB112, rowPairs lateB113] := by decide +kernel

/-- The two-level alternatives suffice at every pair of `leftover2`. -/
theorem leftover2_good (n : ℕ) (ts : List ℕ) (hr : (n, ts) ∈ leftover2) (t : ℕ) (ht : t ∈ ts)
    (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w) : Good n t w := by
  rw [leftover2_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact late_sound _ lateB67_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB70_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB72_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB74_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB76_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB78_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB80_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB81_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB82_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB83_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB85_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB86_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB87_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB88_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB89_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB90_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB91_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB92_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB93_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB94_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB95_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB96_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB97_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB98_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB99_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB100_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB101_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB102_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB103_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB104_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB105_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB106_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB107_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB108_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB109_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB110_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB111_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB112_ok n ts hr t ht w hw ha
  · exact late_sound _ lateB113_ok n ts hr t ht w hw ha

end FangHuang
