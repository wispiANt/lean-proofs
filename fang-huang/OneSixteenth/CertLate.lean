module
public import OneSixteenth.CertLate1
public import OneSixteenth.CertLate2
public import OneSixteenth.CertLate3
public import OneSixteenth.CertLate4
public import OneSixteenth.CertLate5
public import OneSixteenth.CertLate6

@[expose] public section


/-! Certificates for the exceptional pairs `(n,t)`, `n ≥ 60`. -/
namespace FangHuang

/-- The isolated pairs: `(n, list of t)`. -/
def leftover : List (ℕ × List ℕ) := [
(60,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37]),
(61,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37]),
(62,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38]),
(63,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38]),
(64,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 33, 34, 35, 36, 37, 38, 39]),
(65,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 33, 34, 35, 36, 37, 38, 39]),
(66,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36, 37, 38, 39, 40]),
(67,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37, 38, 39, 40]),
(68,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37, 38, 39, 40, 41]),
(69,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41]),
(70,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 42]),
(71,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 37, 38, 39, 40, 41, 42]),
(72,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 37, 38, 39, 40, 41, 42, 43]),
(73,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 38, 39, 40, 41, 42, 43]),
(74,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 38, 39, 40, 41, 42, 43, 44]),
(75,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 39, 40, 41, 42, 43, 44]),
(76,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 39, 40, 41, 42, 43, 44, 45]),
(77,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 40, 41, 42, 43, 44, 45]),
(78,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 40, 41, 42, 43, 44, 45, 46]),
(79,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 41, 42, 43, 44, 45, 46]),
(80,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 41, 42, 43, 44, 45, 46, 47]),
(81,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 42, 43, 44, 45, 46, 47]),
(82,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 42, 43, 44, 45, 46, 47, 48]),
(83,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 43, 44, 45, 46, 47, 48]),
(84,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 43, 44, 45, 46, 47, 48, 49]),
(85,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 44, 45, 46, 47, 48, 49]),
(86,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 45, 46, 47, 48, 49, 50]),
(87,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 45, 46, 47, 48, 49, 50]),
(88,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 46, 47, 48, 49, 50, 51]),
(89,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 46, 47, 48, 49, 50, 51]),
(90,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 47, 48, 49, 50, 51]),
(91,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 47, 48, 49, 50, 51, 52]),
(92,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 48, 49, 50, 51, 52]),
(93,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 48, 49, 50, 51, 52, 53]),
(94,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 49, 50, 51, 52, 53]),
(95,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 49, 50, 51, 52, 53, 54]),
(96,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 50, 51, 52, 53, 54]),
(97,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 50, 51, 52, 53, 54, 55]),
(98,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 51, 52, 53, 54, 55]),
(99,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 52, 53, 54, 55, 56]),
(100,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 52, 53, 54, 55, 56]),
(101,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 53, 54, 55, 56, 57]),
(102,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 53, 54, 55, 56, 57]),
(103,[3, 4, 5, 6, 7, 8, 9, 10, 54, 55, 56, 57, 58]),
(104,[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 54, 55, 56, 57, 58]),
(105,[3, 4, 5, 6, 7, 55, 56, 57, 58, 59]),
(106,[3, 4, 5, 6, 7, 8, 9, 10, 55, 56, 57, 58, 59]),
(107,[3, 4, 5, 56, 57, 58, 59, 60]),
(108,[3, 4, 5, 6, 7, 56, 57, 58, 59, 60]),
(109,[3, 4, 57, 58, 59, 60]),
(110,[3, 58, 59, 60, 61]),
(111,[58, 59, 60, 61]),
(112,[59, 60, 61, 62]),
(113,[59, 60, 61, 62]),
(114,[60, 61, 62, 63]),
(115,[60, 61, 62, 63]),
(116,[61, 62, 63, 64]),
(117,[62, 63, 64]),
(118,[62, 63, 64, 65]),
(119,[63, 64, 65]),
(120,[63, 64, 65]),
(121,[64, 65, 66]),
(122,[64, 65, 66]),
(123,[65, 66, 67]),
(124,[66, 67]),
(125,[66, 67]),
(126,[67, 68]),
(127,[68]),
(128,[68, 69]),
(129,[69])]

theorem leftover_eq : leftover = [rowPairs late60, rowPairs late61, rowPairs late62, rowPairs late63, rowPairs late64, rowPairs late65, rowPairs late66, rowPairs late67, rowPairs late68, rowPairs late69, rowPairs late70, rowPairs late71, rowPairs late72, rowPairs late73, rowPairs late74, rowPairs late75, rowPairs late76, rowPairs late77, rowPairs late78, rowPairs late79, rowPairs late80, rowPairs late81, rowPairs late82, rowPairs late83, rowPairs late84, rowPairs late85, rowPairs late86, rowPairs late87, rowPairs late88, rowPairs late89, rowPairs late90, rowPairs late91, rowPairs late92, rowPairs late93, rowPairs late94, rowPairs late95, rowPairs late96, rowPairs late97, rowPairs late98, rowPairs late99, rowPairs late100, rowPairs late101, rowPairs late102, rowPairs late103, rowPairs late104, rowPairs late105, rowPairs late106, rowPairs late107, rowPairs late108, rowPairs late109, rowPairs late110, rowPairs late111, rowPairs late112, rowPairs late113, rowPairs late114, rowPairs late115, rowPairs late116, rowPairs late117, rowPairs late118, rowPairs late119, rowPairs late120, rowPairs late121, rowPairs late122, rowPairs late123, rowPairs late124, rowPairs late125, rowPairs late126, rowPairs late127, rowPairs late128, rowPairs late129] := by decide +kernel

/-- The two-level alternatives suffice at every listed pair. -/
theorem leftover_good (n : ℕ) (ts : List ℕ) (hr : (n, ts) ∈ leftover) (t : ℕ) (ht : t ∈ ts)
    (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w) : Good n t w := by
  rw [leftover_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact late_sound _ late60_ok n ts hr t ht w hw ha
  · exact late_sound _ late61_ok n ts hr t ht w hw ha
  · exact late_sound _ late62_ok n ts hr t ht w hw ha
  · exact late_sound _ late63_ok n ts hr t ht w hw ha
  · exact late_sound _ late64_ok n ts hr t ht w hw ha
  · exact late_sound _ late65_ok n ts hr t ht w hw ha
  · exact late_sound _ late66_ok n ts hr t ht w hw ha
  · exact late_sound _ late67_ok n ts hr t ht w hw ha
  · exact late_sound _ late68_ok n ts hr t ht w hw ha
  · exact late_sound _ late69_ok n ts hr t ht w hw ha
  · exact late_sound _ late70_ok n ts hr t ht w hw ha
  · exact late_sound _ late71_ok n ts hr t ht w hw ha
  · exact late_sound _ late72_ok n ts hr t ht w hw ha
  · exact late_sound _ late73_ok n ts hr t ht w hw ha
  · exact late_sound _ late74_ok n ts hr t ht w hw ha
  · exact late_sound _ late75_ok n ts hr t ht w hw ha
  · exact late_sound _ late76_ok n ts hr t ht w hw ha
  · exact late_sound _ late77_ok n ts hr t ht w hw ha
  · exact late_sound _ late78_ok n ts hr t ht w hw ha
  · exact late_sound _ late79_ok n ts hr t ht w hw ha
  · exact late_sound _ late80_ok n ts hr t ht w hw ha
  · exact late_sound _ late81_ok n ts hr t ht w hw ha
  · exact late_sound _ late82_ok n ts hr t ht w hw ha
  · exact late_sound _ late83_ok n ts hr t ht w hw ha
  · exact late_sound _ late84_ok n ts hr t ht w hw ha
  · exact late_sound _ late85_ok n ts hr t ht w hw ha
  · exact late_sound _ late86_ok n ts hr t ht w hw ha
  · exact late_sound _ late87_ok n ts hr t ht w hw ha
  · exact late_sound _ late88_ok n ts hr t ht w hw ha
  · exact late_sound _ late89_ok n ts hr t ht w hw ha
  · exact late_sound _ late90_ok n ts hr t ht w hw ha
  · exact late_sound _ late91_ok n ts hr t ht w hw ha
  · exact late_sound _ late92_ok n ts hr t ht w hw ha
  · exact late_sound _ late93_ok n ts hr t ht w hw ha
  · exact late_sound _ late94_ok n ts hr t ht w hw ha
  · exact late_sound _ late95_ok n ts hr t ht w hw ha
  · exact late_sound _ late96_ok n ts hr t ht w hw ha
  · exact late_sound _ late97_ok n ts hr t ht w hw ha
  · exact late_sound _ late98_ok n ts hr t ht w hw ha
  · exact late_sound _ late99_ok n ts hr t ht w hw ha
  · exact late_sound _ late100_ok n ts hr t ht w hw ha
  · exact late_sound _ late101_ok n ts hr t ht w hw ha
  · exact late_sound _ late102_ok n ts hr t ht w hw ha
  · exact late_sound _ late103_ok n ts hr t ht w hw ha
  · exact late_sound _ late104_ok n ts hr t ht w hw ha
  · exact late_sound _ late105_ok n ts hr t ht w hw ha
  · exact late_sound _ late106_ok n ts hr t ht w hw ha
  · exact late_sound _ late107_ok n ts hr t ht w hw ha
  · exact late_sound _ late108_ok n ts hr t ht w hw ha
  · exact late_sound _ late109_ok n ts hr t ht w hw ha
  · exact late_sound _ late110_ok n ts hr t ht w hw ha
  · exact late_sound _ late111_ok n ts hr t ht w hw ha
  · exact late_sound _ late112_ok n ts hr t ht w hw ha
  · exact late_sound _ late113_ok n ts hr t ht w hw ha
  · exact late_sound _ late114_ok n ts hr t ht w hw ha
  · exact late_sound _ late115_ok n ts hr t ht w hw ha
  · exact late_sound _ late116_ok n ts hr t ht w hw ha
  · exact late_sound _ late117_ok n ts hr t ht w hw ha
  · exact late_sound _ late118_ok n ts hr t ht w hw ha
  · exact late_sound _ late119_ok n ts hr t ht w hw ha
  · exact late_sound _ late120_ok n ts hr t ht w hw ha
  · exact late_sound _ late121_ok n ts hr t ht w hw ha
  · exact late_sound _ late122_ok n ts hr t ht w hw ha
  · exact late_sound _ late123_ok n ts hr t ht w hw ha
  · exact late_sound _ late124_ok n ts hr t ht w hw ha
  · exact late_sound _ late125_ok n ts hr t ht w hw ha
  · exact late_sound _ late126_ok n ts hr t ht w hw ha
  · exact late_sound _ late127_ok n ts hr t ht w hw ha
  · exact late_sound _ late128_ok n ts hr t ht w hw ha
  · exact late_sound _ late129_ok n ts hr t ht w hw ha

end FangHuang
