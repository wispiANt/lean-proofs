module

public import Alspach.KS34CaseBCore

@[expose] public section

/-! # KS34: V Table 25 (Case B3), t = 11..21.

Generated from V's tables; each row a `plain_of_free` certificate. -/

namespace Alspach
namespace KS34

/-- Table 25, `t = 11` (V appendix line 6913). -/
theorem t25_11 {n : ℕ} [NeZero n] (hn : 2 * (3 * 11 + 6) < n) : PB3 n 11 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 11 + 4) x) (B := 3 * 11 + 4 + 2)
      (ps := [.tri 5 24 29, .tri 7 20 27, .tri 8 23 31, .tri 9 21 30, .tri 10 26 36, .tri 11 28 39, .tri 12 25 37, .tri 13 22 35, .tri 14 18 32, .tri 15 19 34, .tri 16 17 33])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 12` (V appendix line 6913). -/
theorem t25_12 {n : ℕ} [NeZero n] (hn : 2 * (3 * 12 + 6) < n) : PB3 n 12 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 12 + 4) x) (B := 3 * 12 + 4 + 2)
      (ps := [.tri 5 21 26, .tri 7 27 34, .tri 8 23 31, .tri 9 24 33, .tri 10 28 38, .tri 11 29 40, .tri 12 30 42, .tri 13 19 32, .tri 14 25 39, .tri 15 22 37, .tri 16 20 36, .tri 17 18 35])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 13` (V appendix line 6913). -/
theorem t25_13 {n : ℕ} [NeZero n] (hn : 2 * (3 * 13 + 6) < n) : PB3 n 13 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 13 + 5) x) (B := 3 * 13 + 5)
      (ps := [.tri 5 20 25, .tri 7 28 35, .tri 8 26 34, .tri 9 29 38, .tri 10 23 33, .tri 11 31 42, .tri 12 32 44, .tri 13 30 43, .tri 14 27 41, .tri 15 21 36, .tri 16 24 40, .tri 17 22 39, .tri 18 19 37])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 14` (V appendix line 6913). -/
theorem t25_14 {n : ℕ} [NeZero n] (hn : 2 * (3 * 14 + 6) < n) : PB3 n 14 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 14 + 5) x) (B := 3 * 14 + 5)
      (ps := [.tri 5 18 23, .tri 7 30 37, .tri 8 31 39, .tri 9 26 35, .tri 10 28 38, .tri 11 25 36, .tri 12 33 45, .tri 13 34 47, .tri 14 32 46, .tri 15 29 44, .tri 16 27 43, .tri 17 24 41, .tri 19 21 40, .tri 20 22 42])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 15` (V appendix line 6913). -/
theorem t25_15 {n : ℕ} [NeZero n] (hn : 2 * (3 * 15 + 6) < n) : PB3 n 15 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 15 + 4) x) (B := 3 * 15 + 4 + 2)
      (ps := [.tri 5 33 38, .tri 7 13 20, .tri 8 34 42, .tri 9 28 37, .tri 10 31 41, .tri 11 29 40, .tri 12 27 39, .tri 14 35 49, .tri 15 36 51, .tri 16 32 48, .tri 17 30 47, .tri 18 26 44, .tri 19 24 43, .tri 21 25 46, .tri 22 23 45])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 16` (V appendix line 6913). -/
theorem t25_16 {n : ℕ} [NeZero n] (hn : 2 * (3 * 16 + 6) < n) : PB3 n 16 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 16 + 4) x) (B := 3 * 16 + 4 + 2)
      (ps := [.tri 5 12 17, .tri 7 34 41, .tri 8 31 39, .tri 9 35 44, .tri 10 30 40, .tri 11 32 43, .tri 13 29 42, .tri 14 36 50, .tri 15 37 52, .tri 16 38 54, .tri 18 33 51, .tri 19 27 46, .tri 20 25 45, .tri 21 28 49, .tri 22 26 48, .tri 23 24 47])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 17` (V appendix line 6913). -/
theorem t25_17 {n : ℕ} [NeZero n] (hn : 2 * (3 * 17 + 6) < n) : PB3 n 17 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 17 + 5) x) (B := 3 * 17 + 5)
      (ps := [.tri 5 9 14, .tri 7 34 41, .tri 8 37 45, .tri 10 36 46, .tri 11 31 42, .tri 12 32 44, .tri 13 30 43, .tri 15 39 54, .tri 16 40 56, .tri 17 38 55, .tri 18 35 53, .tri 19 33 52, .tri 20 28 48, .tri 21 26 47, .tri 22 29 51, .tri 23 27 50, .tri 24 25 49])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 18` (V appendix line 6913). -/
theorem t25_18 {n : ℕ} [NeZero n] (hn : 2 * (3 * 18 + 6) < n) : PB3 n 18 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 18 + 5) x) (B := 3 * 18 + 5)
      (ps := [.tri 5 30 35, .tri 7 29 36, .tri 8 31 39, .tri 9 41 50, .tri 10 28 38, .tri 11 44 55, .tri 12 46 58, .tri 13 43 56, .tri 14 45 59, .tri 15 42 57, .tri 16 24 40, .tri 17 37 54, .tri 18 33 51, .tri 19 34 53, .tri 20 32 52, .tri 21 26 47, .tri 22 27 49, .tri 23 25 48])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 19` (V appendix line 6913). -/
theorem t25_19 {n : ℕ} [NeZero n] (hn : 2 * (3 * 19 + 6) < n) : PB3 n 19 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 19 + 4) x) (B := 3 * 19 + 4 + 2)
      (ps := [.tri 5 32 37, .tri 7 31 38, .tri 8 33 41, .tri 9 30 39, .tri 10 46 56, .tri 11 47 58, .tri 12 49 61, .tri 13 29 42, .tri 14 45 59, .tri 15 48 63, .tri 16 44 60, .tri 17 40 57, .tri 18 35 53, .tri 19 36 55, .tri 20 34 54, .tri 21 22 43, .tri 23 27 50, .tri 24 28 52, .tri 25 26 51])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 20` (V appendix line 6913). -/
theorem t25_20 {n : ℕ} [NeZero n] (hn : 2 * (3 * 20 + 6) < n) : PB3 n 20 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 20 + 4) x) (B := 3 * 20 + 4 + 2)
      (ps := [.tri 5 33 38, .tri 7 32 39, .tri 8 35 43, .tri 9 31 40, .tri 10 48 58, .tri 11 30 41, .tri 12 47 59, .tri 13 51 64, .tri 14 49 63, .tri 15 46 61, .tri 16 50 66, .tri 17 45 62, .tri 18 42 60, .tri 19 36 55, .tri 20 37 57, .tri 21 23 44, .tri 22 34 56, .tri 24 28 52, .tri 25 29 54, .tri 26 27 53])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 21` (V appendix line 6913). -/
theorem t25_21 {n : ℕ} [NeZero n] (hn : 2 * (3 * 21 + 6) < n) : PB3 n 21 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 21 + 5) x) (B := 3 * 21 + 5)
      (ps := [.tri 5 35 40, .tri 7 34 41, .tri 8 37 45, .tri 9 33 42, .tri 10 51 61, .tri 11 32 43, .tri 12 54 66, .tri 13 50 63, .tri 14 53 67, .tri 15 49 64, .tri 16 52 68, .tri 17 48 65, .tri 18 44 62, .tri 19 27 46, .tri 20 38 58, .tri 21 39 60, .tri 22 25 47, .tri 23 36 59, .tri 24 31 55, .tri 26 30 56, .tri 28 29 57])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

end KS34
end Alspach
