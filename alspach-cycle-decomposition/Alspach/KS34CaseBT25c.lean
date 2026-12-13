module

public import Alspach.KS34CaseBCore

@[expose] public section

/-! # KS34: V Table 25 (Case B3), t = 33..42.

Generated from V's tables; each row a `plain_of_free` certificate. -/

namespace Alspach
namespace KS34

/-- Table 25, `t = 33` (V appendix line 7005). -/
theorem t25_33 {n : ℕ} [NeZero n] (hn : 2 * (3 * 33 + 6) < n) : PB3 n 33 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 33 + 5) x) (B := 3 * 33 + 5)
      (ps := [.tri 5 50 55, .tri 7 82 89, .tri 8 48 56, .tri 9 81 90, .tri 10 47 57, .tri 11 80 91, .tri 12 46 58, .tri 13 79 92, .tri 14 45 59, .tri 15 78 93, .tri 16 44 60, .tri 17 68 85, .tri 18 77 95, .tri 19 43 62, .tri 20 76 96, .tri 21 42 63, .tri 22 75 97, .tri 23 41 64, .tri 24 74 98, .tri 25 40 65, .tri 26 73 99, .tri 27 39 66, .tri 28 72 100, .tri 29 54 83, .tri 30 71 101, .tri 31 53 84, .tri 32 70 102, .tri 33 61 94, .tri 34 69 103, .tri 35 51 86, .tri 36 52 88, .tri 37 67 104, .tri 38 49 87])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 34` (V appendix line 7005). -/
theorem t25_34 {n : ℕ} [NeZero n] (hn : 2 * (3 * 34 + 6) < n) : PB3 n 34 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 34 + 5) x) (B := 3 * 34 + 5)
      (ps := [.tri 5 52 57, .tri 7 88 95, .tri 8 51 59, .tri 9 87 96, .tri 10 50 60, .tri 11 86 97, .tri 12 49 61, .tri 13 85 98, .tri 14 48 62, .tri 15 84 99, .tri 16 47 63, .tri 17 66 83, .tri 18 64 82, .tri 19 73 92, .tri 20 81 101, .tri 21 46 67, .tri 22 80 102, .tri 23 45 68, .tri 24 79 103, .tri 25 44 69, .tri 26 78 104, .tri 27 43 70, .tri 28 77 105, .tri 29 42 71, .tri 30 76 106, .tri 31 58 89, .tri 32 40 72, .tri 33 74 107, .tri 34 41 75, .tri 35 65 100, .tri 36 55 91, .tri 37 53 90, .tri 38 56 94, .tri 39 54 93])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 35` (V appendix line 7005). -/
theorem t25_35 {n : ℕ} [NeZero n] (hn : 2 * (3 * 35 + 6) < n) : PB3 n 35 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 35 + 4) x) (B := 3 * 35 + 4 + 2)
      (ps := [.tri 5 94 99, .tri 7 57 64, .tri 8 92 100, .tri 9 56 65, .tri 10 91 101, .tri 11 55 66, .tri 12 90 102, .tri 13 54 67, .tri 14 89 103, .tri 15 53 68, .tri 16 88 104, .tri 17 52 69, .tri 18 60 78, .tri 19 86 105, .tri 20 51 71, .tri 21 49 70, .tri 22 84 106, .tri 23 85 108, .tri 24 83 107, .tri 25 47 72, .tri 26 48 74, .tri 27 46 73, .tri 28 81 109, .tri 29 82 111, .tri 30 45 75, .tri 31 62 93, .tri 32 44 76, .tri 33 63 96, .tri 34 61 95, .tri 35 42 77, .tri 36 43 79, .tri 37 50 87, .tri 38 59 97, .tri 39 41 80, .tri 40 58 98])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 36` (V appendix line 7005). -/
theorem t25_36 {n : ℕ} [NeZero n] (hn : 2 * (3 * 36 + 6) < n) : PB3 n 36 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 36 + 4) x) (B := 3 * 36 + 4 + 2)
      (ps := [.tri 5 95 100, .tri 7 56 63, .tri 8 93 101, .tri 9 53 62, .tri 10 54 64, .tri 11 92 103, .tri 12 90 102, .tri 13 91 104, .tri 14 52 66, .tri 15 50 65, .tri 16 89 105, .tri 17 70 87, .tri 18 49 67, .tri 19 69 88, .tri 20 48 68, .tri 21 58 79, .tri 22 85 107, .tri 23 83 106, .tri 24 84 108, .tri 25 47 72, .tri 26 45 71, .tri 27 46 73, .tri 28 82 110, .tri 29 80 109, .tri 30 81 111, .tri 31 44 75, .tri 32 42 74, .tri 33 61 94, .tri 34 78 112, .tri 35 51 86, .tri 36 41 77, .tri 37 59 96, .tri 38 76 114, .tri 39 60 99, .tri 40 57 97, .tri 43 55 98])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 37` (V appendix line 7005). -/
theorem t25_37 {n : ℕ} [NeZero n] (hn : 2 * (3 * 37 + 6) < n) : PB3 n 37 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 37 + 5) x) (B := 3 * 37 + 5)
      (ps := [.tri 5 56 61, .tri 7 92 99, .tri 8 54 62, .tri 9 91 100, .tri 10 53 63, .tri 11 90 101, .tri 12 52 64, .tri 13 89 102, .tri 14 51 65, .tri 15 88 103, .tri 16 50 66, .tri 17 87 104, .tri 18 49 67, .tri 19 76 95, .tri 20 86 106, .tri 21 48 69, .tri 22 85 107, .tri 23 47 70, .tri 24 84 108, .tri 25 46 71, .tri 26 83 109, .tri 27 45 72, .tri 28 82 110, .tri 29 44 73, .tri 30 81 111, .tri 31 43 74, .tri 32 80 112, .tri 33 60 93, .tri 34 79 113, .tri 35 59 94, .tri 36 78 114, .tri 37 68 105, .tri 38 77 115, .tri 39 57 96, .tri 40 58 98, .tri 41 75 116, .tri 42 55 97])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 38` (V appendix line 7005). -/
theorem t25_38 {n : ℕ} [NeZero n] (hn : 2 * (3 * 38 + 6) < n) : PB3 n 38 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 38 + 5) x) (B := 3 * 38 + 5)
      (ps := [.tri 5 58 63, .tri 7 98 105, .tri 8 57 65, .tri 9 97 106, .tri 10 56 66, .tri 11 96 107, .tri 12 55 67, .tri 13 95 108, .tri 14 54 68, .tri 15 94 109, .tri 16 53 69, .tri 17 93 110, .tri 18 52 70, .tri 19 73 92, .tri 20 71 91, .tri 21 81 102, .tri 22 90 112, .tri 23 51 74, .tri 24 89 113, .tri 25 50 75, .tri 26 88 114, .tri 27 49 76, .tri 28 87 115, .tri 29 48 77, .tri 30 86 116, .tri 31 47 78, .tri 32 85 117, .tri 33 46 79, .tri 34 84 118, .tri 35 64 99, .tri 36 44 80, .tri 37 82 119, .tri 38 45 83, .tri 39 72 111, .tri 40 61 101, .tri 41 59 100, .tri 42 62 104, .tri 43 60 103])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 39` (V appendix line 7053). -/
theorem t25_39 {n : ℕ} [NeZero n] (hn : 2 * (3 * 39 + 6) < n) : PB3 n 39 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 39 + 4) x) (B := 3 * 39 + 4 + 2)
      (ps := [.tri 5 33 38, .tri 7 32 39, .tri 8 35 43, .tri 9 31 40, .tri 10 34 44, .tri 11 30 41, .tri 12 78 90, .tri 13 79 92, .tri 14 77 91, .tri 15 80 95, .tri 16 81 97, .tri 17 76 93, .tri 18 82 100, .tri 19 75 94, .tri 20 83 103, .tri 21 84 105, .tri 22 74 96, .tri 23 85 108, .tri 24 86 110, .tri 25 73 98, .tri 26 88 114, .tri 27 72 99, .tri 28 87 115, .tri 29 89 118, .tri 36 65 101, .tri 37 67 104, .tri 42 60 102, .tri 45 61 106, .tri 46 63 109, .tri 47 64 111, .tri 48 59 107, .tri 49 70 119, .tri 50 66 116, .tri 51 69 120, .tri 52 71 123, .tri 53 68 121, .tri 54 58 112, .tri 55 62 117, .tri 56 57 113])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 40` (V appendix line 7053). -/
theorem t25_40 {n : ℕ} [NeZero n] (hn : 2 * (3 * 40 + 6) < n) : PB3 n 40 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 40 + 4) x) (B := 3 * 40 + 4 + 2)
      (ps := [.tri 5 39 44, .tri 7 38 45, .tri 8 41 49, .tri 9 37 46, .tri 10 40 50, .tri 11 36 47, .tri 12 81 93, .tri 13 82 95, .tri 14 80 94, .tri 15 83 98, .tri 16 35 51, .tri 17 79 96, .tri 18 84 102, .tri 19 78 97, .tri 20 87 107, .tri 21 88 109, .tri 22 77 99, .tri 23 85 108, .tri 24 76 100, .tri 25 86 111, .tri 26 75 101, .tri 27 89 116, .tri 28 90 118, .tri 29 74 103, .tri 30 91 121, .tri 31 92 123, .tri 32 72 104, .tri 33 73 106, .tri 34 71 105, .tri 42 68 110, .tri 43 69 112, .tri 48 65 113, .tri 52 62 114, .tri 53 64 117, .tri 54 61 115, .tri 55 67 122, .tri 56 70 126, .tri 57 63 120, .tri 58 66 124, .tri 59 60 119])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 41` (V appendix line 7053). -/
theorem t25_41 {n : ℕ} [NeZero n] (hn : 2 * (3 * 41 + 6) < n) : PB3 n 41 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 41 + 5) x) (B := 3 * 41 + 5)
      (ps := [.tri 5 62 67, .tri 7 102 109, .tri 8 60 68, .tri 9 101 110, .tri 10 59 69, .tri 11 100 111, .tri 12 58 70, .tri 13 99 112, .tri 14 57 71, .tri 15 98 113, .tri 16 56 72, .tri 17 97 114, .tri 18 55 73, .tri 19 96 115, .tri 20 54 74, .tri 21 84 105, .tri 22 95 117, .tri 23 53 76, .tri 24 94 118, .tri 25 52 77, .tri 26 93 119, .tri 27 51 78, .tri 28 92 120, .tri 29 50 79, .tri 30 91 121, .tri 31 49 80, .tri 32 90 122, .tri 33 48 81, .tri 34 89 123, .tri 35 47 82, .tri 36 88 124, .tri 37 66 103, .tri 38 87 125, .tri 39 65 104, .tri 40 86 126, .tri 41 75 116, .tri 42 85 127, .tri 43 63 106, .tri 44 64 108, .tri 45 83 128, .tri 46 61 107])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 42` (V appendix line 7053). -/
theorem t25_42 {n : ℕ} [NeZero n] (hn : 2 * (3 * 42 + 6) < n) : PB3 n 42 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 42 + 5) x) (B := 3 * 42 + 5)
      (ps := [.tri 5 64 69, .tri 7 108 115, .tri 8 63 71, .tri 9 107 116, .tri 10 62 72, .tri 11 106 117, .tri 12 61 73, .tri 13 105 118, .tri 14 60 74, .tri 15 104 119, .tri 16 59 75, .tri 17 103 120, .tri 18 58 76, .tri 19 102 121, .tri 20 57 77, .tri 21 80 101, .tri 22 78 100, .tri 23 89 112, .tri 24 99 123, .tri 25 56 81, .tri 26 98 124, .tri 27 55 82, .tri 28 97 125, .tri 29 54 83, .tri 30 96 126, .tri 31 53 84, .tri 32 95 127, .tri 33 52 85, .tri 34 94 128, .tri 35 51 86, .tri 36 93 129, .tri 37 50 87, .tri 38 92 130, .tri 39 70 109, .tri 40 48 88, .tri 41 90 131, .tri 42 49 91, .tri 43 79 122, .tri 44 67 111, .tri 45 65 110, .tri 46 68 114, .tri 47 66 113])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

end KS34
end Alspach
