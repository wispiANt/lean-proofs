module

public import Alspach.KS34CaseBCore

@[expose] public section

/-! # KS34: V Table 25 (Case B3), t = 22..32.

Generated from V's tables; each row a `plain_of_free` certificate. -/

namespace Alspach
namespace KS34

/-- Table 25, `t = 22` (V appendix line 6913). -/
theorem t25_22 {n : ℕ} [NeZero n] (hn : 2 * (3 * 22 + 6) < n) : PB3 n 22 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 22 + 5) x) (B := 3 * 22 + 5)
      (ps := [.tri 5 29 34, .tri 7 30 37, .tri 8 28 36, .tri 9 45 54, .tri 10 46 56, .tri 11 27 38, .tri 12 43 55, .tri 13 44 57, .tri 14 51 65, .tri 15 52 67, .tri 16 42 58, .tri 17 49 66, .tri 18 53 71, .tri 19 50 69, .tri 20 41 61, .tri 21 47 68, .tri 22 48 70, .tri 23 39 62, .tri 24 40 64, .tri 25 35 60, .tri 26 33 59, .tri 31 32 63])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 23` (V appendix line 6913). -/
theorem t25_23 {n : ℕ} [NeZero n] (hn : 2 * (3 * 23 + 6) < n) : PB3 n 23 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 23 + 4) x) (B := 3 * 23 + 4 + 2)
      (ps := [.tri 5 29 34, .tri 7 28 35, .tri 8 30 38, .tri 9 47 56, .tri 10 27 37, .tri 11 46 57, .tri 12 48 60, .tri 13 45 58, .tri 14 54 68, .tri 15 44 59, .tri 16 53 69, .tri 17 55 72, .tri 18 43 61, .tri 19 51 70, .tri 20 42 62, .tri 21 50 71, .tri 22 41 63, .tri 23 52 75, .tri 24 49 73, .tri 25 39 64, .tri 26 40 66, .tri 31 36 67, .tri 32 33 65])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 24` (V appendix line 6913). -/
theorem t25_24 {n : ℕ} [NeZero n] (hn : 2 * (3 * 24 + 6) < n) : PB3 n 24 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 24 + 4) x) (B := 3 * 24 + 4 + 2)
      (ps := [.tri 5 29 34, .tri 7 28 35, .tri 8 30 38, .tri 9 27 36, .tri 10 48 58, .tri 11 49 60, .tri 12 47 59, .tri 13 50 63, .tri 14 51 65, .tri 15 46 61, .tri 16 54 70, .tri 17 45 62, .tri 18 55 73, .tri 19 57 76, .tri 20 44 64, .tri 21 53 74, .tri 22 56 78, .tri 23 52 75, .tri 24 42 66, .tri 25 43 68, .tri 26 41 67, .tri 31 40 71, .tri 32 37 69, .tri 33 39 72])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 25` (V appendix line 6961). -/
theorem t25_25 {n : ℕ} [NeZero n] (hn : 2 * (3 * 25 + 6) < n) : PB3 n 25 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 25 + 5) x) (B := 3 * 25 + 5)
      (ps := [.tri 5 29 34, .tri 7 28 35, .tri 8 52 60, .tri 9 27 36, .tri 10 51 61, .tri 11 26 37, .tri 12 50 62, .tri 13 53 66, .tri 14 49 63, .tri 15 55 70, .tri 16 48 64, .tri 17 56 73, .tri 18 47 65, .tri 19 57 76, .tri 20 59 79, .tri 21 46 67, .tri 22 58 80, .tri 23 45 68, .tri 24 54 78, .tri 25 44 69, .tri 30 41 71, .tri 31 43 74, .tri 32 40 72, .tri 33 42 75, .tri 38 39 77])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 26` (V appendix line 6961). -/
theorem t25_26 {n : ℕ} [NeZero n] (hn : 2 * (3 * 26 + 6) < n) : PB3 n 26 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 26 + 5) x) (B := 3 * 26 + 5)
      (ps := [.tri 5 28 33, .tri 7 27 34, .tri 8 29 37, .tri 9 53 62, .tri 10 26 36, .tri 11 52 63, .tri 12 54 66, .tri 13 51 64, .tri 14 55 69, .tri 15 50 65, .tri 16 56 72, .tri 17 57 74, .tri 18 49 67, .tri 19 59 78, .tri 20 48 68, .tri 21 60 81, .tri 22 61 83, .tri 23 47 70, .tri 24 58 82, .tri 25 46 71, .tri 30 43 73, .tri 31 44 75, .tri 32 45 77, .tri 35 41 76, .tri 38 42 80, .tri 39 40 79])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 27` (V appendix line 6961). -/
theorem t25_27 {n : ℕ} [NeZero n] (hn : 2 * (3 * 27 + 6) < n) : PB3 n 27 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 27 + 4) x) (B := 3 * 27 + 4 + 2)
      (ps := [.tri 5 27 32, .tri 7 28 35, .tri 8 26 34, .tri 9 55 64, .tri 10 56 66, .tri 11 25 36, .tri 12 53 65, .tri 13 54 67, .tri 14 57 71, .tri 15 58 73, .tri 16 52 68, .tri 17 59 76, .tri 18 51 69, .tri 19 60 79, .tri 20 50 70, .tri 21 61 82, .tri 22 62 84, .tri 23 49 72, .tri 24 63 87, .tri 29 45 74, .tri 30 47 77, .tri 31 44 75, .tri 33 48 81, .tri 37 41 78, .tri 38 42 80, .tri 39 46 85, .tri 40 43 83])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 28` (V appendix line 6961). -/
theorem t25_28 {n : ℕ} [NeZero n] (hn : 2 * (3 * 28 + 6) < n) : PB3 n 28 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 28 + 4) x) (B := 3 * 28 + 4 + 2)
      (ps := [.tri 5 27 32, .tri 7 26 33, .tri 8 58 66, .tri 9 25 34, .tri 10 57 67, .tri 11 24 35, .tri 12 56 68, .tri 13 59 72, .tri 14 55 69, .tri 15 60 75, .tri 16 54 70, .tri 17 62 79, .tri 18 53 71, .tri 19 63 82, .tri 20 64 84, .tri 21 52 73, .tri 22 65 87, .tri 23 51 74, .tri 28 48 76, .tri 29 61 90, .tri 30 47 77, .tri 31 49 80, .tri 36 42 78, .tri 37 44 81, .tri 38 50 88, .tri 39 46 85, .tri 40 43 83, .tri 41 45 86])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 29` (V appendix line 6961). -/
theorem t25_29 {n : ℕ} [NeZero n] (hn : 2 * (3 * 29 + 6) < n) : PB3 n 29 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 29 + 5) x) (B := 3 * 29 + 5)
      (ps := [.tri 5 44 49, .tri 7 72 79, .tri 8 42 50, .tri 9 71 80, .tri 10 41 51, .tri 11 70 81, .tri 12 40 52, .tri 13 69 82, .tri 14 39 53, .tri 15 60 75, .tri 16 68 84, .tri 17 38 55, .tri 18 67 85, .tri 19 37 56, .tri 20 66 86, .tri 21 36 57, .tri 22 65 87, .tri 23 35 58, .tri 24 64 88, .tri 25 48 73, .tri 26 63 89, .tri 27 47 74, .tri 28 62 90, .tri 29 54 83, .tri 30 61 91, .tri 31 45 76, .tri 32 46 78, .tri 33 59 92, .tri 34 43 77])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 30` (V appendix line 6961). -/
theorem t25_30 {n : ℕ} [NeZero n] (hn : 2 * (3 * 30 + 6) < n) : PB3 n 30 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 30 + 5) x) (B := 3 * 30 + 5)
      (ps := [.tri 5 46 51, .tri 7 78 85, .tri 8 45 53, .tri 9 77 86, .tri 10 44 54, .tri 11 76 87, .tri 12 43 55, .tri 13 75 88, .tri 14 42 56, .tri 15 59 74, .tri 16 57 73, .tri 17 65 82, .tri 18 72 90, .tri 19 41 60, .tri 20 71 91, .tri 21 40 61, .tri 22 70 92, .tri 23 39 62, .tri 24 69 93, .tri 25 38 63, .tri 26 68 94, .tri 27 52 79, .tri 28 36 64, .tri 29 66 95, .tri 30 37 67, .tri 31 58 89, .tri 32 49 81, .tri 33 47 80, .tri 34 50 84, .tri 35 48 83])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 31` (V appendix line 6961). -/
theorem t25_31 {n : ℕ} [NeZero n] (hn : 2 * (3 * 31 + 6) < n) : PB3 n 31 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 31 + 4) x) (B := 3 * 31 + 4 + 2)
      (ps := [.tri 5 84 89, .tri 7 51 58, .tri 8 82 90, .tri 9 50 59, .tri 10 81 91, .tri 11 49 60, .tri 12 80 92, .tri 13 48 61, .tri 14 79 93, .tri 15 47 62, .tri 16 54 70, .tri 17 46 63, .tri 18 76 94, .tri 19 77 96, .tri 20 75 95, .tri 21 43 64, .tri 22 44 66, .tri 23 42 65, .tri 24 73 97, .tri 25 74 99, .tri 26 41 67, .tri 27 56 83, .tri 28 40 68, .tri 29 57 86, .tri 30 55 85, .tri 31 38 69, .tri 32 39 71, .tri 33 45 78, .tri 34 53 87, .tri 35 37 72, .tri 36 52 88])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 32` (V appendix line 6961). -/
theorem t25_32 {n : ℕ} [NeZero n] (hn : 2 * (3 * 32 + 6) < n) : PB3 n 32 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 32 + 4) x) (B := 3 * 32 + 4 + 2)
      (ps := [.tri 5 85 90, .tri 7 49 56, .tri 8 83 91, .tri 9 48 57, .tri 10 82 92, .tri 11 47 58, .tri 12 81 93, .tri 13 46 59, .tri 14 80 94, .tri 15 63 78, .tri 16 44 60, .tri 17 62 79, .tri 18 54 72, .tri 19 42 61, .tri 20 76 96, .tri 21 74 95, .tri 22 75 97, .tri 23 43 66, .tri 24 41 65, .tri 25 39 64, .tri 26 73 99, .tri 27 40 67, .tri 28 70 98, .tri 29 71 100, .tri 30 38 68, .tri 31 53 84, .tri 32 45 77, .tri 33 69 102, .tri 34 55 89, .tri 35 51 86, .tri 36 52 88, .tri 37 50 87])
      (by decide +kernel) (by omega)⟩

end KS34
end Alspach
